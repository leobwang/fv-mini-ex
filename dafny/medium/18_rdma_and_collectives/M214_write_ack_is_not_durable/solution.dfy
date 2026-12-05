// M214 | WRITE completion is not durability | 15-20 min | state machine, step datatype, such-that on step labels, match, front-recursive fold with a mask, {:induction false}, sequence extensionality on appends, existential witness, rdma, InfiniBand RC, persistent memory, FLUSH
// GOAL
//   One RDMA client writes into a server's persistent memory (PM) over one queue pair (QP),
//   InfiniBand RC transport only. IB subset: QP states RESET, INIT, RTR, RTS, ERR (SQD/SQE
//   omitted); ModifyQP edges RESET->INIT, INIT->INIT, INIT->RTR, RTR->RTS, RTS->RTS, any->RESET,
//   any->ERR; PostSend is legal only in RTS, PostRecv in INIT, RTR or RTS. The QP stays in RTS
//   here, and the only work requests are RDMA WRITE and FLUSH (IBTA 1.5 persistence placement).
//   Not modeled: READ, SEND, atomics, work requests completed with flush error in ERR, memory
//   windows, zero-length requests, the older READ-after-WRITE flush trick. Channel: abstracted
//   away (RC delivers in order, exactly once; State holds no packets), so each WRITE executes and
//   completes in one step, in issue order. Memory cells are 8-byte words (ints), each written
//   atomically. A State has visible (what reads see), persistent (what survives a power loss) and
//   pending (the writes W(addr, val) placed but not yet persistent, oldest first).
//   Write(a, v), for a < |visible|: visible[a] := v, W(a, v) is appended to pending, and the
//   WRITE completes (its ACK reaches the client) in the same step: an ACK means placed, not
//   durable. Flush: FLUSH completion applies every pending write to persistent and empties
//   pending. ApplyOne(pm, w, keep) stores w.val at w.addr if keep (and w.addr < |pm|).
//   ApplyW(pm, ws, mask) applies the writes ws to pm oldest first, write i only if mask[i]; it
//   peels off the FIRST write and passes the updated memory on. AllTrue(n) is n trues.
//   Crash(s, mask) is ApplyW(s.persistent, s.pending, mask): the power fails, and exactly the
//   pending writes that mask marks had reached PM, in issue order. Init, NextStep, Next ("some
//   step label works"), the invariant Inv (visible is persistent with every pending write
//   applied) and KeptWrite are given; so are InitInv and FlushIsDurable (after a completed FLUSH,
//   every crash gives visible), both proved. Prove ApplyWSnoc (one more write at the end is one
//   more ApplyOne at the end), InvStep (Inv && Next ==> Inv'), NoThinAir (after a crash, cell a
//   holds persistent[a] or the value of a pending write to a that the mask kept) and
//   AckedWriteCanBeLost (from a one-cell PM holding 0, Write(0, 1) completes with visible [1],
//   and a crash that keeps no pending write leaves [0]). ApplyWSnoc and NoThinAir carry
//   {:induction false}, so Dafny assumes no induction hypothesis for you: you call the lemma on
//   the shorter list yourself.
//
// GUIDE
//   Entries R1–R6, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemmas below have SKELETONs: the order in which those entries are used.
//   Try a checkpoint on a copy: tools/check-file <copy>

// BEGIN SPEC
datatype W = W(addr: nat, val: int)

datatype State = State(visible: seq<int>, persistent: seq<int>, pending: seq<W>)

function ApplyOne(pm: seq<int>, w: W, keep: bool): seq<int>
{
  if keep && w.addr < |pm| then pm[w.addr := w.val] else pm
}

// the writes ws applied to pm oldest first, write i only if mask[i]
function ApplyW(pm: seq<int>, ws: seq<W>, mask: seq<bool>): seq<int>
  requires |mask| == |ws|
  ensures |ApplyW(pm, ws, mask)| == |pm|
  decreases |ws|
{
  if |ws| == 0 then pm else ApplyW(ApplyOne(pm, ws[0], mask[0]), ws[1..], mask[1..])
}

function AllTrue(n: nat): seq<bool> { seq(n, _ => true) }

// power loss: the pending writes that mask marks reached PM, in issue order; the rest are lost
function Crash(s: State, mask: seq<bool>): seq<int>
  requires |mask| == |s.pending|
{
  ApplyW(s.persistent, s.pending, mask)
}

datatype Step = Write(addr: nat, val: int) | Flush

ghost predicate Init(s: State)
{
  s.visible == s.persistent && s.pending == []
}

ghost predicate NextStep(s: State, s': State, st: Step)
{
  match st
  // RDMA WRITE: placed (visible) and ACKed at once, durable only later
  case Write(a, v) =>
    a < |s.visible| && s' == s.(visible := s.visible[a := v], pending := s.pending + [W(a, v)])
  // FLUSH completion: every pending write is now persistent
  case Flush =>
    s' == State(s.visible, ApplyW(s.persistent, s.pending, AllTrue(|s.pending|)), [])
}

ghost predicate Next(s: State, s': State)
{
  exists st :: NextStep(s, s', st)
}

ghost predicate Inv(s: State)
{
  s.visible == ApplyW(s.persistent, s.pending, AllTrue(|s.pending|))
}

lemma InitInv(s: State)
  requires Init(s)
  ensures Inv(s)
{
}

lemma FlushIsDurable(s: State, s': State, mask: seq<bool>)
  requires Inv(s) && NextStep(s, s', Flush) && |mask| == |s'.pending|
  ensures Crash(s', mask) == s'.visible
{
}

// pending write i went to cell a with value v, and the crash mask kept it
ghost predicate KeptWrite(ws: seq<W>, mask: seq<bool>, i: int, a: nat, v: int)
{
  0 <= i < |ws| && i < |mask| && mask[i] && ws[i] == W(a, v)
}
// END SPEC

/* SKELETON · ApplyWSnoc
  1. Induction on ws. For ws == [] there is nothing to do: both sides unfold to
     ApplyOne(pm, w, keep). For |ws| > 0, ApplyW peels off ws[0] and continues from
     pm2 = ApplyOne(pm, ws[0], mask[0]).                                                     R1
  2. The unfolded left side is about (ws + [w])[1..] and (mask + [keep])[1..]. One
     extensionality assert each turns them into ws[1..] + [w] and mask[1..] + [keep].           R2
  3. The recursive call is the induction hypothesis, at pm2 (not pm), ws[1..] and mask[1..].   R1
  Checkpoints. The stub (empty body): "a postcondition could not be proved on this return path"
  at the opening {, related location the ensures; one error. Without either step-2 assert, or
  without the call: the same message, one error, at the { of `if |ws| > 0`.
*/

// BEGIN SPEC
lemma {:induction false} ApplyWSnoc(pm: seq<int>, ws: seq<W>, mask: seq<bool>, w: W, keep: bool)
  requires |mask| == |ws|
  ensures ApplyW(pm, ws + [w], mask + [keep]) == ApplyOne(ApplyW(pm, ws, mask), w, keep)
  decreases |ws|
// END SPEC
{
  if |ws| > 0 {
    // WHY: ApplyW peels off the FIRST write; it unfolds on ws + [w] only after these two.
    assert (ws + [w])[1..] == ws[1..] + [w];
    assert (mask + [keep])[1..] == mask[1..] + [keep];
    // WHY: the hypothesis is at the memory after the first write, not at pm.
    ApplyWSnoc(ApplyOne(pm, ws[0], mask[0]), ws[1..], mask[1..], w, keep);
  }
}

/* SKELETON · InvStep
  1. Name the step label that Next says exists, and match on it: case Write(a, v), then
     case Flush.                                                                             R4
  2. Write(a, v): the new pending list is s.pending + [W(a, v)] and the new mask
     AllTrue(|s.pending| + 1). Call ApplyWSnoc with the old list, AllTrue(|s.pending|),
     W(a, v) and true; then assert that the new mask is the old one + [true], so that the
     verifier rewrites one into the other.                                                     R3
  3. Flush: nothing to write. The new persistent memory is the old Inv's right side, and the
     new pending list is empty.
  Checkpoints. The stub: "a postcondition could not be proved on this return path" at the
  opening {, related locations the ensures and the body of Inv; one error. Without the call, or
  without the mask assert: the same message, one error, at the `case Write(a, v) =>` line.
*/

// BEGIN SPEC
lemma InvStep(s: State, s': State)
  requires Inv(s) && Next(s, s')
  ensures Inv(s')
// END SPEC
{
  var st :| NextStep(s, s', st);
  match st
  case Write(a, v) =>
    ApplyWSnoc(s.persistent, s.pending, AllTrue(|s.pending|), W(a, v), true);
    assert AllTrue(|s.pending| + 1) == AllTrue(|s.pending|) + [true];
  case Flush =>
}

/* SKELETON · NoThinAir
  1. Induction on ws, as in ApplyWSnoc: for |ws| > 0, name pm2 = ApplyOne(pm, ws[0], mask[0])
     and call NoThinAir on pm2, ws[1..], mask[1..] (the same a).                          R1, W1
  2. Name the final value v = ApplyW(pm, ws, mask)[a]. The hypothesis says v == pm2[a], or a
     kept write in the tail has value v. Two separate cases, as `if v != pm2[a] { … } else
     if v != pm[a] { … }` (when v == pm[a] there is nothing to show):
       v != pm2[a]: the tail's witness. Name it j and assert KeptWrite at j + 1 in the whole
         list.                                                                               R5
       v == pm2[a] but v != pm[a]: the first write changed cell a, so it is the witness at
         position 0.                                                                         W1
  Checkpoints. The stub: "a postcondition could not be proved on this return path" at the
  opening {, related location the ensures; one error. Without the recursive call (code laid
  out as above): the `:|` line fails with "cannot establish the existence of LHS values that
  satisfy the such-that predicate", then the j + 1 assert after it with "assertion might not
  hold" again and again (related locations: the body of KeptWrite), until Dafny stops at five
  errors. Without the j + 1 assert: one error, "a postcondition could not be proved on this return
  path", at the { of `if v != pm2[a]`. Without the position-0 assert: the same, at the { of
  its `else if`.
*/

// BEGIN SPEC
lemma {:induction false} NoThinAir(pm: seq<int>, ws: seq<W>, mask: seq<bool>, a: nat)
  requires |mask| == |ws| && a < |pm|
  ensures ApplyW(pm, ws, mask)[a] == pm[a]
          || exists i :: KeptWrite(ws, mask, i, a, ApplyW(pm, ws, mask)[a])
  decreases |ws|
// END SPEC
{
  if |ws| > 0 {
    var pm2 := ApplyOne(pm, ws[0], mask[0]);
    NoThinAir(pm2, ws[1..], mask[1..], a);
    var v := ApplyW(pm, ws, mask)[a];
    if v != pm2[a] {
      var j :| KeptWrite(ws[1..], mask[1..], j, a, v);
      // WHY: the tail's position j is position j + 1 of the whole list.
      assert KeptWrite(ws, mask, j + 1, a, v);
    } else if v != pm[a] {
      assert KeptWrite(ws, mask, 0, a, v);
    }
  }
}

/* SKELETON · AckedWriteCanBeLost
  1. Build the state after Write(0, 1) with the State constructor: visible [1], persistent [0],
     pending [W(0, 1)].                                                                      R6
  2. Assert the crash fact at the mask that keeps nothing, [false]: that puts the witness for
     mask into the proof, and the verifier evaluates ApplyW on it. NextStep on these concrete
     states it works out by itself.                                                          R6
  Checkpoints. The stub: "a postcondition could not be proved on this return path" at the
  opening {, related location the `exists` of the ensures; one error. With step 1 but without
  step 2: the same error.
*/

// BEGIN SPEC
lemma AckedWriteCanBeLost(s0: State)
  requires Init(s0) && s0.persistent == [0]
  ensures exists s1, mask :: NextStep(s0, s1, Write(0, 1)) && s1.visible == [1]
                             && |mask| == |s1.pending| && Crash(s1, mask) == [0]
// END SPEC
{
  var s1 := State([1], [0], [W(0, 1)]);
  // WHY: the verifier never invents the mask; this names [false] and evaluates the crash.
  assert Crash(s1, [false]) == [0];
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. ApplyW peels off the FIRST write, so a fact about a write at the END needs an induction
    whose hypothesis is at the memory after the first write (R1), plus R2's tail asserts.
    InvStep is a match on the step label (R4); NoThinAir is ApplyWSnoc's induction with a
    witness to carry (W1); AckedWriteCanBeLost needs a concrete state and mask (R6).
H2. ApplyWSnoc: R2's two asserts, then the call at ApplyOne(pm, ws[0], mask[0]). InvStep, case
    Write(a, v): ApplyWSnoc with keep = true, plus R3's mask equation. NoThinAir: the call on
    the tail, then the three-way split of W1 (tail witness shifted by one, R5; the first write;
    nothing). AckedWriteCanBeLost: `var s1 := State(…);` and one assert about Crash(s1, [false]).
H3. ApplyWSnoc:  if |ws| > 0 {
                   assert (ws + [w])[1..] == ws[1..] + [w];
                   assert (mask + [keep])[1..] == mask[1..] + [keep];
                   ApplyWSnoc(ApplyOne(pm, ws[0], mask[0]), ws[1..], mask[1..], w, keep);
                 }
    InvStep:     var st :| NextStep(s, s', st);
                 match st
                 case Write(a, v) => ApplyWSnoc(s.persistent, s.pending, AllTrue(|s.pending|), W(a, v), true);
                                     assert AllTrue(|s.pending| + 1) == AllTrue(|s.pending|) + [true];
                 case Flush =>
    NoThinAir, tail case:  var j :| KeptWrite(ws[1..], mask[1..], j, a, v);
                           assert KeptWrite(ws, mask, j + 1, a, v);
*/
