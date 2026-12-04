// H072 | TSO store buffers and message passing | 45-90 min | store buffer as a FIFO seq, induction from the back of a sequence, sequence extensionality, map update, Option-valued steps, inductive invariant design, induction over an event list, milestones, computer architecture
// GOAL
//   x86-TSO (total store order), a named subset: no fences, no read-modify-write. Memory m maps
//   addresses (nat) to values; Mem(m, a) reads it, 0 for an address never written. Each core has
//   a store buffer sb: seq<W>, a FIFO of pending writes W(a, v) ("address a gets value v"), oldest
//   first. A store appends to its own core's buffer. A load of a returns the youngest pending
//   write to a in its own buffer, else memory (Lookup, which searches from the back). A Drain
//   step writes the oldest entry sb[0] to memory and removes it. Apply(m, sb) is the memory once
//   the whole buffer has drained, oldest first (it peels off the youngest write: Apply of the rest,
//   then that write). m[a := v] is m with address a set to v.
//   Part A, one core. Prove Forward: Lookup(sb, m, a) == Mem(Apply(m, sb), a), a load sees what
//   memory would hold if every pending store had already happened. Prove DrainView: a Drain keeps
//   Apply(m, sb). Together: one core alone cannot tell that its buffer exists.
//   Part B, litmus test MP (message passing). Cores T0 and T1 share x and y (addresses X = 0 and
//   Y = 1), both 0 at the start. T0 runs  x := 1; y := 1  (data, then flag) and T1 runs
//   r0 := y; r1 := x  (r0, r1 are T1's registers). pc0, pc1 count the instructions each core has
//   run (2 = done). MPStep(s, e) runs one event e: Exec(t) runs core t's next instruction, Drain(t)
//   drains t's buffer; it gives None when e is disabled (Exec of a finished core, Drain of an
//   empty buffer). MPRun applies a seq<Ev> of events, None as soon as one is disabled. Prove
//   MPForbidden: no run from MPInit reaches Bad, T1 finished with r0 == 1 and r1 == 0 (it saw the
//   flag but not the data). The proof goes through an inductive invariant Inv that you design: a
//   hole outside the spec, with its three obligations as MILESTONES after it. The Part A lemmas
//   carry {:induction false}: Dafny's automatic induction is off for them, so write the recursive
//   call yourself (a helper lemma without the attribute would bring it back; do not use one).
//   Option is defined here: Dafny's standard libraries are not enabled under the checker.
//
// GUIDE
//   Entries R1–R4, W1–W3: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The three lemmas below each have a SKELETON: the order in which those entries are used,
//   milestones included.

// BEGIN SPEC
datatype Option<T> = None | Some(val: T)

// A pending write: address a gets value v.
datatype W = W(a: nat, v: int)

// Memory read: an address never written holds 0.
function Mem(m: map<nat, int>, a: nat): int
{
  if a in m then m[a] else 0
}

// The memory once the whole buffer has drained, oldest write first: the buffer without its
// youngest write, then that write.
function Apply(m: map<nat, int>, sb: seq<W>): map<nat, int>
  decreases |sb|
{
  if |sb| == 0 then m
  else Apply(m, sb[..|sb| - 1])[sb[|sb| - 1].a := sb[|sb| - 1].v]
}

// A load of a: the youngest write to a in the core's own buffer, else memory.
function Lookup(sb: seq<W>, m: map<nat, int>, a: nat): int
  decreases |sb|
{
  if |sb| == 0 then Mem(m, a)
  else if sb[|sb| - 1].a == a then sb[|sb| - 1].v
  else Lookup(sb[..|sb| - 1], m, a)
}
// END SPEC

/* SKELETON · Forward
  1. Both sides peel off the youngest write, sb[|sb| - 1]: Lookup checks it first, and Apply
     writes it last, over Apply of the rest. So induct from the BACK: in the branch
     |sb| > 0, call Forward on the rest, sb[..|sb| - 1] (the guide's R1 inducts from the
     front; turn it round). Reading Apply(..)[b := v] at a is a map fact the verifier
     knows by itself.                                                                  R1, R3
  Checkpoints. Empty body: "a postcondition could not be proved on this return path", at
  ensures Lookup(sb, m, a) == Mem(Apply(m, sb), a). Try it on a copy with
  tools/check-file <copy>.
*/

// BEGIN SPEC
lemma {:induction false} Forward(sb: seq<W>, m: map<nat, int>, a: nat)
  ensures Lookup(sb, m, a) == Mem(Apply(m, sb), a)
  decreases |sb|
// END SPEC
{
  if |sb| > 0 {
    Forward(sb[..|sb| - 1], m, a);
  }
}

// MILESTONE (optional: change or delete)
// Writing w to memory first, then applying r, is applying the buffer [w] + r.
lemma {:induction false} ApplyCons(m: map<nat, int>, w: W, r: seq<W>)
  ensures Apply(m[w.a := w.v], r) == Apply(m, [w] + r)
  decreases |r|
{
  if |r| > 0 {
    ApplyCons(m, w, r[..|r| - 1]);
    // WHY: Apply([w] + r) unfolds to Apply of ([w] + r)[..|r|]; the verifier needs to be told
    // that this slice is [w] + r[..|r| - 1], the buffer the recursive call is about.
    assert ([w] + r)[..|r|] == [w] + r[..|r| - 1];
  }
}

/* SKELETON · DrainView
  Drain takes the OLDEST write, sb[0], off the front, while Apply peels writes off the back,
  so one unfolding does not connect them. First move one write from the front.
  1. ApplyCons (milestone): writing w to memory first, then applying r, is applying [w] + r.
     Induct on r from the back (R1): the recursive call is on r[..|r| - 1]. Apply([w] + r)
     unfolds to Apply of its first |r| elements; say with an extensionality assert what
     that slice is (R2). W1 is this proof with the two ends swapped.               R1, R2, W1
  2. DrainView: call ApplyCons at sb[0] and sb[1..]. Its ensures speaks of [sb[0]] + sb[1..]:
     assert that this is sb (W2).                                                         W2
  Checkpoints. ApplyCons without its recursive call, or without its slice assert: "a
  postcondition could not be proved on this return path" at its ensures, reported at
  `if |r| > 0 {`. DrainView without the ApplyCons call, or without the rebuild assert: the
  same message at DrainView's ensures. Try each on a copy with tools/check-file <copy>.
*/

// BEGIN SPEC
lemma {:induction false} DrainView(m: map<nat, int>, sb: seq<W>)
  requires |sb| > 0
  ensures Apply(m[sb[0].a := sb[0].v], sb[1..]) == Apply(m, sb)
// END SPEC
{
  ApplyCons(m, sb[0], sb[1..]);
  assert [sb[0]] + sb[1..] == sb;
}

// BEGIN SPEC
datatype Tid = T0 | T1

datatype Ev = Exec(t: Tid) | Drain(t: Tid)

const X: nat := 0
const Y: nat := 1

// m: memory. sb0, sb1: the store buffers. pc0, pc1: instructions run. r0, r1: T1's registers.
datatype MP = MP(m: map<nat, int>, sb0: seq<W>, sb1: seq<W>, pc0: nat, pc1: nat, r0: int, r1: int)

const MPInit := MP(map[], [], [], 0, 0, 0, 0)

// T0: x := 1; y := 1.  T1: r0 := y; r1 := x.  None: the event is disabled.
function MPStep(s: MP, e: Ev): Option<MP>
{
  match e
  case Exec(T0) =>
    if s.pc0 == 0 then Some(s.(sb0 := s.sb0 + [W(X, 1)], pc0 := 1))
    else if s.pc0 == 1 then Some(s.(sb0 := s.sb0 + [W(Y, 1)], pc0 := 2))
    else None
  case Exec(T1) =>
    if s.pc1 == 0 then Some(s.(r0 := Lookup(s.sb1, s.m, Y), pc1 := 1))
    else if s.pc1 == 1 then Some(s.(r1 := Lookup(s.sb1, s.m, X), pc1 := 2))
    else None
  case Drain(T0) =>
    if |s.sb0| == 0 then None
    else Some(s.(m := s.m[s.sb0[0].a := s.sb0[0].v], sb0 := s.sb0[1..]))
  case Drain(T1) =>
    if |s.sb1| == 0 then None
    else Some(s.(m := s.m[s.sb1[0].a := s.sb1[0].v], sb1 := s.sb1[1..]))
}

function MPRun(s: MP, es: seq<Ev>): Option<MP>
  decreases |es|
{
  if |es| == 0 then Some(s)
  else match MPStep(s, es[0])
    case None => None
    case Some(s1) => MPRun(s1, es[1..])
}

// The forbidden outcome: T1 is done, saw the flag y == 1, and still read the old x.
ghost predicate Bad(s: MP)
{
  s.pc1 == 2 && s.r0 == 1 && s.r1 == 0
}
// END SPEC

// MILESTONE (optional: change or delete)
// The inductive invariant: what holds in every state a run reaches. Its roles are in the
// SKELETON of MPForbidden below.
ghost predicate Inv(s: MP)
{
  && s.sb1 == []
  && s.pc0 <= 2 && |s.sb0| <= s.pc0
  && (s.pc0 == 1 ==> s.sb0 == [] || s.sb0 == [W(X, 1)])
  && (s.pc0 == 2 ==> s.sb0 == [] || s.sb0 == [W(Y, 1)] || s.sb0 == [W(X, 1), W(Y, 1)])
  && Mem(s.m, X) == (if s.pc0 - |s.sb0| >= 1 then 1 else 0)
  && Mem(s.m, Y) == (if s.pc0 - |s.sb0| >= 2 then 1 else 0)
  && (s.pc1 >= 1 && s.r0 == 1 ==> Mem(s.m, X) == 1)
  && !Bad(s)
}

// MILESTONE (optional: change or delete)
// The start state satisfies Inv.
lemma InitInv()
  ensures Inv(MPInit)
{
}

// MILESTONE (optional: change or delete)
// Every enabled event keeps Inv.
lemma NextInv(s: MP, e: Ev)
  requires Inv(s) && MPStep(s, e).Some?
  ensures Inv(MPStep(s, e).val)
{
}

// MILESTONE (optional: change or delete)
// Inv rules out the bad outcome.
lemma InvSafe(s: MP)
  requires Inv(s)
  ensures !Bad(s)
{
}

// Inv along a whole run: induction on the event list.
lemma {:induction false} RunInv(s: MP, es: seq<Ev>)
  requires Inv(s) && MPRun(s, es).Some?
  ensures Inv(MPRun(s, es).val)
  decreases |es|
{
  if |es| > 0 {
    NextInv(s, es[0]);
    RunInv(MPStep(s, es[0]).val, es[1..]);
  }
}

/* SKELETON · MPForbidden
  "Not Bad" holds at the start but is not kept by one step on its own: a state no run reaches
  can step into Bad. So prove an invariant of every reachable state, its three obligations
  (the milestones above), and carry it along a run.
  1. Inv. Its roles, one or more conjuncts each:
       T1's buffer: T1 never stores. What does that make its buffer, and its loads?
       T0's progress: the bounds on pc0, and how many entries its buffer can hold (a
       conjunct of its own, unless your T0's-buffer cases cover every pc0, 0 included);
       T0's buffer: which pending writes can it hold at each pc0? The stores T0 has issued
       and not yet drained, in program order (W3's first conjunct, for this program);
       memory: what x and y hold, given how many of T0's stores have drained (W3's second;
       W3's one location holds that count itself, here each address is a test on it);
       a remembered read: what r0 == 1 tells you about memory, now and from then on (W3's
       third);
       safety: not Bad.                                                                W3, R3
  2. InitInv, NextInv and InvSafe: once Inv is right their bodies are empty.
  3. RunInv, your own lemma: Inv(s) and MPRun(s, es).Some? give Inv(MPRun(s, es).val). A
     {:induction false} induction on es, as in R4. Like R4, it needs no step lemma: Inv's
     body unfolds, so the verifier proves the one step itself. A NextInv(s, es[0]) call
     before the recursive call is harmless but not needed.                                 R4
  4. MPForbidden: when MPRun(MPInit, es) is Some, call RunInv from MPInit (and InitInv,
     InvSafe if your Inv needs them).                                                      R4
  Checkpoints (each one change to a working proof; try them on a copy with tools/check-file
  <copy>).
  - The stub as given (Inv still `true`, empty bodies): in Part B two errors, both "a
    postcondition could not be proved on this return path": at InvSafe's ensures !Bad(s) and
    at MPForbidden's ensures. InitInv and NextInv already verify, because any lemma about
    `true` does: they are not done until Inv is.
  - Each role left out of Inv shows as "a postcondition could not be proved on this return
    path" at NextInv's ensures Inv(MPStep(s, e).val), with related locations at the conjuncts
    that fail in the next state:
      without T1's buffer: four errors (both memory conjuncts, the remembered read, not Bad);
      without T0's progress bounds: three (the pc0 == 1 case, both memory conjuncts);
      without the pc0 == 1 case of T0's buffer: two (the pc0 == 2 case, memory x);
      without the pc0 == 2 case: two (both memory conjuncts);
      without memory x, or without memory y: one (the remembered read);
      without the remembered read: one (not Bad);
      without not Bad: one error, at InvSafe's ensures !Bad(s) instead.
  - RunInv without its recursive call: five errors, the same message at ensures
    Inv(MPRun(s, es).val), reported at `if |es| > 0 {`.
  - MPForbidden without the RunInv call: five errors "a precondition for this call could not
    be proved" at the InvSafe call (the call's requires Inv(s)).
*/

// BEGIN SPEC
lemma MPForbidden(es: seq<Ev>)
  ensures MPRun(MPInit, es).Some? ==> !Bad(MPRun(MPInit, es).val)
// END SPEC
{
  if MPRun(MPInit, es).Some? {
    InitInv();
    RunInv(MPInit, es);
    InvSafe(MPRun(MPInit, es).val);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Part A: Forward and ApplyCons are inductions from the back (R1 turned round); ApplyCons
    also needs a slice assert like W1's, and DrainView rebuilds sb as in W2. Part B: MP is
    forbidden under TSO for two reasons together: T0's buffer drains in program order, so y's
    write reaches memory only after x's, and T1's loads run in program order, so x is read
    after y. The model fixes the second; your Inv has to capture the first. Write down, for
    each pc0, which buffers T0 can have; then what memory holds follows from how many stores
    have drained (W3).
H2. Inv: T1's buffer is empty; pc0 <= 2 and |sb0| <= pc0; at pc0 == 1 the buffer is empty or
    holds x's write; at pc0 == 2 it is empty, holds y's write, or both writes in order (never
    x's alone); Mem(s.m, X) and Mem(s.m, Y) as functions of the drained count pc0 - |sb0|;
    once T1 has read r0 == 1, memory x is 1; not Bad. RunInv: the recursive call on
    MPStep(s, es[0]).val and es[1..]. ApplyCons: the recursive call on r[..|r| - 1] and one
    sequence equation for ([w] + r)[..|r|].
H3. Forward:    if |sb| > 0 { Forward(sb[..|sb| - 1], m, a); }
    ApplyCons:  if |r| > 0 { ApplyCons(m, w, r[..|r| - 1]);
                             assert ([w] + r)[..|r|] == [w] + r[..|r| - 1]; }
    DrainView:  ApplyCons(m, sb[0], sb[1..]); assert [sb[0]] + sb[1..] == sb;
    Inv:  && s.sb1 == []
          && s.pc0 <= 2 && |s.sb0| <= s.pc0
          && (s.pc0 == 1 ==> s.sb0 == [] || s.sb0 == [W(X, 1)])
          && (s.pc0 == 2 ==> s.sb0 == [] || s.sb0 == [W(Y, 1)] || s.sb0 == [W(X, 1), W(Y, 1)])
          && Mem(s.m, X) == (if s.pc0 - |s.sb0| >= 1 then 1 else 0)
          && Mem(s.m, Y) == (if s.pc0 - |s.sb0| >= 2 then 1 else 0)
          && (s.pc1 >= 1 && s.r0 == 1 ==> Mem(s.m, X) == 1)
          && !Bad(s)
    RunInv:  if |es| > 0 { NextInv(s, es[0]); RunInv(MPStep(s, es[0]).val, es[1..]); }
    MPForbidden:  if MPRun(MPInit, es).Some? {
                    InitInv(); RunInv(MPInit, es); InvSafe(MPRun(MPInit, es).val); }
*/
