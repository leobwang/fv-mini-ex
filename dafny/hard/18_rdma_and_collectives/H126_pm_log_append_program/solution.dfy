// H126 | Crash-atomic log append over RDMA | 45-90 min | program as data, fold over prefixes, front-recursive fold with a mask, seq comprehension, sequence extensionality, frame lemma, {:induction false}, case split on the prefix length, milestones, rdma, InfiniBand RC, persistent memory, FLUSH
// GOAL
//   Write the program an RDMA client runs to append entries to a log kept in a server's
//   persistent memory (PM), so that a power failure at ANY point leaves either the old log or
//   the new one, never a mix; then prove it. One queue pair (QP), InfiniBand RC transport only.
//   IB subset (the topic's; only RTS matters here): QP states RESET, INIT (initialized), RTR
//   (ready to receive), RTS (ready to send), ERR (error), with SQD/SQE omitted; the 7 ModifyQP
//   edges RESET->INIT, INIT->INIT, INIT->RTR, RTR->RTS, RTS->RTS, any->RESET, any->ERR;
//   PostSend is legal only in RTS, PostRecv in INIT, RTR or RTS. The QP stays in RTS, and the
//   only work requests are RDMA WRITE and FLUSH (the persistence verb of IBTA 1.5, the
//   InfiniBand Trade Association's specification). Not modeled: READ, SEND, atomics (ATOMIC
//   WRITE included), posts in ERR being flushed, memory windows, zero-length requests.
//   Channel: a per-QP FIFO. RC retransmission hides loss (Drop) and duplicates (Dup), and
//   nothing is reordered, so the server executes the requests in issue order. Model assumption
//   (in-order execution alone does not give it): the client posts the verb after a FLUSH only
//   once that FLUSH has completed, so a FLUSH takes full effect before the next verb.
//   PM model (M214's, without the visible copy, since nothing here reads): cells are 8-byte words
//   (ints), each written atomically. A State has persistent (what survives a power loss) and
//   pending (the writes W(addr, val) placed but not yet persistent, oldest first).
//   ApplyOne(pm, w, keep) stores w.val at w.addr if keep (and w.addr < |pm|). ApplyW(pm, ws,
//   mask) applies the writes ws to pm oldest first, write i only if mask[i]; it peels off the
//   FIRST write and passes the updated memory on. AllTrue(n) is n trues. Crash(s, mask) is
//   ApplyW(s.persistent, s.pending, mask): the power fails, and exactly the pending writes that
//   mask marks had reached PM. A Verb is Write(addr, val) or Flush. Exec(s, v) runs one verb:
//   Write appends W(addr, val) to pending (an ACK means placed, not durable); Flush (its
//   completion) applies every pending write to persistent and empties pending. Run(s, prog) runs
//   the verbs of prog from s; like M209's Run it peels off the LAST verb, so Run(s, prog) is
//   Exec(Run(s, prog without its last verb), last verb).
//   The log: cell 0 holds the tail count, cells 1, 2, ... the entries. Recover(pm), the log a
//   restarting server reads, is pm[1..1 + pm[0]] (empty if pm[0] is out of range). CAP = 64.
//   Holds(s, L): PM has CAP + 1 cells, nothing is pending, cell 0 is |L| and Recover gives L.
//   Write the body of AppendProg(n, entries), the verbs that append entries to a log of length
//   n (n + |entries| <= CAP); it sees only n and entries, never the memory. Then prove, for every
//   s with Holds(s, L): AppendDurable (after the whole program nothing is pending and Recover
//   gives L + entries) and AppendCrashAtomic (for every prefix length k <= |program| and every
//   crash mask of the pending list's length, Recover after a crash right after verb k - 1 is L or
//   L + entries). Frozen model assumption: the tail cell is one 8-byte word, so a write to it
//   reaches PM entirely or not at all. DataW(n, entries) is given, and you may change it: the
//   pending writes W(1 + n + i, entries[i]). The milestones are optional; the recursive ones
//   carry {:induction false}, so their only induction hypothesis is your recursive call.
//
// GUIDE
//   Entries R1–R6, W1–W2: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The declarations below have SKELETONs: the order in which those entries are used.
//   Try a checkpoint on a copy: tools/check-file <copy>

// BEGIN SPEC
const CAP: nat := 64

datatype W = W(addr: nat, val: int)

datatype State = State(persistent: seq<int>, pending: seq<W>)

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

datatype Verb = Write(addr: nat, val: int) | Flush

function Exec(s: State, v: Verb): State
{
  match v
  // RDMA WRITE: placed and ACKed, durable only after a FLUSH
  case Write(a, x) => s.(pending := s.pending + [W(a, x)])
  // FLUSH completion: every pending write is now persistent
  case Flush => State(ApplyW(s.persistent, s.pending, AllTrue(|s.pending|)), [])
}

function Run(s: State, prog: seq<Verb>): State
{
  if |prog| == 0 then s else Exec(Run(s, prog[..|prog| - 1]), prog[|prog| - 1])
}

// cell 0 is the tail count, the entries follow
function Recover(pm: seq<int>): seq<int>
{
  if 0 < |pm| && 0 <= pm[0] < |pm| then pm[1..1 + pm[0]] else []
}

ghost predicate Holds(s: State, L: seq<int>)
{
  |s.persistent| == CAP + 1 && s.pending == [] && s.persistent[0] == |L|
  && Recover(s.persistent) == L
}
// END SPEC

/* SKELETON · AppendProg
  1. Decide the order before writing anything. A crash may keep ANY subset of the unflushed
     writes, so if one write must never reach PM without another, a Flush has to come between
     them. Recover reads cell 0 first: the tail write is the commit point. The milestones below
     assume one particular program, so decide on yours before reading them.
  2. Write it as a sequence of verbs: a comprehension
     seq(|entries|, i requires 0 <= i < |entries| => …) for the entries (as DataW), then the
     single verbs appended with +.                                                           R4
  Checkpoints. The file as given (`[]`, every lemma body empty) reports 10 errors, and none
  is in AppendCrashAtomic: the empty program satisfies it, because nothing ever changes.
  AppendDurable reports "a postcondition could not be proved on this return path" at its
  opening {, related location `== L + entries`: that clause rules the empty program out.
  DataPrefix and TailPhase also report "upper bound below lower bound or above length of
  sequence": their prefixes of AppendProg(n, entries) are longer than [].
*/

// BEGIN SPEC
function AppendProg(n: nat, entries: seq<int>): seq<Verb>
  requires n + |entries| <= CAP
// END SPEC
{
  // WHY: data, then FLUSH, then the tail, then FLUSH. The first FLUSH makes the entries durable
  // before the tail can be; without it a crash can keep the tail write and lose an entry.
  seq(|entries|, i requires 0 <= i < |entries| => Write(1 + n + i, entries[i]))
    + [Flush, Write(0, n + |entries|), Flush]
}

// GIVEN (you may change or delete it): the pending writes that put entries[i] into cell 1 + n + i
function DataW(n: nat, entries: seq<int>): seq<W>
{
  seq(|entries|, i requires 0 <= i < |entries| => W(1 + n + i, entries[i]))
}

// MILESTONE (optional: change or delete)
// one more verb at the end of a prefix is one more Exec
lemma RunSnoc(s: State, prog: seq<Verb>, k: nat)
  requires k < |prog|
  ensures Run(s, prog[..k + 1]) == Exec(Run(s, prog[..k]), prog[k])
{
  assert prog[..k + 1][..k] == prog[..k];
}

// MILESTONE (optional: change or delete)
// during the data phase nothing is persistent yet, and the first k data writes are pending
lemma {:induction false} DataPrefix(s: State, n: nat, entries: seq<int>, k: nat)
  requires s.pending == [] && n + |entries| <= CAP && k <= |entries|
  ensures Run(s, AppendProg(n, entries)[..k]) == State(s.persistent, DataW(n, entries[..k]))
{
  if k > 0 {
    DataPrefix(s, n, entries, k - 1);
    RunSnoc(s, AppendProg(n, entries), k - 1);
  }
}

// MILESTONE (optional: change or delete)
// writes at addresses >= lo, kept or not, never change the cells below lo
lemma {:induction false} FrameBelow(pm: seq<int>, ws: seq<W>, mask: seq<bool>, lo: nat)
  requires |mask| == |ws| && lo <= |pm|
  requires forall i :: 0 <= i < |ws| ==> lo <= ws[i].addr
  ensures ApplyW(pm, ws, mask)[..lo] == pm[..lo]
  decreases |ws|
{
  if |ws| > 0 {
    // WHY: the hypothesis is at the memory after the first write, not at pm.
    FrameBelow(ApplyOne(pm, ws[0], mask[0]), ws[1..], mask[1..], lo);
  }
}

// MILESTONE (optional: change or delete)
// all data writes applied: the entries sit in cells 1 + n .. n + |entries|, the rest unchanged
lemma {:induction false} Placed(pm: seq<int>, n: nat, entries: seq<int>)
  requires 1 + n + |entries| <= |pm|
  ensures ApplyW(pm, DataW(n, entries), AllTrue(|entries|))
          == pm[..1 + n] + entries + pm[1 + n + |entries|..]
  decreases |entries|
{
  if |entries| > 0 {
    // WHY: ApplyW peels off the first write; its tails must be DataW and AllTrue again.
    assert DataW(n, entries)[1..] == DataW(n + 1, entries[1..]);
    assert AllTrue(|entries|)[1..] == AllTrue(|entries| - 1);
    Placed(pm[1 + n := entries[0]], n + 1, entries[1..]);
  }
}

// MILESTONE (optional: change or delete)
// the states after the data FLUSH, after the tail write, and after the last FLUSH
lemma TailPhase(s: State, n: nat, entries: seq<int>)
  requires |s.persistent| == CAP + 1 && s.pending == [] && n + |entries| <= CAP
  ensures var m, P := |entries|, AppendProg(n, entries);
          var P1 := s.persistent[..1 + n] + entries + s.persistent[1 + n + m..];
          && Run(s, P[..m + 1]) == State(P1, [])
          && Run(s, P[..m + 2]) == State(P1, [W(0, n + m)])
          && Run(s, P[..m + 3]) == State(P1[0 := n + m], [])
{
  var m, P := |entries|, AppendProg(n, entries);
  var P1 := s.persistent[..1 + n] + entries + s.persistent[1 + n + m..];
  DataPrefix(s, n, entries, m);
  // WHY: DataPrefix speaks of DataW(n, entries[..m]); Placed of DataW(n, entries).
  assert entries[..m] == entries;
  Placed(s.persistent, n, entries);
  RunSnoc(s, P, m);
  RunSnoc(s, P, m + 1);
  RunSnoc(s, P, m + 2);
  assert ApplyW(P1, [W(0, n + m)], AllTrue(1)) == P1[0 := n + m];
}

/* SKELETON · AppendDurable
  Prove the milestones above first, in order; each is a hole.
  1. RunSnoc: one extensionality assert, so that Run unfolds on prog[..k + 1].                R1
  2. DataPrefix: for k > 0, the recursive call at k - 1 and RunSnoc at k - 1. Nothing else:
     element k - 1 of the comprehension is known by itself.                                   R2
  3. FrameBelow: for |ws| > 0, the recursive call at the memory after the first write.         R3
  4. Placed: for |entries| > 0, one assert for each tail ApplyW unfolds to (DataW's and
     AllTrue's), then the call at n + 1 and entries[1..], on the memory with cell 1 + n
     written.                                                                             R4, W1
  5. TailPhase: DataPrefix at m = |entries|, one assert that rewrites entries[..m] into
     entries, Placed, RunSnoc at m, m + 1 and m + 2, and one assert that writes out the last
     FLUSH's one-write ApplyW with AllTrue(1).                                          R5, R6, W2
  6. AppendDurable itself: TailPhase, then one assert that the prefix of length m + 3 is the
     whole program (Run of a prefix says nothing about Run of the program until then).       R5
  Checkpoints (each on a copy of a finished proof). AppendDurable without the prefix assert:
  "a postcondition could not be proved on this return path" at its opening {, related location
  `== L + entries`; one error. TailPhase without the entries[..m] assert: the same message at
  TailPhase's opening {, related location its first state equation (after the data FLUSH).
  Placed without either tail assert, or without the call: the same message at the { of
  `if |entries| > 0`, one error.
*/

// BEGIN SPEC
lemma AppendDurable(s: State, L: seq<int>, entries: seq<int>)
  requires Holds(s, L) && |L| + |entries| <= CAP
  ensures Run(s, AppendProg(|L|, entries)).pending == []
  ensures Recover(Run(s, AppendProg(|L|, entries)).persistent) == L + entries
// END SPEC
{
  var n, m, P := |L|, |entries|, AppendProg(|L|, entries);
  TailPhase(s, n, entries);
  assert P[..m + 3] == P;
}

/* SKELETON · AppendCrashAtomic
  1. Two separate cases on k, as `if k <= m { … } else { … }` with m = |entries|.
  2. k <= m, the data phase: DataPrefix at k, then FrameBelow on the pending writes
     DataW(n, entries[..k]) with lo = 1 + n. Cells 0 .. n survive every crash, so Recover
     gives L; that last step needs nothing.                                                  R3
  3. Otherwise: TailPhase. Name P1, the memory after the data FLUSH (TailPhase's P1), and
     assert what Recover gives on the only two memories this phase can leave: Recover(P1) == L
     and Recover(P1[0 := n + m]) == L + entries. Each is proved with no help.                W2
  4. Then only k == m + 2 needs more, because only there one write (the tail) is pending:
     inside `if k == m + 2 { … }`, assert that ApplyW on that one-write list is ApplyW of its
     first ApplyOne on the empty lists. k == m + 1 and k == m + 3 need nothing more: nothing
     is pending there, and step 3 gave their Recover.                                   R6, W2
  Checkpoints (on a copy of the solution). Without the R6 assert: "a postcondition could not be
  proved on this return path" at the { of `if k == m + 2`, related location the second line of
  the ensures (`|| … == L + entries`); one error. Without the FrameBelow call: the same, one
  error, at the { of `if k <= m`. Without TailPhase: the same, one error, at the line
  `if k == m + 2 {` itself. Without step 3's two asserts the file still verifies at the given
  settings, but only by luck: some solver seeds (measured: about 1 in 50) give the same error,
  at the { of `if k == m + 2` or at the line itself (its implicit else, k == m + 1 or m + 3).
  With them, none of 100 seeds fails. Keep them.
*/

// BEGIN SPEC
lemma AppendCrashAtomic(s: State, L: seq<int>, entries: seq<int>, k: nat, mask: seq<bool>)
  requires Holds(s, L) && |L| + |entries| <= CAP
  requires k <= |AppendProg(|L|, entries)|
  requires |mask| == |Run(s, AppendProg(|L|, entries)[..k]).pending|
  ensures Recover(Crash(Run(s, AppendProg(|L|, entries)[..k]), mask)) == L
          || Recover(Crash(Run(s, AppendProg(|L|, entries)[..k]), mask)) == L + entries
// END SPEC
{
  var n, m := |L|, |entries|;
  var pm := s.persistent;
  if k <= m {
    DataPrefix(s, n, entries, k);
    // WHY: every data write is at 1 + n or above, so no crash touches the tail or the old log.
    FrameBelow(pm, DataW(n, entries[..k]), mask, 1 + n);
  } else {
    TailPhase(s, n, entries);
    var P1 := pm[..1 + n] + entries + pm[1 + n + m..];
    // WHY: the only two memories the tail phase leaves. Stated once here, they make every case
    // below short; without them the proof passes or fails depending on the solver's seed.
    assert Recover(P1) == L;
    assert Recover(P1[0 := n + m]) == L + entries;
    if k == m + 2 {
      // WHY: the one pending write is the tail; write the fold out on that literal list.
      assert ApplyW(P1, [W(0, n + m)], mask) == ApplyW(ApplyOne(P1, W(0, n + m), mask[0]), [], []);
    }
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The program: entries first, then something that makes them durable, and only then the tail.
    The proofs: Run peels off the LAST verb (R1), ApplyW the FIRST write (R3), so prefixes of the
    program go by induction on k (R2) and crash lists by induction on ws. A crash can only spoil
    what is pending, so look at the prefixes by phase.
H2. Four phases: k <= m (only data writes pending, all at 1 + n or above: FrameBelow keeps cells
    0 .. n, so Recover gives L), k == m + 1 (nothing pending, entries persistent, tail still n),
    k == m + 2 (one pending write, the tail: the crash keeps it or not, R6), k == m + 3 (nothing
    pending, new tail). DataPrefix, Placed and TailPhase compute those states; Placed needs the
    comprehension tails rewritten (R4, W1), TailPhase entries[..m] rewritten (R5).
H3. AppendProg:  seq(|entries|, i requires 0 <= i < |entries| => Write(1 + n + i, entries[i]))
                   + [Flush, Write(0, n + |entries|), Flush]
    Placed:      assert DataW(n, entries)[1..] == DataW(n + 1, entries[1..]);
                 assert AllTrue(|entries|)[1..] == AllTrue(|entries| - 1);
                 Placed(pm[1 + n := entries[0]], n + 1, entries[1..]);
    AppendCrashAtomic, k > m (P1 as in TailPhase):
                 assert Recover(P1) == L;
                 assert Recover(P1[0 := n + m]) == L + entries;
    and inside `if k == m + 2 { … }`:
                 assert ApplyW(P1, [W(0, n + m)], mask) == ApplyW(ApplyOne(P1, W(0, n + m), mask[0]), [], []);
*/
