// M194 | Feed handler with gap detection | 15-20 min | ghost parameter, refinement invariant, map-valued state, prefix extensionality, scan loop, trading systems
// GOAL
//   A market-data feed (the named subset: Add/Modify/Delete order messages in the style of ITCH,
//   Nasdaq's market-data feed format; no executions, no snapshots, no retransmission). The exchange
//   keeps a log: log[j] is the op with sequence number (seqNo) j + 1. The order book is a map from
//   order id to Entry(px, qty) (limit price px in ticks, the minimum price increment, as an int;
//   quantity qty in lots, the exchange's fixed trading unit of shares, as a nat). Apply(book, op)
//   is what one op does to the book: Add(id, e) inserts a new id, Modify(id, q) sets the qty of an
//   id in the book, Delete(id) removes it; an Add of an id already in the book or a Modify of an
//   unknown id is a no-op. Replay(log) folds Apply over the log from the empty book. The handler
//   receives rx: seq<Msg>, the messages in arrival order, each Msg(seqNo, op) a copy of the log
//   entry with that seqNo. Channel model: loss + duplicate + reorder. Messages are never corrupted:
//   every received message is a faithful copy of its log entry (1 <= rx[k].seqNo <= |log| and
//   rx[k].op == log[rx[k].seqNo - 1]); that is Faithful(log, rx). The handler reads rx front to
//   back with a counter next (the seqNo it expects): a message with seqNo == next is applied and
//   next advances; one with seqNo < next is a duplicate and is dropped; one with seqNo > next means
//   the messages in between are missing so far (lost, or delayed by reordering). This handler does
//   not buffer, so it stops at the FIRST such message without consuming it and reports a gap. Write
//   Handle: used is the number of messages consumed (rx[..used]), gap says it stopped early.
//   MaxSeqNo(s) is the highest seqNo in s (0 if s is empty). Two ensures say the handler read front
//   to back and stopped at the first gap: next is one past the highest seqNo consumed, and each
//   consumed rx[k] had seqNo at most one past the highest before it (it was the expected message or
//   a duplicate when it arrived). log is a ghost parameter: specs and invariants may read it, the
//   code may not (it never sees the log).
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · Handle
  1. Start from nothing consumed: book := map[], next := 1, used := 0. Every invariant holds
     there with no step (Replay and MaxSeqNo of an empty prefix are map[] and 0).            R3
  2. A scan loop over rx that stops at the first gap: while used < |rx| and rx[used]'s seqNo
     is at most next. A duplicate stays inside the loop and is passed over.                 R4
  3. Five invariants, the two bounds first (each invariant's well-formedness, its index and
     slice bounds, is checked using only those above it):
       used stays in range:                         used <= |rx|                            R4
       next stays in range:                         1 <= next <= |log| + 1                  R5
       the book is the replay of the applied ops:  book == Replay(log[..next - 1])          R3, W2
       next is one past the highest seqNo passed:  next == MaxSeqNo(rx[..used]) + 1         R5
       every message passed was in order:           forall k :: 0 <= k < used ==> …         R4
         (the guard's fact, written with MaxSeqNo(rx[..k]) instead of next: next keeps
         growing, MaxSeqNo(rx[..k]) does not)
     Faithful(log, rx) gives rx[used]'s seqNo range and its op as soon as the term rx[used]
     appears: no step (that range is what keeps next <= |log| + 1).                          R1
  4. In the body, first, before used advances: unfold MaxSeqNo one message (the R2 step on rx,
     every pass). If rx[used].seqNo == next: unfold Replay one log entry (the R2 step on log),
     apply rx[used].op to the book with Apply, and advance next. In every case advance used. R2
  5. After the loop: gap := used < |rx|. The negated guard gives the gap ensures: no step.  R4
  Checkpoints (try each on a copy with tools/check-file <copy>). Steps 1–5 without the R2
  step on rx: one error, "this invariant could not be proved to be maintained by the loop", on
  the MaxSeqNo invariant. Without the R2 step on log: the same error on the book invariant.
  With only 1 <= next as the next bound: "a postcondition could not be proved on this return
  path" on ensures 1 <= next <= |log| + 1, and "upper bound below lower bound or above length
  of sequence" at log[..next - 1] in the book invariant. Without the used bound: the
  postcondition error on ensures used <= |rx|, the upper-bound error at rx[..used] and at
  rx[..k], and "index out of range" at rx[k] (four errors). The last invariant written with
  next (rx[k].seqNo <= next, true but too weak): the postcondition error on the forall ensures.
  Guard rx[used].seqNo == next (a duplicate taken for a gap): the postcondition error on
  ensures gap ==> rx[used].seqNo > next (rx = [Msg(1, op), Msg(1, op)] stops at the second
  copy, which is no gap). Guard rx[used].seqNo <= next + 1 (a gap passed over): "this
  invariant could not be proved to be maintained by the loop" on the MaxSeqNo invariant
  (rx = [Msg(2, op)] is consumed with next still 1, but MaxSeqNo is now 2).
*/

// BEGIN SPEC
datatype Entry = Entry(px: int, qty: nat)

datatype Op = Add(id: nat, e: Entry) | Modify(id: nat, qty: nat) | Delete(id: nat)

datatype Msg = Msg(seqNo: nat, op: Op)

function Apply(book: map<nat, Entry>, op: Op): map<nat, Entry> {
  match op
  case Add(id, e) => if id in book then book else book[id := e]
  case Modify(id, q) => if id !in book then book else book[id := book[id].(qty := q)]
  case Delete(id) => book - {id}
}

ghost function Replay(log: seq<Op>): map<nat, Entry> {
  if |log| == 0 then map[] else Apply(Replay(log[..|log| - 1]), log[|log| - 1])
}

ghost function MaxSeqNo(s: seq<Msg>): nat {
  if |s| == 0 then 0
  else if s[|s| - 1].seqNo > MaxSeqNo(s[..|s| - 1]) then s[|s| - 1].seqNo
  else MaxSeqNo(s[..|s| - 1])
}

ghost predicate Faithful(log: seq<Op>, rx: seq<Msg>) {
  forall k :: 0 <= k < |rx| ==> 1 <= rx[k].seqNo <= |log| && rx[k].op == log[rx[k].seqNo - 1]
}

method Handle(ghost log: seq<Op>, rx: seq<Msg>) returns (book: map<nat, Entry>, next: nat, used: nat, gap: bool)
  requires Faithful(log, rx)
  ensures 1 <= next <= |log| + 1
  ensures book == Replay(log[..next - 1])
  ensures used <= |rx|
  ensures next == MaxSeqNo(rx[..used]) + 1
  ensures forall k :: 0 <= k < used ==> rx[k].seqNo <= MaxSeqNo(rx[..k]) + 1
  ensures gap <==> used < |rx|
  ensures gap ==> rx[used].seqNo > next
// END SPEC
{
  book := map[];
  next := 1;
  used := 0;
  while used < |rx| && rx[used].seqNo <= next
    invariant used <= |rx|
    invariant 1 <= next <= |log| + 1
    invariant book == Replay(log[..next - 1])
    invariant next == MaxSeqNo(rx[..used]) + 1
    invariant forall k :: 0 <= k < used ==> rx[k].seqNo <= MaxSeqNo(rx[..k]) + 1
  {
    // WHY: MaxSeqNo peels off the LAST message; it unfolds on rx[..used + 1] only after this step.
    assert rx[..used + 1][..used] == rx[..used];
    if rx[used].seqNo == next {
      // WHY: Replay peels off the LAST entry; it unfolds on log[..next] only after this step.
      assert log[..next][..next - 1] == log[..next - 1];
      book := Apply(book, rx[used].op);
      next := next + 1;
    }
    used := used + 1;
  }
  gap := used < |rx|;
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The handler's state is book plus next, and two refinement invariants tie them to ghost
    spec functions: book is the replay of the first next - 1 log entries (R3, W2), and next is
    one past MaxSeqNo of the messages passed (R5). The loop is a scan that stops at the first
    gap (R4), and the fidelity precondition is what connects rx[used] to the log (R1).
H2. Guard: used < |rx| && rx[used].seqNo <= next. Invariants: the two bounds (R4, R5), the book
    invariant (R3), the MaxSeqNo invariant (R5), and the last ensures with used as the bound
    (R4's "every element passed"). Two R2 steps: on rx in every pass, on log in the applying
    branch, each before the variable it slices changes.
H3. The five invariants, in this order:
      invariant used <= |rx|
      invariant 1 <= next <= |log| + 1
      invariant book == Replay(log[..next - 1])
      invariant next == MaxSeqNo(rx[..used]) + 1
      invariant forall k :: 0 <= k < used ==> rx[k].seqNo <= MaxSeqNo(rx[..k]) + 1
    First in the body: assert rx[..used + 1][..used] == rx[..used];
    Applying branch: assert log[..next][..next - 1] == log[..next - 1]; then
    book := Apply(book, rx[used].op); next := next + 1;
*/
