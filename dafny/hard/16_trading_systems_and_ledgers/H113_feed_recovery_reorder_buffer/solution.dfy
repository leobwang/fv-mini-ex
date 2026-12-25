// H113 | Feed recovery with reorder buffer and snapshot | 60-120 min | class, ghost const, Valid(), modifies this, drain loop, decreases, old() in invariants, map comprehension, set-comprehension membership, refinement invariant, milestones, trading systems
// GOAL
//   A market-data feed handler that tolerates out-of-order and duplicate messages and
//   resynchronises from book snapshots. The named subset: ITCH-style (Nasdaq's market-data
//   protocol) Add/Modify/Delete order messages, a reorder buffer, and book snapshots from the
//   exchange's recovery channel; no executions and no retransmission requests. The exchange
//   keeps a log: log[j] is the op with sequence number (seqNo) j + 1. An op changes the order
//   book, a map from order id to Entry(px, qty) (limit price px in integer ticks, quantity qty
//   in integer lots): Add(id, e) inserts a new id, Modify(id, q) sets the qty of an id in the
//   book, Delete(id) removes it; an Add of an id already in the book or a Modify of an unknown
//   id is a no-op. Apply(book, op) is that effect of one op, and Replay(log) folds Apply over
//   the log from the empty book. A message Msg(seqNo, op) is faithful, FaithfulMsg(log, m),
//   when 1 <= seqNo <= |log| and op == log[seqNo - 1]: messages are never corrupted.
//   Faithful(log, rx) says every message in the sequence rx is faithful.
//   A Handler keeps the book, next (the seqNo it expects) and buf, its reorder buffer: a message
//   that arrives early (seqNo > next) waits in buf, keyed by its seqNo, until the gap before it
//   closes. log is a ghost const: specs may read it, the code never does. Valid() is the class
//   invariant: 1 <= next <= |log| + 1, book is the replay of the first next - 1 log entries, and
//   every buffered seqNo s satisfies next < s <= |log| with buf[s] the op log[s - 1].
//   Write Receive(m): a message with seqNo == next is applied, and then every buffered message
//   that now continues the run is applied too (the drain); a later one is buffered; an earlier
//   one is a duplicate and is dropped. Write Snapshot(s, snap): snap is the exchange's book after
//   seqNo s (Replay(log[..s])); a snapshot ahead of the handler (s >= next: it covers at least
//   one seqNo not yet applied) replaces the book, moves next to s + 1, discards the buffered
//   messages it covers (seqNo <= s) and drains; a snapshot not ahead (s < next) is ignored.
//   Both keep Valid(), never move next back, and never lose a buffered message: each one ends
//   up below next (applied, or covered by an installed snapshot) or still buffered. Then write
//   RunAll. Channel model: reorder + duplicate with no loss. Here that is Faithful(log, rx)
//   plus: every seqNo in 1..|log| is in SeqNos(rx), the set of seqNos received. RunAll makes a
//   new handler for log (fresh(h): allocated by this call), has it receive rx in order, and
//   returns it Valid() with the whole log applied. The frozen MustTerminate at
//   the end calls Receive, Snapshot and RunAll from a method that must terminate, so none of
//   them may be declared `decreases *`: Dafny proves partial correctness, and a method that never
//   returns would satisfy every ensures.
//
// GUIDE
//   Entries R1–R7: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each declaration with a hole below has a SKELETON: the order in which those entries are used,
//   milestones included.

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

ghost predicate FaithfulMsg(log: seq<Op>, m: Msg) {
  1 <= m.seqNo <= |log| && m.op == log[m.seqNo - 1]
}

ghost predicate Faithful(log: seq<Op>, rx: seq<Msg>) {
  forall k :: 0 <= k < |rx| ==> FaithfulMsg(log, rx[k])
}

function SeqNos(rx: seq<Msg>): set<nat> {
  set k | 0 <= k < |rx| :: rx[k].seqNo
}
// END SPEC

// MILESTONE (optional: change or delete)
// Replaying one more log entry is one more Apply.
lemma ReplaySnoc(log: seq<Op>, n: nat)
  requires n < |log|
  ensures Replay(log[..n + 1]) == Apply(Replay(log[..n]), log[n])
{
  assert log[..n + 1][..n] == log[..n];
}

// BEGIN SPEC
class Handler {
  ghost const log: seq<Op>
  var book: map<nat, Entry>
  var next: nat
  var buf: map<nat, Op>

  ghost predicate Valid()
    reads this
  {
    && 1 <= next <= |log| + 1
    && book == Replay(log[..next - 1])
    && (forall s :: s in buf ==> next < s <= |log| && buf[s] == log[s - 1])
  }

  constructor (ghost l: seq<Op>)
    ensures Valid()
    ensures log == l && next == 1 && buf == map[]
  {
    log := l;
    book := map[];
    next := 1;
    buf := map[];
  }
// END SPEC

  /* SKELETON · Drain
    1. ReplaySnoc (milestone, above the class): replaying one more log entry is one more
       Apply. One step: the extensionality assert that lets Replay unfold on log[..n + 1].     R1
    2. Loose() (milestone): Valid() with one comparison relaxed, so that next itself may be
       buffered. That is the state right after an apply: next has moved up by one and may now
       be a buffered seqNo. Keep Valid's three conjuncts, in the same order.                  R3
    3. Drain (milestone): a loop `while next in buf`. Each pass applies buf[next] to the book
       (call ReplaySnoc at next - 1 first), removes next from buf, and moves next up by one.  R1
    4. A measure: the guard is not a comparison, so Dafny guesses none. Count how far next
       still is from |log| + 1 (Loose bounds every buffered seqNo by |log|, so while the guard
       holds that distance is positive).                                                     R2
    5. Two invariants: Loose() itself (Valid() is false on entry, when next is buffered), and
       the no-loss clause in the shape forall t :: t in old(buf) ==> …, with old(buf) for the
       buffer at entry: each such message is below next or still buffered.                   R3, R4
    6. After the loop, next !in buf and Loose() give Valid(): no step. old(next) <= next needs
       no step either, with this measure: Dafny knows a loop measure never exceeds its value on
       entry (W1's probe).
    Checkpoints (try each on a copy with tools/check-file <copy>). Without ReplaySnoc's
    extensionality assert: "a postcondition could not be proved on this return path" on
    ReplaySnoc's ensures (Replay does not unfold on log[..n + 1]). Without the decreases
    clause: "cannot prove termination; try supplying a decreases clause for the loop" at the
    while. With decreases |buf| instead: "Verification out of resource (Handler.Drain)".
    With invariant Valid() for Loose(): "this loop invariant could not be proved on entry",
    related location Valid's buf conjunct (next = 3 with message 3 buffered). Without the
    no-loss invariant: "a postcondition could not be proved on this return path" on Drain's
    no-loss ensures. Without the ReplaySnoc call: "this invariant could not be proved to be
    maintained by the loop" on Loose(), related location its book conjunct. Without removing
    next from buf: the same error, related location Loose's buf conjunct (the applied message
    stays buffered below the new next).
  */

  // MILESTONE (optional: change or delete; Drain uses Loose)
  // Valid(), except that next itself may be buffered (the state just after an apply).
  ghost predicate Loose()
    reads this
  {
    && 1 <= next <= |log| + 1
    && book == Replay(log[..next - 1])
    && (forall s :: s in buf ==> next <= s <= |log| && buf[s] == log[s - 1])
  }

  // MILESTONE (optional: change or delete)
  // Apply the buffered run that starts at next.
  method Drain()
    requires Loose()
    modifies this
    ensures Valid()
    ensures old(next) <= next
    ensures forall t :: t in old(buf) ==> t < next || t in buf
  {
    while next in buf
      invariant Loose()
      invariant forall t :: t in old(buf) ==> t < next || t in buf
      // WHY: the guard is a membership test, so Dafny guesses no measure; |buf| runs out of resource.
      decreases |log| + 1 - next
    {
      ReplaySnoc(log, next - 1);
      book := Apply(book, buf[next]);
      buf := buf - {next};
      next := next + 1;
    }
  }

  /* SKELETON · Receive
    1. Three cases on m.seqNo against next.
    2. m.seqNo == next: call ReplaySnoc at next - 1, apply m.op, move next up by one. That
       leaves Loose(), not Valid() (next may now be buffered), so call Drain.                R1, R5
    3. m.seqNo > next: buffer it, buf[m.seqNo := m.op]. No step: m is faithful, so Valid()
       holds (a duplicate of a buffered message writes the same op again).
    4. m.seqNo < next: a duplicate of an applied message. Do nothing.
    After the call to Drain the verifier knows of this's fields only Drain's ensures (R5): its
    no-loss clause and old(next) <= next are what give Receive's last three ensures, no step.
    Checkpoints (try each on a copy with tools/check-file <copy>). Without the ReplaySnoc call:
    "a precondition for this call could not be proved" at Drain(), related location Loose's
    book conjunct. Without the Drain call: "a postcondition could not be proved on this return
    path" on ensures Valid(), related location Valid's buf conjunct (message 2 buffered, then
    message 1 arrives: next = 2 is buffered). Buffering only seqNo > next + 1: the
    postcondition error on ensures m.seqNo < next || m.seqNo in buf (message next + 1 is
    dropped). Drain's no-loss ensures deleted: the postcondition error on the no-loss ensures,
    here and in Snapshot. Drain's old(next) <= next deleted: 4 postcondition errors, on
    Receive's old(next) <= next and its last ensures, and on Snapshot's old(next) <= next and
    s < next (the short ./check output shows only the last errors in full; ./check -v shows all).
  */

// BEGIN SPEC
  method Receive(m: Msg)
    requires Valid() && FaithfulMsg(log, m)
    modifies this
    ensures Valid()
    ensures old(next) <= next
    ensures forall t :: t in old(buf) ==> t < next || t in buf
    ensures m.seqNo < next || m.seqNo in buf
// END SPEC
  {
    if m.seqNo == next {
      ReplaySnoc(log, next - 1);
      book := Apply(book, m.op);
      next := next + 1;
      Drain();
    } else if m.seqNo > next {
      buf := buf[m.seqNo := m.op];
    }
  }

  /* SKELETON · Snapshot
    1. A guard: apply the snapshot only when next <= s (it is ahead of the handler). One not
       ahead (s < next) is ignored: with nothing changed every ensures holds, no step. (The
       guard next - 1 <= s verifies too: at s = next - 1 the snapshot equals the book.)
    2. Applying it: book := snap and next := s + 1. Valid's book conjunct then holds by the
       precondition on snap, no step.
    3. Prune buf to the seqNos above s with a map comprehension over buf's keys.             R6
    4. Call Drain: the pruned buffer may hold s + 1, which is the new next.                  R5
    Checkpoints (try each on a copy with tools/check-file <copy>). Without the guard (every
    snapshot applied): "a postcondition could not be proved on this return path" on ensures
    old(next) <= next (s = 0 at next = 3 moves next back to 1). Guard next < s: the
    postcondition error on ensures s < next (a snapshot at s = next is ignored). Without the
    prune, or with a prune that keeps seqNo s: "a precondition for this call could not be
    proved" at Drain(), related location Loose's buf conjunct (message s still buffered below
    the new next). A prune that also drops seqNo s + 1: the postcondition error on the no-loss
    ensures (buffered message s + 1 is discarded). Without the Drain call: the postcondition error on ensures
    Valid(), related location Valid's buf conjunct.
  */

// BEGIN SPEC
  method Snapshot(s: nat, snap: map<nat, Entry>)
    requires Valid() && s <= |log| && snap == Replay(log[..s])
    modifies this
    ensures Valid()
    ensures old(next) <= next
    ensures s < next
    ensures forall t :: t in old(buf) ==> t < next || t in buf
// END SPEC
  {
    if next <= s {
      book := snap;
      next := s + 1;
      buf := map t | t in buf && t > s :: buf[t];
      Drain();
    }
  }
}

/* SKELETON · RunAll
  1. h := new Handler(log), then for i := 0 to |rx|: h.Receive(rx[i]).
  2. Two invariants. h.Valid(): Receive requires it, and the loop forgets h's fields except
     what an invariant keeps. And coverage: every message received so far is below h.next or
     buffered, in the shape forall k :: 0 <= k < i ==> …. Receive's last three ensures keep
     it, no step: older messages by monotone next and no loss, rx[i] by the last ensures.   R5, W2
  3. After the loop, h.next == |log| + 1 by contradiction: if h.next <= |log|, then h.next is
     in SeqNos(rx), so some rx[k] has seqNo h.next; coverage says it is below h.next or
     buffered, and Valid() says neither. The verifier does this once h.next in SeqNos(rx) is
     written: assert it inside `if h.next <= |log| { … }`.                                   R7
  4. h.book == Replay(log): Valid() gives Replay(log[..|log|]); one extensionality assert.    R1
  5. ensures fresh(h) && h.Valid() && h.log == log: no step (the h.Valid() invariant, h made
     here, log a const set by the constructor).
  Checkpoints (try each on a copy with tools/check-file <copy>). Without the h.Valid()
  invariant: 5 errors, four of them "a precondition for this call could not be proved" at
  h.Receive(rx[i]) with related locations in Valid's body, the fifth the postcondition error
  on ensures fresh(h) && h.Valid() && h.log == log. Without the coverage invariant, or
  without the SeqNos assert: "a postcondition could not be proved on this return path" on
  ensures h.next == |log| + 1 only (the book ensures below it passes, since a failed ensures
  is assumed while the later ones are checked). Without the extensionality assert: the same
  error on ensures h.book == Replay(log); without it and the coverage invariant: both.
*/

// BEGIN SPEC
method RunAll(ghost log: seq<Op>, rx: seq<Msg>) returns (h: Handler)
  requires Faithful(log, rx)
  requires forall s :: 1 <= s <= |log| ==> s in SeqNos(rx)
  ensures fresh(h) && h.Valid() && h.log == log
  ensures h.next == |log| + 1
  ensures h.book == Replay(log)
// END SPEC
{
  h := new Handler(log);
  for i := 0 to |rx|
    invariant h.Valid()
    invariant forall k :: 0 <= k < i ==> rx[k].seqNo < h.next || rx[k].seqNo in h.buf
  {
    h.Receive(rx[i]);
  }
  if h.next <= |log| {
    // WHY: the requires is a forall over seqNos; this term instantiates it at h.next.
    assert h.next in SeqNos(rx);
  }
  assert log[..|log|] == log;
}

// BEGIN SPEC
// Every method above must terminate: this caller is required to terminate, so a method it
// reaches cannot be declared `decreases *` (a non-terminating method proves any ensures).
method MustTerminate(h: Handler, m: Msg, s: nat, snap: map<nat, Entry>,
                     ghost log: seq<Op>, rx: seq<Msg>)
  requires h.Valid() && FaithfulMsg(h.log, m)
  requires s <= |h.log| && snap == Replay(h.log[..s])
  requires Faithful(log, rx)
  requires forall t :: 1 <= t <= |log| ==> t in SeqNos(rx)
  modifies h
{
  h.Receive(m);
  h.Snapshot(s, snap);
  var h2 := RunAll(log, rx);
}
// END SPEC

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Receive and Snapshot share one piece: Drain, which applies the buffered run starting at
    next. It starts from a state that is Valid() except that next may be buffered (Loose, R3)
    and ends Valid(). W1 is the same loop on a trail of flags (R2, R3, R4). RunAll is a loop
    with a coverage invariant (W2) and one membership assert at the end (R7).
H2. Loose: Valid() with `next < s` relaxed to `next <= s`. Drain: `while next in buf`,
    decreases |log| + 1 - next (R2), invariants Loose() and the no-loss clause over old(buf)
    (R4). Snapshot prunes with a map comprehension (R6). RunAll's coverage invariant says every
    rx[k] already received is below h.next or in h.buf; Receive's ensures maintain it (R5).
H3. Drain's loop:
      while next in buf
        invariant Loose()
        invariant forall t :: t in old(buf) ==> t < next || t in buf
        decreases |log| + 1 - next
    Snapshot's prune: buf := map t | t in buf && t > s :: buf[t];
    RunAll after the loop: if h.next <= |log| { assert h.next in SeqNos(rx); }
                           assert log[..|log|] == log;
*/
