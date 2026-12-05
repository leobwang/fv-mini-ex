// M216 | Consistent one-sided READ with per-line versions | 15-20 min | state machine, append-only ghost history, learner-written inductive invariant, guarded indexing, existential witness, counterexample trace, rdma, InfiniBand RC, FaRM
// GOAL
//   A client reads one remote object with a single one-sided RDMA READ while the CPU that owns
//   the object overwrites it. InfiniBand (IB) subset: RC (Reliable Connection) transport only,
//   and the queue pair (QP, the pair of send and receive queues a connection uses) is already in
//   RTS. QP states: RESET, INIT, RTR (ready to receive), RTS (ready to send), ERR; the drain and
//   error states SQD/SQE are omitted. ModifyQP (the call that changes a QP's state) has the edges
//   RESET->INIT, INIT->INIT, INIT->RTR, RTR->RTS, RTS->RTS, any->RESET, any->ERR. PostSend
//   (queueing a send-side request such as a READ) is legal only in RTS, PostRecv (queueing a
//   receive buffer) in INIT, RTR or RTS. None of this appears in the model below. One READ request
//   inside one registered memory region. Not modeled: memory windows, posts in ERR being flushed,
//   zero-length requests. There is no channel model: RC retries a lost or duplicated READ below
//   this level. The reordering that matters is inside the responder's NIC, which reads (DMAs) the
//   object's words in ANY order, not address order, interleaved with the CPU's writes.
//   (a) Per-line versions. The object is L = 4 cache lines. Each Line(ver, val) is read and written
//   atomically (64-byte line atomicity is a model assumption). hist is a ghost, append-only list
//   of the objects the writer has started, oldest first, each a seq of L values; the newest may
//   still be only partly written. Version v means hist[v]. Option<T> is None or Some(val). A State
//   has mem (the L lines), snap (what the READ has sampled so far, None for a line not read yet)
//   and hist. Init: hist holds one object, line j is Line(0, hist[0][j]), snap is all None.
//   Steps: Begin(obj) appends obj to hist, allowed only once every line carries the newest
//   version |hist| - 1; Write(j) stores Line(newest version, newest object's value at j) into
//   line j, lines in any order; Sample(j) copies line j into snap[j], each line once, in any
//   order, interleaved with the writer. Next(s, s') means some Step leads from s to s'.
//   ReaderAccepts(s): every line is sampled and all carry one version v. Snapshot(snap) is the L
//   sampled values. Safe(s): an accepted Snapshot equals hist[v]. Safe alone is not inductive.
//   Write the body of the ghost predicate Inv, a stronger invariant. The frozen lemmas InitInv
//   (Init ==> Inv), InvStep (Inv && Next ==> Inv) and InvSafe (Inv ==> Safe) have empty bodies,
//   so they must follow from your Inv by themselves. ./check accepts your own declarations
//   outside the spec regions.
//   (b) Header/footer check. Four words mem = [header, data0, data1, footer]; the data words carry
//   no version. HFInit: hist holds one object of 2 values, header = footer = 0, the data words
//   are hist[0], snap is all None. Steps: HFBegin(obj), allowed only when header == footer (no
//   write in progress), appends obj and writes footer := the new version |hist| - 1 (counted
//   after the append); HFWrite(j) writes data word j of the newest object, words in any order;
//   HFEnd, once the data equal the newest object, writes header := footer; HFSample(j) samples
//   word j, each once, in any order. HFReaderAccepts: all four words sampled, sampled header ==
//   sampled footer. Were the words read in address order (header first, footer last), this check
//   would be sound. HFIsTrace(t): t[0] satisfies HFInit and each pair of neighbours is one HFNext
//   step. Prove TornRead: some trace ends in an accepted READ whose two data words (Torn) equal
//   no hist entry.
//   Init, Next and the predicates built on them are ghost: code cannot call them.
//
// GUIDE
//   Entries R1–R3, W1–W2: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The predicate and the lemma below have a SKELETON each: the order in which those entries
//   are used.

// BEGIN SPEC
const L := 4

datatype Option<T> = None | Some(val: T)

datatype Line = Line(ver: nat, val: int)

datatype State = State(mem: seq<Line>, snap: seq<Option<Line>>, hist: seq<seq<int>>)

ghost predicate Init(s: State)
{
  && |s.hist| == 1 && |s.hist[0]| == L
  && s.mem == seq(L, j requires 0 <= j < L => Line(0, s.hist[0][j]))
  && s.snap == [None, None, None, None]
}

datatype Step = Begin(obj: seq<int>) | Write(j: int) | Sample(j: int)

ghost predicate NextStep(s: State, s': State, st: Step)
{
  && |s.mem| == L && |s.snap| == L && |s.hist| > 0 && |s.hist[|s.hist| - 1]| == L
  && match st
     case Begin(obj) =>
       && |obj| == L
       && (forall j :: 0 <= j < L ==> s.mem[j].ver == |s.hist| - 1)
       && s' == s.(hist := s.hist + [obj])
     case Write(j) =>
       && 0 <= j < L
       && s' == s.(mem := s.mem[j := Line(|s.hist| - 1, s.hist[|s.hist| - 1][j])])
     case Sample(j) =>
       && 0 <= j < L && s.snap[j].None?
       && s' == s.(snap := s.snap[j := Some(s.mem[j])])
}

ghost predicate Next(s: State, s': State)
{
  exists st :: NextStep(s, s', st)
}

ghost predicate ReaderAccepts(s: State)
{
  && |s.snap| == L
  && (forall j :: 0 <= j < L ==> s.snap[j].Some?)
  && (forall j :: 0 <= j < L ==> s.snap[j].val.ver == s.snap[0].val.ver)
}

ghost function Snapshot(snap: seq<Option<Line>>): seq<int>
  requires |snap| == L && forall j :: 0 <= j < L ==> snap[j].Some?
{
  seq(L, j requires 0 <= j < L => snap[j].val.val)
}

ghost predicate Safe(s: State)
{
  ReaderAccepts(s) ==>
    && s.snap[0].val.ver < |s.hist|
    && Snapshot(s.snap) == s.hist[s.snap[0].val.ver]
}
// END SPEC

/* SKELETON · Inv
  Inv(s) is a conjunction, one conjunct per line with a leading &&, so a line can be commented
  out. A later line may index only what an earlier line (or an earlier part of its own line) has
  shown to be in range (R1).
  1. Shapes: mem and snap have L entries.                                                    R1
  2. Every object in hist has L values: a forall over the versions v < |s.hist|.             R1
  3. Every sampled line is right: for each j with s.snap[j].Some?, its version names an entry of
     hist (the guard, first), and its value is that entry's value at the line's own position j.
     A forall over j < L, about s.snap[j].val.                                               R1
     This is what InvSafe needs.
  4. Line 3 alone is not kept by a Sample step: Sample copies a MEMORY line, and nothing says
     that line is right. Add the same fact for every memory line s.mem[j] (no Some? guard).   R2
  Checkpoints, each on a copy with your lines (the solution's Inv has exactly these four, in
  this order). Inv := true, as in the stub: two errors, both "a postcondition could not be
  proved on this return path" at InvSafe's `{`, related locations ensures Safe(s) and, inside
  Safe, the line `&& s.snap[0].val.ver < |s.hist|` and the line `&& Snapshot(s.snap) == …`.
  Lines 1-3 without line 4: one error, the same message at InvStep's `{`, related locations
  ensures Inv(s') and your line 3. Without line 2: three errors, "index out of range" at the
  `s.hist[…][j]` of lines 3 and 4, and the InvSafe error whose related location is the
  `Snapshot(s.snap) == …` line of Safe. Without line 1: two errors, "index out of range" at
  the first `s.snap[j]` of line 3 and the first `s.mem[j]` of line 4. Line 3 with its value
  part before its version guard: one error, "index out of range" at that `s.hist[…]`.
  Try a checkpoint on a copy: tools/check-file <copy>
*/

// BEGIN SPEC
ghost predicate Inv(s: State)
// END SPEC
{
  && |s.mem| == L && |s.snap| == L
  // WHY: lines 3 and 4 index hist[ver] at position j; this line puts j in range.
  && (forall v :: 0 <= v < |s.hist| ==> |s.hist[v]| == L)
  && (forall j :: 0 <= j < L && s.snap[j].Some? ==>
        s.snap[j].val.ver < |s.hist| && s.snap[j].val.val == s.hist[s.snap[j].val.ver][j])
  // WHY: the sampled clause alone is not inductive: Sample copies a memory line, so this
  // clause about the memory lines is what keeps the one above true.
  && (forall j :: 0 <= j < L ==>
        s.mem[j].ver < |s.hist| && s.mem[j].val == s.hist[s.mem[j].ver][j])
}

// BEGIN SPEC
lemma InitInv(s: State)
  requires Init(s)
  ensures Inv(s)
{}

lemma InvStep(s: State, s': State)
  requires Inv(s) && Next(s, s')
  ensures Inv(s')
{}

lemma InvSafe(s: State)
  requires Inv(s)
  ensures Safe(s)
{}
// END SPEC

// BEGIN SPEC
// mem[0] is the header, mem[1] and mem[2] the data words, mem[3] the footer.
datatype HFState = HFState(mem: seq<int>, snap: seq<Option<int>>, hist: seq<seq<int>>)

ghost predicate HFInit(s: HFState)
{
  && |s.hist| == 1 && |s.hist[0]| == 2
  && s.mem == [0, s.hist[0][0], s.hist[0][1], 0]
  && s.snap == [None, None, None, None]
}

datatype HFStep = HFBegin(obj: seq<int>) | HFWrite(j: int) | HFEnd | HFSample(j: int)

ghost predicate HFNextStep(s: HFState, s': HFState, st: HFStep)
{
  && |s.mem| == 4 && |s.snap| == 4 && |s.hist| > 0 && |s.hist[|s.hist| - 1]| == 2
  && match st
     case HFBegin(obj) =>
       && |obj| == 2 && s.mem[0] == s.mem[3]
       && s' == s.(hist := s.hist + [obj], mem := s.mem[3 := |s.hist|])
     case HFWrite(j) =>
       && 1 <= j <= 2
       && s' == s.(mem := s.mem[j := s.hist[|s.hist| - 1][j - 1]])
     case HFEnd =>
       && s.mem[1..3] == s.hist[|s.hist| - 1]
       && s' == s.(mem := s.mem[0 := s.mem[3]])
     case HFSample(j) =>
       && 0 <= j < 4 && s.snap[j].None?
       && s' == s.(snap := s.snap[j := Some(s.mem[j])])
}

ghost predicate HFNext(s: HFState, s': HFState)
{
  exists st :: HFNextStep(s, s', st)
}

ghost predicate HFIsTrace(t: seq<HFState>)
{
  |t| >= 1 && HFInit(t[0]) && forall k :: 0 <= k < |t| - 1 ==> HFNext(t[k], t[k + 1])
}

ghost predicate HFReaderAccepts(s: HFState)
{
  |s.snap| == 4 && (forall j :: 0 <= j < 4 ==> s.snap[j].Some?) && s.snap[0] == s.snap[3]
}

ghost predicate Torn(s: HFState)
{
  && HFReaderAccepts(s)
  && forall v :: 0 <= v < |s.hist| ==> [s.snap[1].val, s.snap[2].val] != s.hist[v]
}
// END SPEC

/* SKELETON · TornRead
  1. Plan the run on paper first. The check compares header and footer only. Which order of
     the four samples lets the READ see the SAME version number at both ends while one data
     word is old and the other new? Remember the writer's order: footer, data, header.
     Six steps are enough: four samples, one HFBegin, one HFWrite.                           W2
  2. Name the states s0, s1, … with `var`, as datatype literals, each one step after the one
     before. hist[0]'s values are yours to choose (HFInit makes the data words equal to it and
     header = footer = 0); HFBegin's obj must differ from it in both words.                  W2
  3. Every step hides an `exists st` inside HFNext: assert HFNextStep at its two states and its
     label, once per step.                                                                R3, W2
  4. Return the states as a sequence literal. Torn needs no step: on literals the verifier
     refutes `[a, b] != hist[v]` for both entries by itself.
  Checkpoints, each on a copy of the solution. The stub (empty body): five errors (Dafny shows
  at most five per lemma), all "a postcondition could not be proved on this return path" at
  TornRead's `{`. Four have the related location `HFIsTrace(t)` in the ensures, then a part of
  HFIsTrace or HFInit; the fifth points at `Torn(…)` in the ensures. Without any one step-3
  assert: one error, the same message, related locations the `HFIsTrace(t)` part of the ensures
  and the `forall` inside HFIsTrace. A state that is not what its step leaves (s3 with the
  footer still 0, say): one error, "assertion might not hold" at that step's assert, related
  location the `s' == …` line of the step's case in HFNextStep.
  Try a checkpoint on a copy: tools/check-file <copy>
*/

// BEGIN SPEC
lemma TornRead() returns (t: seq<HFState>)
  ensures HFIsTrace(t) && Torn(t[|t| - 1])
// END SPEC
{
  var h0 := [[0, 0]];
  var h1 := [[0, 0], [1, 1]];
  var s0 := HFState([0, 0, 0, 0], [None, None, None, None], h0);
  // WHY: the footer is written first, so the READ must see it before the writer starts ...
  var s1 := HFState([0, 0, 0, 0], [None, None, None, Some(0)], h0);
  var s2 := HFState([0, 0, 0, 0], [None, Some(0), None, Some(0)], h0);
  var s3 := HFState([0, 0, 0, 1], [None, Some(0), None, Some(0)], h1);
  var s4 := HFState([0, 0, 1, 1], [None, Some(0), None, Some(0)], h1);
  var s5 := HFState([0, 0, 1, 1], [None, Some(0), Some(1), Some(0)], h1);
  // ... and the header is written last, so it still says 0: header == footer, data [0, 1].
  var s6 := HFState([0, 0, 1, 1], [Some(0), Some(0), Some(1), Some(0)], h1);
  // WHY: HFNext hides an `exists st`; the verifier never picks a label by itself.
  assert HFNextStep(s0, s1, HFSample(3));
  assert HFNextStep(s1, s2, HFSample(1));
  assert HFNextStep(s2, s3, HFBegin([1, 1]));
  assert HFNextStep(s3, s4, HFWrite(2));
  assert HFNextStep(s4, s5, HFSample(2));
  assert HFNextStep(s5, s6, HFSample(0));
  t := [s0, s1, s2, s3, s4, s5, s6];
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Inv is the per-line fact "a line's value is the hist entry its version names, at its own
    position", for the sampled lines AND the memory lines they are copied from (R2, W1), with
    guards first (R1). TornRead: the footer is written FIRST, so read it before the writer
    starts; the header is written LAST, so read it last, while the writer is still mid-update
    (before HFEnd copies the new footer into it) (R3, W2).
H2. Inv: shapes; every hist entry has L values; the sampled clause; the memory clause.
    TornRead: sample the footer and data0 first, then HFBegin and write data1 only, then sample
    data1 and the header.
H3. && (forall j :: 0 <= j < L && s.snap[j].Some? ==>
          s.snap[j].val.ver < |s.hist| && s.snap[j].val.val == s.hist[s.snap[j].val.ver][j])
    and the same for s.mem[j], with `0 <= j < L ==>` as the guard.
    TornRead with hist [[0, 0]] then [[0, 0], [1, 1]]: labels HFSample(3), HFSample(1),
    HFBegin([1, 1]), HFWrite(2), HFSample(2), HFSample(0).
*/
