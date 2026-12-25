// H128 | Lossless dateline ring never gets stuck | 45-90 min | state machine, step labels, learner-written inductive invariant, Option, recursive lemma returning a value, highest occupied slot, existential conclusion, forall statement, induction over a run, trace witness, linear ring-index helpers, milestones, rdma, InfiniBand virtual lanes, lossless links, deadlock freedom
// GOAL
//   InfiniBand links are lossless: a switch forwards a packet only into a free buffer (credit-
//   based flow control), so a circle of full buffers, each waiting for the next, waits forever
//   (a deadlock). M221 proved the static half for a ring: with the dateline rule the channel
//   dependencies have no cycle. This problem proves the dynamic half: no run ever gets stuck.
//   N >= 2 switches 0 .. N - 1 form a unidirectional ring: link l goes from switch l to switch
//   Fwd(l, 1, N). Fwd(i, k, N) is i + k wrapped into 0 .. N - 1 by one `if` (never % by N).
//   Every link has one one-slot buffer per virtual lane (VL): b0[l] on VL0 and b1[l] on VL1. A
//   slot is None (free) or Some(d): a packet for destination switch d. Get(N, s, l, v) reads the
//   slot of link l on lane v, and Put(N, s, l, v, x) writes x there. WF(N, s): N >= 2 and each
//   lane has N slots. Init: WF and every slot free. Steps (Step, NextStep): Inject(src, dst)
//   puts a new packet for dst into the free slot b0[src] (src, dst switches, dst != src).
//   Move(l, v) handles the packet Some(d) on link l, lane v, arriving at switch n = Fwd(l, 1, N):
//   if n == d it is ejected (ejection is always possible); otherwise it goes on to link n, lane
//   NextVL(l, v, N, dateline), and that slot must be free. With the dateline rule (dateline ==
//   true) a packet that crosses link N - 1 (the dateline, into switch 0) moves to VL1, and every
//   other hop keeps its lane. Without it (false) every hop keeps its lane: one VL in effect,
//   since Inject uses VL0. CanMove(N, s, l, v, dateline) is exactly Move's guard and AfterMove
//   its result. Next(N, s, s', dateline): some step leads from s to s'. IsTrace(N, t,
//   dateline): t[0] satisfies Init and neighbouring states are one Next apart. Empty(s): every
//   slot is free. Stuck(N, s, dateline): some slot is full, yet no Move is enabled (an Inject
//   does not count: it cannot help a packet already in flight).
//   Prove NeverStuck: with the dateline rule, the last state of every run is not Stuck. "Not
//   Stuck" is not inductive, so you design the invariant Inv (outside the frozen spec; the
//   stub's `true` is a placeholder). The MILESTONEs are optional lemmas over it. Then prove
//   OneVLDeadlock: without the dateline rule, on a ring of 4, some run ends Stuck.
//   Named subset: InfiniBand switches with data lanes VL0 and VL1 only. A switch picks a
//   packet's lane from its service level (SL, a small class number the source writes into the
//   packet) through an SL-to-VL table indexed by input port, output port and SL. The source
//   picks an SL that records whether the route crosses the dateline, and the tables map it to
//   VL0 before the dateline hop and to VL1 from that hop on; the model keeps only the lane that
//   results. Links are lossless (one buffer per (link, VL); a packet moves only into a free
//   one, otherwise it waits): no Drop, no Dup, no reordering. The packets belong to Reliable
//   Connection (RC) traffic between queue pairs (QPs: the send/receive endpoints), but the QP
//   state machine (states RESET, INIT, RTR, RTS, ERR) plays no part here and is not modeled.
//   Not modeled: credits as counters (a slot is just free or full), VL arbitration (which
//   lane a link serves first), routes other than clockwise, the QP verbs and their errors.
//
// GUIDE
//   Entries R1–R7, W1–W2: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each lemma below with a hole has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
datatype Option<T> = None | Some(value: T)

function Fwd(i: int, k: int, N: int): int
  requires 0 <= i < N && 0 <= k < N
{
  if i + k < N then i + k else i + k - N
}

// b0[l], b1[l]: the slot of link l on VL0, VL1 (None: free; Some(d): a packet for switch d)
datatype State = State(b0: seq<Option<nat>>, b1: seq<Option<nat>>)

ghost predicate WF(N: int, s: State)
{
  N >= 2 && |s.b0| == N && |s.b1| == N
}

function Get(N: int, s: State, l: int, v: int): Option<nat>
  requires WF(N, s) && 0 <= l < N && 0 <= v < 2
{
  if v == 0 then s.b0[l] else s.b1[l]
}

function Put(N: int, s: State, l: int, v: int, x: Option<nat>): State
  requires WF(N, s) && 0 <= l < N && 0 <= v < 2
{
  if v == 0 then s.(b0 := s.b0[l := x]) else s.(b1 := s.b1[l := x])
}

// the lane of the next hop after link l on lane v
function NextVL(l: int, v: int, N: int, dateline: bool): int
{
  if dateline && l == N - 1 then 1 else v
}

ghost predicate Init(N: int, s: State)
{
  && WF(N, s)
  && (forall l :: 0 <= l < N ==> s.b0[l] == None && s.b1[l] == None)
}

datatype Step = Inject(src: nat, dst: nat) | Move(l: nat, v: nat)

ghost predicate CanMove(N: int, s: State, l: nat, v: nat, dateline: bool)
{
  && WF(N, s) && l < N && v < 2
  && Get(N, s, l, v).Some?
  && (Fwd(l, 1, N) == Get(N, s, l, v).value
      || Get(N, s, Fwd(l, 1, N), NextVL(l, v, N, dateline)) == None)
}

ghost function AfterMove(N: int, s: State, l: nat, v: nat, dateline: bool): State
  requires CanMove(N, s, l, v, dateline)
{
  var d := Get(N, s, l, v).value;
  var n := Fwd(l, 1, N);
  if n == d then Put(N, s, l, v, None)
  else Put(N, Put(N, s, l, v, None), n, NextVL(l, v, N, dateline), Some(d))
}

ghost predicate NextStep(N: int, s: State, s': State, st: Step, dateline: bool)
{
  match st
  case Inject(src, dst) =>
    && WF(N, s) && src < N && dst < N && src != dst && s.b0[src] == None
    && s' == s.(b0 := s.b0[src := Some(dst)])
  case Move(l, v) =>
    && CanMove(N, s, l, v, dateline)
    && s' == AfterMove(N, s, l, v, dateline)
}

ghost predicate Next(N: int, s: State, s': State, dateline: bool)
{
  exists st :: NextStep(N, s, s', st, dateline)
}

ghost predicate IsTrace(N: int, t: seq<State>, dateline: bool)
{
  && |t| >= 1
  && Init(N, t[0])
  && (forall k :: 0 <= k < |t| - 1 ==> Next(N, t[k], t[k + 1], dateline))
}

ghost predicate Empty(s: State)
{
  && (forall l :: 0 <= l < |s.b0| ==> s.b0[l] == None)
  && (forall l :: 0 <= l < |s.b1| ==> s.b1[l] == None)
}

ghost predicate Stuck(N: int, s: State, dateline: bool)
{
  !Empty(s) && forall l: nat, v: nat :: !CanMove(N, s, l, v, dateline)
}
// END SPEC

/* SKELETON · NeverStuck
  Design Inv and prove the milestones below NeverStuck first. They follow the dynamic version of
  M221's argument: take the full slot of HIGHEST rank; its next slot ranks higher, so it is free.
  1. Inv is yours. Write one conjunct per line, each starting with &&, so that an error's
     related location names one line. The solution has three roles (the formulas are yours;
     H3 has them):
       the lengths (WF), so every index is in range;
       what the destination of a packet on VL0 may be;
       what the destination of a packet on VL1 may be, compared with its link: a packet on
         VL1 has crossed the dateline once; could it ever reach link N - 1 again?             R1
  2. InvInit and InvStep: with a good Inv both empty bodies verify.
  3. Highest (milestone): Buf reads the 2N slots in rank order, Buf(N, s, Rank(N, l, v)) being
     Get(N, s, l, v). Highest(N, s, r) is the highest index below r whose slot is full, or -1.
     Recursion on r, one below r; every path assigns i (start from a default, as R2_last).    R2
  4. InvNotStuck: call Highest at r = 2 * N, then two cases, an `if` and its `else`.
     i < 0: every slot is free. Empty speaks of s.b0[l] and s.b1[l], Highest of Buf: a forall
       statement over the links, and in its body an assert naming Buf at l and at N + l
       (each equal to its slot).                                                          R4, R5
     i >= 0: turn i into its link l and lane v (i < N: VL0; otherwise VL1, link i - N), and
       let n, w be the next link and lane. If the packet is not ejected at n, slot (n, w) ranks
       higher than i (why? Inv's VL1 conjunct, and VL1 ranks above VL0), so Highest says it is
       free, but only once the term Buf(N, s, Rank(N, n, w)) is written: assert that it equals
       Get(N, s, n, w), inside `if n != <the packet's destination> { … }`. Then, outside that
       `if`, assert CanMove at (l, v): Stuck's forall is refuted by that one witness.     R3, W1
  5. InvAt: induction on the index k, the recursive call at k - 1 (with a good Inv, Dafny then
     needs no InvStep call: Traps).                                                           R6
  6. NeverStuck: InvAt at the last index, then InvNotStuck.                                   W2
  Checkpoints. Try them on a copy of your finished file with `tools/check-file <copy>` (one
  change at a time, the rest as solved).
  - The stub as given: 12 errors. NeverStuck and InvNotStuck: "a postcondition could not be
    proved on this return path" once each at the opening brace, related location the ensures.
    Highest: that message four times (the two halves of its first ensures, then the other two
    ensures), and "out-parameter 'i', which is subject to definite-assignment rules, might be
    uninitialized at this return point" at its closing brace: every path must assign i. The
    other five are OneVLDeadlock's (its SKELETON).
  - Inv without the VL1 conjunct, with it weakened to "destination < N", or Inv := WF alone:
    InvInit and InvStep still verify (a weaker Inv can be inductive and still too weak). One
    error: "assertion might not hold" on the CanMove assert, related location the
    `|| Get(N, s, Fwd(l, 1, N), …) == None` line of CanMove: the highest full slot may be a
    VL1 packet on link N - 1, whose next slot ranks lower.
  - Inv without the VL0 conjunct: 2 errors, "a postcondition could not be proved on this return
    path" at InvStep's `{` and at InvAt's `if k > 0 {`, both with related location the VL1
    conjunct: a packet crossing the dateline lands on VL1 with an unknown destination.
  - InvNotStuck without the Buf assert: the same one error as without the VL1 conjunct.
  - InvNotStuck without the CanMove assert: 1 error, the postcondition message at the `{` of
    `if n != … {`, related location ensures !Stuck(N, s, true).
  - InvNotStuck without the assert inside the forall statement: 2 errors, "possible violation
    of postcondition of forall statement", at the two halves of its ensures.
  - Highest without its recursive call, laid out as R2_last (i := r - 1, then the `if`):
    1 error, the postcondition message at Highest's `{`, related location
    `ensures i >= 0 ==> Buf(N, s, i).Some?` (i stays at r - 1, a free slot).
  - InvAt without the recursive call: 4 errors, the postcondition message at `if k > 0 {`,
    related location ensures Inv(N, t[k]) and, one per error, a half of WF or a conjunct of Inv.
  - NeverStuck without the InvAt call: 4 errors, "a precondition for this call could not be
    proved" at the InvNotStuck call, related location requires Inv(N, s) and, one per error, a
    half of WF or a conjunct of Inv.
*/

// BEGIN SPEC
lemma NeverStuck(N: int, t: seq<State>)
  requires IsTrace(N, t, true)
  ensures !Stuck(N, t[|t| - 1], true)
// END SPEC
{
  InvAt(N, t, |t| - 1);
  InvNotStuck(N, t[|t| - 1]);
}

// MILESTONE (optional: change or delete; InvInit, InvStep, InvNotStuck and InvAt use Inv)
// Inv: the inductive invariant you design (SKELETON step 1), with its first obligation.
ghost predicate Inv(N: int, s: State)
{
  && WF(N, s)
  && (forall l :: 0 <= l < N && s.b0[l].Some? ==> s.b0[l].value < N)
  // WHY: a VL1 packet is ejected before link N - 1, so it never crosses the dateline again and
  // never drops to a lower rank. Without this, InvNotStuck has no highest-rank argument.
  && (forall l :: 0 <= l < N && s.b1[l].Some? ==> l < s.b1[l].value < N)
}

lemma InvInit(N: int, s: State)
  requires Init(N, s)
  ensures Inv(N, s)
{
}

// MILESTONE (optional: change or delete)
lemma InvStep(N: int, s: State, s': State)
  requires Inv(N, s) && Next(N, s, s', true)
  ensures Inv(N, s')
{
}

// MILESTONE (optional: change or delete)
// The 2N slots in rank order (M221's rank): index l < N is link l on VL0, index N + l is link l
// on VL1. Highest(N, s, r): the highest index below r whose slot is full, or -1 if none is.
function Rank(N: int, l: int, v: int): int
{
  if v == 0 then l else N + l
}

ghost function Buf(N: int, s: State, i: int): Option<nat>
  requires WF(N, s) && 0 <= i < 2 * N
{
  if i < N then s.b0[i] else s.b1[i - N]
}

lemma Highest(N: int, s: State, r: int) returns (i: int)
  requires WF(N, s) && 0 <= r <= 2 * N
  ensures -1 <= i < r
  ensures i >= 0 ==> Buf(N, s, i).Some?
  ensures forall j :: i < j < r ==> Buf(N, s, j) == None
{
  i := r - 1;
  if r > 0 && Buf(N, s, r - 1) == None {
    i := Highest(N, s, r - 1);
  }
}

// MILESTONE (optional: change or delete)
lemma InvNotStuck(N: int, s: State)
  requires Inv(N, s)
  ensures !Stuck(N, s, true)
{
  var i := Highest(N, s, 2 * N);
  if i < 0 {
    // WHY: Empty speaks of s.b0[l] and s.b1[l], Highest's forall of Buf(N, s, j); it fires only
    // at a Buf term, so name both.
    forall l | 0 <= l < N ensures s.b0[l] == None && s.b1[l] == None {
      assert Buf(N, s, l) == s.b0[l] && Buf(N, s, N + l) == s.b1[l];
    }
  } else {
    var l, v := if i < N then i else i - N, if i < N then 0 else 1;
    var n, w := Fwd(l, 1, N), NextVL(l, v, N, true);
    if n != Get(N, s, l, v).value {
      // WHY: the next slot ranks higher than i, but Highest's "free above i" fires only at the
      // term Buf(N, s, Rank(N, n, w)).
      assert Get(N, s, n, w) == Buf(N, s, Rank(N, n, w));
    }
    // WHY: Stuck says no (l, v) can move; the verifier never invents the witness.
    assert CanMove(N, s, l, v, true);
  }
}

// MILESTONE (optional: change or delete)
// Inv holds at every index of a run.
lemma InvAt(N: int, t: seq<State>, k: nat)
  requires IsTrace(N, t, true) && k < |t|
  ensures Inv(N, t[k])
{
  if k > 0 {
    InvAt(N, t, k - 1);
  }
}

/* SKELETON · OneVLDeadlock
  1. Plan the run on paper. Without the dateline rule only VL0 is ever used. Fill all four VL0
     slots with packets that are not ejected at the next switch, so every packet waits for the
     slot ahead of it, which is full: four injections, each packet two hops from its source.
  2. Name the states s0 … s4 with `var`: s0 = State(e, e) with e the four free slots, each later
     one an update s.(b0 := s.b0[src := Some(dst)]) of the one before.
  3. IsTrace hides an `exists st` inside Next for every step: one assert of NextStep per step,
     at its two states, its Inject label and false.                                           R7
  4. Stuck at the end, in two halves. "No CanMove" needs no step: the slots are concrete, and
     Dafny checks every (l, v) by itself. "Not Empty" is an exists in disguise (some slot is
     full): assert one full slot of s4, by its index.                                         R3
  5. Return the five states as a sequence literal.
  Checkpoints. Try them on a copy with `tools/check-file <copy>`.
  - The stub as given: five errors (Dafny shows at most five per lemma), all "a postcondition
    could not be proved on this return path" at its `{`, related locations inside IsTrace
    (`|t| >= 1`), inside Init (both halves of WF, and its forall) and the Stuck part of the
    ensures.
  - Without one of the step-3 asserts: 1 error, the same message, related location the forall
    line of IsTrace.
  - Without the full-slot assert of step 4: 1 error, the same message, related location the
    Stuck part of the ensures.
  - The last packet one hop from its source (Inject(3, 0) and Some(0)): the same one error at
    the Stuck part: that packet is ejected at switch 0, so a Move is enabled.
*/

// BEGIN SPEC
lemma OneVLDeadlock() returns (t: seq<State>)
  ensures IsTrace(4, t, false) && Stuck(4, t[|t| - 1], false)
// END SPEC
{
  var e: seq<Option<nat>> := [None, None, None, None];
  var s0 := State(e, e);
  var s1 := s0.(b0 := s0.b0[0 := Some(2)]);
  var s2 := s1.(b0 := s1.b0[1 := Some(3)]);
  var s3 := s2.(b0 := s2.b0[2 := Some(0)]);
  var s4 := s3.(b0 := s3.b0[3 := Some(1)]);
  assert NextStep(4, s0, s1, Inject(0, 2), false);
  assert NextStep(4, s1, s2, Inject(1, 3), false);
  assert NextStep(4, s2, s3, Inject(2, 0), false);
  assert NextStep(4, s3, s4, Inject(3, 1), false);
  // WHY: !Empty(s4) needs a full slot by name; the verifier never invents the index.
  assert s4.b0[0] == Some(2);
  t := [s0, s1, s2, s3, s4];
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Run InvNotStuck with Inv := WF alone and ask which state breaks the max-rank argument: a VL1
    packet on link N - 1 would move to link 0 on VL1, a LOWER rank. Rule it out in Inv (R1). The
    argument itself: the highest full slot (R2), its next slot named so Highest's forall fires
    (R4), and CanMove asserted as the witness (R3, W1). OneVLDeadlock: four injections (R7).
H2. Inv in words: WF; every VL0 packet's destination is a switch; every VL1 packet on link l is
    headed for a switch after l (it is ejected before link N - 1). Highest: start from
    i := r - 1, and when r > 0 and Buf(N, s, r - 1) is free, recurse at r - 1 (as R2_last).
    InvNotStuck: the next slot of (l, v) is (Fwd(l, 1, N), NextVL(l, v, N, true)). InvAt: the
    call at k - 1. OneVLDeadlock: Inject(0, 2), Inject(1, 3), Inject(2, 0), Inject(3, 1).
H3. Inv:  WF(N, s)
          && (forall l :: 0 <= l < N && s.b0[l].Some? ==> s.b0[l].value < N)
          && (forall l :: 0 <= l < N && s.b1[l].Some? ==> l < s.b1[l].value < N)
    InvNotStuck, i >= 0:
          var l, v := if i < N then i else i - N, if i < N then 0 else 1;
          var n, w := Fwd(l, 1, N), NextVL(l, v, N, true);
          if n != Get(N, s, l, v).value { assert Get(N, s, n, w) == Buf(N, s, Rank(N, n, w)); }
          assert CanMove(N, s, l, v, true);
    NeverStuck: InvAt(N, t, |t| - 1); InvNotStuck(N, t[|t| - 1]);
*/
