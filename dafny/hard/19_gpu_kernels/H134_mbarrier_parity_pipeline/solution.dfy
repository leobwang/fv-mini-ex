// H134 | mbarrier parity waits in a 4-stage async-copy pipeline | 45-90 min | state machine, inductive invariant design, mbarrier parity wait, phase counters, counting per residue class, seq update, existential split, induction along a trace, milestones, GPU pipeline
// GOAL
//   A 4-stage asynchronous-copy pipeline (CUTLASS PipelineTmaAsync) between one producer and one
//   consumer, synchronized only by mbarrier parity waits. An mbarrier is a barrier object in GPU
//   shared memory that counts its completed phases. Tiles 0, 1, 2, ... pass through STAGES = 4
//   shared-memory buffers (stages): tile k uses stage Stage(k) = k % 4 in round Round(k) = k / 4.
//   Each stage b has two mbarriers, full[b] and empty[b], and the state counts the phases each
//   has completed: fullPhase[b] (one per copy that landed in b) and emptyPhase[b] (one per tile
//   of b the consumer released). Simplified from CUTLASS: one arrival completes a phase, and a
//   landing copy is that one arrival (the real full barrier completes when the copy's bytes have
//   arrived). The wait mbarrier.try_wait.parity(P) of PTX (NVIDIA's GPU assembly language) never
//   sees the count, only its parity: TryWaitParity(n, P) holds when Parity(n) = n % 2 differs
//   from P (the phase with parity P has completed). State Pipe: kp, the next tile the producer
//   issues; kc, the next tile the consumer reads; reading, the consumer is reading tile kc; and
//   per stage b: inFlight[b] (a copy into b has started and not landed), src[b] (the tile that
//   copy carries) and content[b] (the tile b holds). Init: kp = kc = 0, not reading, every phase
//   count 0, nothing in flight; src and content any values. Next is one of four actions. Issue:
//   the producer's wait on empty[Stage(kp)] with parity Parity(Round(kp) + 1) succeeds
//   (ProducerMayIssue); a copy of tile kp into its stage starts; kp + 1. Land(b): a copy in
//   flight into stage b lands, in any order across stages: content[b] := src[b], fullPhase[b] + 1.
//   Consume: the consumer's wait on full[Stage(kc)] with parity Parity(Round(kc)) succeeds
//   (ConsumerMayRead); it starts reading. Release: it stops reading and arrives on
//   empty[Stage(kc)] (emptyPhase + 1); kc + 1. As everywhere in this topic a step is atomic: the
//   consumer's reads of one tile are the span from its Consume to its Release. Safe: while the
//   consumer reads, and whenever its wait would succeed, stage Stage(kc) holds tile kc and no
//   copy into it is in flight; and while it reads, the producer's wait never lets it issue into
//   that stage. Safety only: a wait that fails is a step not taken. IsTrace(t): t starts at Init
//   and takes one Next step at a time. Prove TraceSafe: every state of every trace is Safe.
//   TraceSafe carries {:induction false}, which turns off Dafny's automatic induction, so the
//   induction along the trace is a call you write. Safe alone is not inductive, so the proof goes
//   through an invariant Inv that you design: a hole, outside the spec. InvInit and the
//   MILESTONES after it are its obligations.
//
// GUIDE
//   Entries R1–R6, W1–W2 (a river ferry, a calendar, a coat check, an elevator): one per
//   construct, each an experiment (toggle its step or uncomment its probes, see what the verifier
//   reports).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used. Each MILESTONE
//   has its own short plan.

// BEGIN SPEC
// CUTLASS PipelineTmaAsync, one producer thread and one consumer, STAGES = 4
// (PipelineState: index b = k % STAGES, phase flips every round). Below, phase = Round(k) % 2
// on both sides; CUTLASS starts the producer's state at phase 1 and waits on its phase, which
// is the same test as phase ^ 1 here:
//   producer, for each tile k = kp:
//     pipeline.producer_acquire(state);  // empty[b].try_wait.parity(phase ^ 1)  -> ProducerMayIssue
//     tma_load(smem[b], tile k, full[b]); // a copy in flight; full[b] completes  -> Issue, Land
//     ++state;                                                                 -> kp + 1
//   consumer, for each tile k = kc:
//     pipeline.consumer_wait(state);     // full[b].try_wait.parity(phase)       -> ConsumerMayRead
//     mma(smem[b]);                      // reads stage b                        -> Consume .. Release
//     pipeline.consumer_release(state);  // empty[b].arrive                      -> Release
//     ++state;                                                                 -> kc + 1
const STAGES: int := 4

function Stage(k: int): int { k % STAGES }
function Round(k: int): int { k / STAGES }
function Parity(n: int): int { n % 2 }

// mbarrier.try_wait.parity(P) on a barrier that has completed n phases
ghost predicate TryWaitParity(n: int, P: int) { Parity(n) != P }

datatype Pipe = Pipe(
  kp: int,
  kc: int,
  reading: bool,
  fullPhase: seq<int>,
  emptyPhase: seq<int>,
  inFlight: seq<bool>,
  src: seq<int>,
  content: seq<int>)

ghost predicate WF(s: Pipe)
{
  && |s.fullPhase| == STAGES && |s.emptyPhase| == STAGES
  && |s.inFlight| == STAGES && |s.src| == STAGES && |s.content| == STAGES
}

ghost predicate Init(s: Pipe)
{
  && WF(s) && s.kp == 0 && s.kc == 0 && !s.reading
  && (forall b :: 0 <= b < STAGES ==> s.fullPhase[b] == 0 && s.emptyPhase[b] == 0 && !s.inFlight[b])
}

ghost predicate ProducerMayIssue(s: Pipe)
  requires WF(s)
{
  TryWaitParity(s.emptyPhase[Stage(s.kp)], Parity(Round(s.kp) + 1))
}

ghost predicate ConsumerMayRead(s: Pipe)
  requires WF(s)
{
  TryWaitParity(s.fullPhase[Stage(s.kc)], Parity(Round(s.kc)))
}

ghost predicate Issue(s: Pipe, s': Pipe)
{
  && WF(s) && ProducerMayIssue(s)
  && s' == s.(kp := s.kp + 1,
              inFlight := s.inFlight[Stage(s.kp) := true],
              src := s.src[Stage(s.kp) := s.kp])
}

ghost predicate Land(s: Pipe, s': Pipe, b: int)
{
  && WF(s) && 0 <= b < STAGES && s.inFlight[b]
  && s' == s.(inFlight := s.inFlight[b := false],
              content := s.content[b := s.src[b]],
              fullPhase := s.fullPhase[b := s.fullPhase[b] + 1])
}

ghost predicate Consume(s: Pipe, s': Pipe)
{
  WF(s) && !s.reading && ConsumerMayRead(s) && s' == s.(reading := true)
}

ghost predicate Release(s: Pipe, s': Pipe)
{
  && WF(s) && s.reading
  && s' == s.(reading := false, kc := s.kc + 1,
              emptyPhase := s.emptyPhase[Stage(s.kc) := s.emptyPhase[Stage(s.kc)] + 1])
}

ghost predicate Next(s: Pipe, s': Pipe)
{
  || Issue(s, s')
  || (exists b :: Land(s, s', b))
  || Consume(s, s')
  || Release(s, s')
}

ghost predicate Safe(s: Pipe)
{
  && WF(s)
  && ((s.reading || ConsumerMayRead(s)) ==>
        s.content[Stage(s.kc)] == s.kc && !s.inFlight[Stage(s.kc)])
  && (s.reading && ProducerMayIssue(s) ==> Stage(s.kp) != Stage(s.kc))
}

ghost predicate IsTrace(t: seq<Pipe>)
{
  |t| >= 1 && Init(t[0]) && forall k :: 0 <= k < |t| - 1 ==> Next(t[k], t[k + 1])
}
// END SPEC

// MILESTONE (optional: change or delete)
// Count(n, b): how many tiles k in 0 .. n - 1 use stage b (Stage(k) == b), for n >= 0 and
// 0 <= b < STAGES. Write it as one expression with the constant divisor STAGES (R2), not as a
// recursion: then the verifier relates Count(n + 1, b) to Count(n, b) by itself.
function Count(n: int, b: int): int
{
  (n + STAGES - 1 - b) / STAGES
}

// THE INVARIANT: a hole. Write its body; any Inv that makes the milestones and TraceSafe go
// through is fine. Its roles, one or more conjuncts each:
//   - the five sequences have STAGES entries;
//   - the order of the two counters, and how far the producer may run ahead;
//   - while reading: the tile being read;
//   - every empty barrier's phase count, from the tiles released so far;
//   - every full barrier's phase count, from the tiles issued so far and the copy in flight;
//   - every copy in flight: the tile it carries;
//   - every issued, unreleased tile whose copy has landed: where it sits.
// Which facts each role needs, and which formula states each one, is the problem.
// Checkpoints: see the SKELETON below.
ghost predicate Inv(s: Pipe)
{
  && WF(s)
  // WHY: a parity wait tells two counts apart only when they differ by at most one. This bound
  // keeps emptyPhase[Stage(kp)] within one of Round(kp); without it ParityExact fails.
  && 0 <= s.kc <= s.kp <= s.kc + STAGES
  && (s.reading ==> s.kc < s.kp && !s.inFlight[Stage(s.kc)])
  && (forall b :: 0 <= b < STAGES ==> s.emptyPhase[b] == Count(s.kc, b))
  && (forall b :: 0 <= b < STAGES ==>
        s.fullPhase[b] == Count(s.kp, b) - (if s.inFlight[b] then 1 else 0))
  && (forall b :: 0 <= b < STAGES && s.inFlight[b] ==> s.kc <= s.src[b] < s.kp && Stage(s.src[b]) == b)
  && (forall k :: s.kc <= k < s.kp && !s.inFlight[Stage(k)] ==> s.content[Stage(k)] == k)
}

// The start state satisfies Inv. Not a hole: with Inv still `true` it verifies already, and once
// your Inv is right its body stays empty. It checks that Inv holds at Init.
lemma InvInit(s: Pipe)
  requires Init(s)
  ensures Inv(s)
{
}

// MILESTONE (optional: change or delete)
// Parity soundness, the point of the exercise: under Inv each parity wait is the exact test.
// The producer may issue exactly when it is fewer than STAGES tiles ahead; the consumer may read
// exactly when tile kc has been issued and its copy has landed. Once Inv pins every phase count
// to within one of the count the wait compares it with (R1), the body is empty.
lemma ParityExact(s: Pipe)
  requires Inv(s)
  ensures ProducerMayIssue(s) <==> s.kp < s.kc + STAGES
  ensures ConsumerMayRead(s) <==> s.kc < s.kp && !s.inFlight[Stage(s.kc)]
{
  // WHY: only for speed, here and in the lemmas below. The verifier can do this arithmetic by itself,
  // but beside the sequences and quantifiers of Inv it can run out of resource. Each fact is a
  // small lemma about the two counters, and here `hide` keeps the divisions out of the proof.
  hide Stage, Round, Count;
  EmptyCount(s.kc, s.kp);
  FullCount(s.kc, s.kp);
}

// Four facts about stages and counts, as arithmetic on the counters alone.
// Two tiles less than STAGES apart use different stages.
lemma OtherStage(j: int, k: int)
  requires j < k < j + STAGES
  ensures Stage(j) != Stage(k)
{
}

// The empty barrier the producer waits on: its phase count against the producer's round.
lemma EmptyCount(kc: int, kp: int)
  requires kc <= kp <= kc + STAGES
  ensures 0 <= Stage(kp) < STAGES
  ensures Count(kc, Stage(kp)) == Round(kp) - (if kp == kc + STAGES then 1 else 0)
{
}

// The tiles issued for the stage the consumer waits on, against the consumer's round.
lemma FullCount(kc: int, kp: int)
  requires kc <= kp <= kc + STAGES
  ensures 0 <= Stage(kc) < STAGES
  ensures Count(kp, Stage(kc)) == Round(kc) + (if kc < kp then 1 else 0)
{
}

// One more tile adds one to the count of its own stage only.
lemma CountStep(n: int, b: int)
  requires 0 <= b < STAGES
  ensures Count(n + 1, b) == Count(n, b) + (if b == Stage(n) then 1 else 0)
{
}

// One lemma per action, called from InvNext.
lemma IssueStep(s: Pipe, s': Pipe)
  requires Inv(s) && Issue(s, s')
  ensures Inv(s')
{
  ParityExact(s);
  EmptyCount(s.kc, s.kp);
  forall b | 0 <= b < STAGES
    ensures Count(s.kp + 1, b) == Count(s.kp, b) + (if b == Stage(s.kp) then 1 else 0)
  {
    CountStep(s.kp, b);
  }
  forall k | s.kc <= k < s.kp
    ensures Stage(k) != Stage(s.kp)
  {
    OtherStage(k, s.kp);
  }
  assert !s.inFlight[Stage(s.kp)];
}

lemma LandStep(s: Pipe, s': Pipe, b: int)
  requires Inv(s) && Land(s, s', b)
  ensures Inv(s')
{
  // WHY: only src[b] can be the tile of kc .. kp - 1 with stage b. The `hide` and the two calls are
  // only for speed.
  hide Count, Round;
  forall k | s.kc <= k < s.kp && Stage(k) == b
    ensures k == s.src[b]
  {
    var j := s.src[b];
    if k < j { OtherStage(k, j); }
    if j < k { OtherStage(j, k); }
  }
}

lemma ConsumeStep(s: Pipe, s': Pipe)
  requires Inv(s) && Consume(s, s')
  ensures Inv(s')
{
  ParityExact(s);
}

lemma ReleaseStep(s: Pipe, s': Pipe)
  requires Inv(s) && Release(s, s')
  ensures Inv(s')
{
  forall b | 0 <= b < STAGES
    ensures Count(s.kc + 1, b) == Count(s.kc, b) + (if b == Stage(s.kc) then 1 else 0)
  {
    CountStep(s.kc, b);
  }
}

// MILESTONE (optional: change or delete)
// One step keeps Inv. Split Next into its four actions, with one lemma per action (SKELETON
// step 5).
lemma InvNext(s: Pipe, s': Pipe)
  requires Inv(s) && Next(s, s')
  ensures Inv(s')
{
  if Issue(s, s') {
    IssueStep(s, s');
  } else if exists b :: Land(s, s', b) {
    var b :| Land(s, s', b);
    LandStep(s, s', b);
  } else if Consume(s, s') {
    ConsumeStep(s, s');
  } else {
    ReleaseStep(s, s');
  }
}

// MILESTONE (optional: change or delete)
// Inv gives Safe.
lemma InvSafe(s: Pipe)
  requires Inv(s)
  ensures Safe(s)
{
  ParityExact(s);
  FullCount(s.kc, s.kp);
  if s.kc < s.kp < s.kc + STAGES {
    OtherStage(s.kc, s.kp);
  }
}

// Inv at every index of a trace, by induction on k (R6).
lemma {:induction false} InvAt(t: seq<Pipe>, k: int)
  requires IsTrace(t) && 0 <= k < |t|
  ensures Inv(t[k])
{
  if k == 0 {
    InvInit(t[0]);
  } else {
    InvAt(t, k - 1);
    InvNext(t[k - 1], t[k]);
  }
}

/* SKELETON · TraceSafe
  Safe talks about the stage of tile kc only, and one Land step can break it from a safe state:
  while the consumer's wait fails, Safe says nothing about src or a copy in flight into
  Stage(kc), so a Land there may make the wait succeed with any tile. So prove an invariant of
  every reachable state, its obligations, and carry it along the trace. InvInit and the
  milestones above are that plan: prove them first, or your own versions of them.
  1. Count, as one expression with the constant divisor STAGES, the way R2's Tally is written.
     A recursive count unfolds one step but never gives the value at a symbolic n.         R2
  2. Inv, with the roles in its comment, one conjunct per line with a leading &&, so a line can
     be commented out. The sequences come first: the other conjuncts index them. The per-stage
     roles are a forall over 0 <= b < STAGES, the landed tiles a forall over kc <= k < kp.
     A parity wait compares a phase count with a round. It is the exact test only if Inv keeps
     that count within one of the round (R1's window), and so the count must be a closed form
     in kc or kp (R2) and the producer may run at most STAGES tiles ahead. W1 is the producer
     half of this on a coat check. A full barrier completes a phase when a copy lands, not when
     it is issued: its count is the issued tiles of its stage minus the copy still in flight.
     A copy in flight and a landed tile are told apart by stage: kc .. kp - 1 is at most
     STAGES consecutive tiles, so each stage holds at most one of them (R4).        R1, R2, R4, W1
  3. InvInit: once Inv is right there is nothing to write.
  4. ParityExact: nothing to write once Inv is right. Prove it before the step lemmas: when it
     fails, Inv lacks a count or the bound, and it says so more directly than a step lemma.  R1
  5. InvNext. An empty body runs out of resource. Split Next into its four actions: an `if` per
     action, `if exists b :: Land(s, s', b) { var b :| Land(s, s', b); … }` for Land (R5), and
     one lemma per action (requires Inv(s) and that action, ensures Inv(s')), called in its
     branch.                                                                                  R5
       Issue: call ParityExact(s) (the guard becomes "fewer than STAGES ahead"), then two
       asserts: the count step for every stage at once, Count(kp + 1, b) against Count(kp, b),
       under one forall (R3's last probe); and that the stage Issue writes has no copy in
       flight (R4).                                                                       R3, R4
       Land: assert that src[b] is the only tile of kc .. kp - 1 with stage b.                R4
       Consume: call ParityExact(s). Release: nothing to write.
  6. InvSafe: call ParityExact(s); Safe mentions both waits.
  7. Your own InvAt(t, k): Inv at index k of a trace, by induction on k, with
     {:induction false} and the recursive call InvAt(t, k - 1) (R6). Then TraceSafe is one
     forall statement with an ensures, calling InvAt and InvSafe.                         R6, W2
  Checkpoints (try each on a copy of this file with `tools/check-file <copy>`; each is one
  change to a working proof). Every error below is "a postcondition could not be proved on this
  return path" unless it says otherwise; "the Issue step" means your lemma for that action, and
  the related location named is the part of Inv, Safe or ParityExact it reports. They are for
  bodies with the steps above only. The solution also proves its arithmetic on Stage, Round and
  Count in four small lemmas about the counters, only for speed.
  - The stub as given (Inv still `true`, Count 0, empty bodies): 13 errors. ParityExact: five
    "function precondition could not be proved" at its first ensures (related location: WF, in
    the requires of ProducerMayIssue) and both ensures; InvSafe five times (three at WF, two at
    the first implication of Safe); TraceSafe once. InvInit and InvNext already verify, because any lemma about `true`
    does: they are not done until Inv is.
  - One role missing from a working Inv (named as in Inv's comment):
      the sequences: "index out of range" in Inv wherever it indexes one, plus the stub's
      ParityExact and InvSafe errors about WF;
      the counters, keeping only "at most STAGES ahead": ParityExact at both ensures, and the
      Issue step at the copy-in-flight conjunct;
      "at most STAGES ahead" (keeping 0 <= kc <= kp): ParityExact at both ensures, and "assertion
      might not hold" at the Land step's assert;
      while reading: the Release step twice (the counters; the copy-in-flight conjunct), and
      InvSafe three times (twice at the first implication of Safe, once at the second);
      the empty barriers: one error, ParityExact at its first ensures;
      the full barriers: one error, ParityExact at its second ensures;
      the copy in flight: ParityExact at its second ensures, and "assertion might not hold" at
      the Issue step's no-copy-in-flight assert and at the Land step's assert;
      the landed tiles: one error, InvSafe at the first implication of Safe.
  - The full barriers counted as all issued tiles (no "minus the copy in flight"): ParityExact
    at its second ensures, and the Issue and Land steps at the full-barrier conjunct.
  - The landed tiles stated for every tile of kc .. kp - 1, in flight or not: one error, the
    Issue step at that conjunct (the new tile is issued but has not landed).
  - Count written as a recursion (Count(n - 1, b) + …): ParityExact at both ensures.
  - InvNext with an empty body, split with no lemma calls in its branches, or without the `var
    b :|` line: "Verification out of resource (InvNext)". (Leaving out only the Land call still
    verifies.)
  - The Issue step with only the ParityExact call: "Verification out of resource" on it. Either
    assert alone is enough at the checker's limit. The Land step's assert is not needed at the
    checker's limit, but without it that lemma needs more than half of the limit; keep it.
  - ParityExact calls left out of the Issue step, the Consume step or InvSafe: still verifies
    (the verifier redoes the arithmetic, at a higher cost).
  - Your InvAt without its recursive call: "a precondition for this call could not be proved"
    at the InvNext call, five times, each with a related location in Inv.
  - TraceSafe empty: one error. Its forall statement with an empty body: five errors "possible
    violation of postcondition of forall statement", at WF and at the parts of Safe.
*/

// BEGIN SPEC
lemma {:induction false} TraceSafe(t: seq<Pipe>)
  requires IsTrace(t)
  ensures forall k :: 0 <= k < |t| ==> Safe(t[k])
// END SPEC
{
  forall k | 0 <= k < |t| ensures Safe(t[k]) {
    InvAt(t, k);
    InvSafe(t[k]);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Run the stub and read which milestone fails. Start with ParityExact: what must Inv say about
    emptyPhase[Stage(kp)] and fullPhase[Stage(kc)] for each parity test to be the exact test
    (R1)? W1 does the producer half on a coat check: a closed-form count and a bound. The
    consumer half needs the same for the full barriers, plus where each tile is.
H2. Count(n, b) is R2's Tally with STAGES for WEEK. Inv: WF; 0 <= kc <= kp <= kc + STAGES; while
    reading, tile kc is issued and no copy is in flight into its stage; emptyPhase[b] counts the
    released tiles of stage b; fullPhase[b] counts the issued tiles of stage b, minus one if a
    copy is in flight into b; a copy in flight into b carries a tile of stage b in kc .. kp - 1;
    every tile of kc .. kp - 1 whose stage has no copy in flight sits in content. InvNext: R5's
    split, one lemma per action. TraceSafe: InvAt (R6) and a forall statement (W2).
H3. function Count(n: int, b: int): int { (n + STAGES - 1 - b) / STAGES }
    In Inv:  && (forall b :: 0 <= b < STAGES ==>
                   s.fullPhase[b] == Count(s.kp, b) - (if s.inFlight[b] then 1 else 0))
             && (forall b :: 0 <= b < STAGES && s.inFlight[b] ==>
                   s.kc <= s.src[b] < s.kp && Stage(s.src[b]) == b)
             && (forall k :: s.kc <= k < s.kp && !s.inFlight[Stage(k)] ==> s.content[Stage(k)] == k)
    Issue step: ParityExact(s); assert forall b :: 0 <= b < STAGES ==>
      Count(s.kp + 1, b) == Count(s.kp, b) + (if b == Stage(s.kp) then 1 else 0);
      assert !s.inFlight[Stage(s.kp)];
    Land step: assert forall k :: s.kc <= k < s.kp && Stage(k) == b ==> k == s.src[b];
    TraceSafe: forall k | 0 <= k < |t| ensures Safe(t[k]) { InvAt(t, k); InvSafe(t[k]); }
*/
