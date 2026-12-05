// M233 | Double-buffered cp.async pipeline never reads a buffer being overwritten | 12-18 min | state machine, inductive invariant, ghost predicate, datatype update, existential witness, counterexample trace, cp.async, GPU pipeline
// GOAL
//   A thread block streams tiles 0, 1, 2, ... from global into shared memory with cp.async
//   (CUDA's asynchronous copy: a thread starts it and goes on) and computes on each tile, using
//   STAGES = 2 shared buffers: tile k goes to buffer Buf(k) = k % 2 (double buffering), so the
//   copy of tile k + 1 overlaps the compute on tile k. A state S counts tiles: issued (copies
//   started), landed (copies complete; they complete in issue order, as cp.async.wait_group
//   sees them) and consumed (tiles the block has finished with);
//   content[b] is the tile number buffer b holds. Init: all counters 0, content any 2 values.
//   Next(s, s') is one of three actions: Issue (only if issued < consumed + STAGES), Land (the
//   oldest copy in flight completes and writes its buffer) and Consume (only once tile consumed
//   has landed). As everywhere in this topic a step is atomic: the __syncthreads (CUDA's
//   block-wide barrier: no thread passes it until every thread of the block reaches it) around
//   the compute make the whole block's reads of one tile a single Consume step. Safe(s): while
//   the block may read tile consumed (consumed < landed), its buffer holds that tile, and no
//   copy in flight (a tile k with landed <= k < issued) targets that buffer. Part 1: write the
//   body of the ghost predicate Inv. In words: content has STAGES entries, the producer is at
//   most STAGES tiles ahead of the consumer, and every tile that has landed but is not consumed
//   sits in its buffer. The frozen lemmas InitInv, NextInv and InvSafe test it; their bodies are
//   empty, so each ensures must follow from its requires (Init; Inv and one Next; Inv) alone.
//   Part 2: BuggyIssue lets the producer run 3 tiles ahead with the same 2 buffers. Prove
//   BuggyUnsafe: some 4-step run of BuggyNext from Init reaches a state that is not Safe.
//
// GUIDE
//   Entries R1–R5, W1–W2: one per construct, each an experiment (toggle its step or uncomment
//   its probes, and see what the verifier reports).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The predicate and the lemma below have SKELETONs: the order in which those entries are used.

// BEGIN SPEC
// The double-buffered (2-stage) form of the cp.async main loop of CUTLASS's Sm80 multistage GEMM,
// with CuTe's wrappers (cute/arch/copy_sm80.hpp): commit_group() is cp_async_fence(), PTX
// cp.async.commit_group, which closes the copies started so far into one group (possibly empty);
// wait_group(1) is cp_async_wait<1>(), PTX cp.async.wait_group 1, which waits until at most 1
// group is pending, so every older group has completed.
//   cp_async(smem[0], tile 0); commit_group();                  -> Issue
//   for (k = 0; k < K; ++k) {
//     if (k + 1 < K) cp_async(smem[(k + 1) % 2], tile k + 1);   -> Issue (buffer Buf(k + 1))
//     commit_group();                       // empty on the last iteration, so wait_group(1) waits
//     wait_group(1); __syncthreads();       -> Land (copies complete in order); Consume's guard
//     compute(smem[k % 2]);                 -> the block reads buffer Buf(consumed)
//     __syncthreads();                      -> Consume: buffer k % 2 may be refilled now
//   }
const STAGES: int := 2   // shared-memory buffers

function Buf(k: int): int { k % STAGES }   // the buffer tile k is copied into

datatype S = S(issued: int, landed: int, consumed: int, content: seq<int>)

ghost predicate Init(s: S) {
  s.issued == 0 && s.landed == 0 && s.consumed == 0 && |s.content| == STAGES
}

ghost predicate Issue(s: S, s': S) {
  s.issued < s.consumed + STAGES && s' == s.(issued := s.issued + 1)
}

ghost predicate Land(s: S, s': S) {
  |s.content| == STAGES && s.landed < s.issued
  && s' == s.(landed := s.landed + 1, content := s.content[Buf(s.landed) := s.landed])
}

ghost predicate Consume(s: S, s': S) {
  s.consumed < s.landed && s' == s.(consumed := s.consumed + 1)
}

ghost predicate Next(s: S, s': S) { Issue(s, s') || Land(s, s') || Consume(s, s') }

ghost predicate Safe(s: S) {
  |s.content| == STAGES
  && (s.consumed < s.landed ==>
        s.content[Buf(s.consumed)] == s.consumed
        && forall k :: s.landed <= k < s.issued ==> Buf(k) != Buf(s.consumed))
}
// END SPEC

/* SKELETON · Inv
  Inv is a conjunction, one conjunct per line with a leading &&, so a line can be commented out.
  There is no proof code to write: the three lemmas after Inv have frozen empty bodies (R1), and
  each one that fails names, in its error, the conjunct it could not prove.
  1. Two buffers: |s.content| == STAGES. It comes first, because the next conjunct indexes
     content and needs the bound while it is checked.                                           W1
  2. The buffers hold the right tiles: every tile k that has landed and is not consumed yet is
     in its buffer. Shape: forall k :: <window of k> ==> s.content[Buf(k)] == k. The window is
     the tiles a Land has written and no Consume has released; work out which two counters
     bound it.                                                                              R2, W1
  3. The producer is at most STAGES tiles ahead of the consumer: a bound on issued. With it,
     tiles consumed .. issued - 1 are at most STAGES consecutive tiles, so they all have
     different buffers: a Land never overwrites a tile of the window, and no copy in flight
     targets the buffer of tile consumed.                                                   R1, W1
  4. No step for the rest: the other counter facts (0 <= consumed <= landed <= issued) are true,
     but no lemma needs them. Inv := true or false is the stub's kind of wrong answer (below).
  Checkpoints (try each on a copy of this file with `tools/check-file <copy>`, counting only the
  errors in InitInv, NextInv, InvSafe and Inv: while BuggyUnsafe is still empty it adds one error
  of its own at its exists; an error is "a postcondition could not be proved on this return path"
  unless quoted otherwise). Inv := false (the stub): one error, in InitInv, related location "this
  proposition could not be proved" at false. Steps 2 and 3 without step 1: "index out of range" at
  s.content[Buf(k)] in your Inv, and an error in InvSafe at |s.content| == STAGES in Safe. Steps 1
  and 3 without step 2: one error, in InvSafe, at s.content[Buf(s.consumed)] == s.consumed in
  Safe. Steps 1 and 2 without step 3: two errors, in NextInv at your window conjunct, and in
  InvSafe at the forall in Safe. A window up to issued instead of landed: two errors, in NextInv
  at the window conjunct (an Issue adds a tile to the window that is not in its buffer yet), and
  in InvSafe at s.content[Buf(s.consumed)] == s.consumed in Safe.
*/

// BEGIN SPEC
ghost predicate Inv(s: S)
// END SPEC
{
  && |s.content| == STAGES
  // WHY: Safe alone is not inductive. Without this bound a Land may overwrite a tile that is
  // waiting to be consumed, and a copy in flight may target the buffer being read.
  && s.issued <= s.consumed + STAGES
  && (forall k :: s.consumed <= k < s.landed ==> s.content[Buf(k)] == k)
}

// BEGIN SPEC
lemma InitInv(s: S)
  requires Init(s)
  ensures Inv(s)
{}

lemma NextInv(s: S, s': S)
  requires Inv(s) && Next(s, s')
  ensures Inv(s')
{}

lemma InvSafe(s: S)
  requires Inv(s)
  ensures Safe(s)
{}
// END SPEC

/* SKELETON · BuggyUnsafe
  The bug lets Issue start a copy into the buffer the block is still reading. Find a run that
  shows it: the block must be allowed to read (some tile has landed and is not consumed) while
  a copy into that tile's buffer is in flight. Four steps are enough; work it out on paper first.
  1. Name the five states with `var`, each built from the one before by a datatype update
     s.(f := v) (R3). Start from S(0, 0, 0, [0, 0]), which is an Init state.                R3, R4
  2. Not Safe means the forall in Safe fails for some tile k: the verifier never invents that
     k. Name it in Buf form: assert Buf(k) == Buf(c); for the in-flight tile k and the tile c
     being read. A number such as 2 % 2 == 0 % 2 does not mention Buf and does not help.        R5
  3. Assert the whole body of the exists at your five states (Init(s0) && BuggyNext(s0, s1) &&
     ... && !Safe(s4)). That puts the terms in, and the exists follows.                     R4, W2
  Checkpoints (on a copy, with `tools/check-file <copy>`). The empty body (the stub), or steps
  1-2 without step 3: "a postcondition could not be proved on this return path" at the exists.
  Steps 1 and 3 without step 2, or step 2 written as assert 2 % 2 == 0 % 2;: "assertion might
  not hold" at the step-3 assert.
*/

// BEGIN SPEC
// The same loop with a prefetch distance of 2 and still 2 buffers: at iteration k it issues
//   cp_async(smem[(k + 2) % 2], tile k + 2)  -> BuggyIssue: up to 3 tiles ahead of the consumer
ghost predicate BuggyIssue(s: S, s': S) {
  s.issued < s.consumed + STAGES + 1 && s' == s.(issued := s.issued + 1)
}

ghost predicate BuggyNext(s: S, s': S) { BuggyIssue(s, s') || Land(s, s') || Consume(s, s') }

lemma BuggyUnsafe()
  ensures exists s0: S, s1: S, s2: S, s3: S, s4: S ::
    Init(s0) && BuggyNext(s0, s1) && BuggyNext(s1, s2) && BuggyNext(s2, s3) && BuggyNext(s3, s4)
    && !Safe(s4)
// END SPEC
{
  var s0 := S(0, 0, 0, [0, 0]);
  var s1 := s0.(issued := 1);
  var s2 := s1.(issued := 2);
  var s3 := s2.(landed := 1, content := s2.content[Buf(0) := 0]);
  var s4 := s3.(issued := 3);
  assert Buf(2) == Buf(0);
  assert Init(s0) && BuggyNext(s0, s1) && BuggyNext(s1, s2) && BuggyNext(s2, s3) && BuggyNext(s3, s4)
    && !Safe(s4);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Run the stub and read which lemma fails, then grow Inv one conjunct at a time. For Part 2,
    simulate by hand: which state lets the block read tile 0 while tile 2 is in flight?
H2. Inv: the length, a forall over the window of landed-but-unconsumed tiles (R2), and the bound
    issued <= consumed + STAGES (W1 has the first two; the bound is the one W1 does not need,
    because there the guarded action is also the writing one). BuggyUnsafe: Issue, Issue, Land,
    Issue reaches it; name the states (R3, R4), then the witness tile (R5).
H3. && |s.content| == STAGES
    && s.issued <= s.consumed + STAGES
    && (forall k :: s.consumed <= k < s.landed ==> s.content[Buf(k)] == k)
    BuggyUnsafe: s4 is S(3, 1, 0, [0, 0]); the witness line is  assert Buf(2) == Buf(0);
*/
