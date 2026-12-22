// H162 | LRU inclusion: one more frame never misses more | 45-75 min | simulation relation between two runs, induction over a trace, generalized start states, slices, snoc lemma, counterexample by a run, milestones, memory hierarchy [R39]
// GOAL
//   Paging with k frames: memory has room for k pages, and a trace t is the sequence of pages
//   requested, first request first. Pages are ints. A request for a resident page (one that is in
//   memory) is a hit; any other request is a miss, and the page is then loaded. The LRU (least
//   recently used) state s lists the resident pages, most recently used first. Step(s, x, k) is
//   one request for x: a hit moves x to the front; a miss with a free frame puts x in front; a
//   miss with all k frames taken first drops the last page of s, the least recently used. k may be
//   0: then there is no frame to load into, so from [] every request misses and the state stays [].
//   Run(t, k, s) is the state after the trace t from the state s, and Misses(t, k, s) the number
//   of misses on the way. Without(s, x) is s with every x removed; Top(s, n) is the first n
//   entries of s (all of s if it is shorter); [] is the empty memory.
//   Prove, for every trace t and every k, starting from []:
//   - Inclusion: the pages held with k frames are the first k of the pages held with k + 1
//     frames, in the same order (Mattson's inclusion property: LRU is a "stack algorithm");
//   - MoreFramesNeverMissMore: k + 1 frames never miss more often than k frames;
//   - FifoIsNotAStack: FIFO (FifoStep, FifoRun) drops the page LOADED longest ago, and a hit
//     changes nothing. It has no inclusion: give a trace t, a k and a page x such that x is
//     resident with k frames and not resident with k + 1.
//   (Under FIFO the miss count can go up as well, which is Belady's anomaly: on the trace
//   1 2 3 4 1 2 5 1 2 3 4 5, 3 frames miss 9 times and 4 frames 10 times. The second result says
//   LRU never does this.) There is no timing here, only the order of the requests.
//   The inductive MILESTONEs carry {:induction false}, which turns off Dafny's automatic
//   induction, so every induction hypothesis is a recursive call you write.
//
// GUIDE
//   Entries R1–R7, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The three lemmas below each have a SKELETON: the order in which those entries are used.

// BEGIN SPEC
// no page occurs twice in s
ghost predicate NoDup(s: seq<int>)
{
  forall i, j :: 0 <= i < j < |s| ==> s[i] != s[j]
}

// s with every x removed, the rest in their old order
function Without(s: seq<int>, x: int): seq<int>
{
  if |s| == 0 then []
  else if s[0] == x then Without(s[1..], x)
  else [s[0]] + Without(s[1..], x)
}

// the first n entries of s (all of s if it is shorter)
function Top(s: seq<int>, n: nat): seq<int>
{
  if n < |s| then s[..n] else s
}

// one LRU request for x with k frames: hit / miss with a free frame / miss with none
function Step(s: seq<int>, x: int, k: nat): seq<int>
{
  if x in s then [x] + Without(s, x)
  else if |s| < k then [x] + s
  else if k == 0 then []
  else [x] + Top(s, k - 1)
}

// the LRU state after the trace t, from the state s
function Run(t: seq<int>, k: nat, s: seq<int>): seq<int>
{
  if |t| == 0 then s else Run(t[1..], k, Step(s, t[0], k))
}

// how many requests of t are misses, from the state s
function Misses(t: seq<int>, k: nat, s: seq<int>): nat
{
  if |t| == 0 then 0
  else (if t[0] in s then 0 else 1) + Misses(t[1..], k, Step(s, t[0], k))
}
// END SPEC

/* SKELETON · Inclusion
  Run both machines side by side on the same trace: small with k frames, big with k + 1. Both
  start at [], but after one request neither is [], so an induction on t that is stated at []
  has no usable hypothesis. State it for every pair of states that the two runs can be in: that
  is Rel(small, big, k), yours to write, and the MILESTONEs below MoreFramesNeverMissMore are
  stated over it.
  1. Rel. One line ties small to big: Inclusion's own equation, about the states. It is not kept
     by a request on its own, for it also holds of pairs that no run reaches. Two more lines, both
     about big alone, rule those out: one about repeated pages, one about how many pages there
     are at most.                                                                            R5
  2. Milestone 1, WithoutFacts. If |s| > 0: the recursive call at the tail s[1..], then the step
     "the head is not in the tail", which the NoDup line needs when s[0] is kept.       R1, R2
  3. Milestone 2, WithoutSnoc: removing x from s with one page y added at the END. Without peels
     the FRONT, so the recursive call is at s[1..], followed by the step that says what the tail
     of s + [y] is.                                                                          R3
  4. Milestone 3, StepRel: one request keeps Rel. Call WithoutFacts at big and at small. That is
     enough unless big holds one page more than small, |big| == k + 1. In that case write big as
     its first k pages plus the last one, and call WithoutSnoc there.                         R4
  5. Milestone 4, RunRel: from ANY related pair, both results. Induction on t: if |t| > 0, StepRel
     at the first request, then the recursive call at t[1..] and the two stepped states.      R6
  6. Inclusion is RunRel at the two start states.                                            W1
  Checkpoints (each on the finished file with one step undone; "postcondition error" stands for
  "a postcondition could not be proved on this return path").
  - Rel = true, as in the stub: four errors. "a precondition for this call could not be proved" at
    both WithoutFacts calls in StepRel (related location: the body of NoDup), and a postcondition
    error at each ensures of RunRel.
  - Rel without the line about repeated pages: two errors in StepRel, that precondition error at
    the WithoutFacts call for big, and a postcondition error (related location: your line that
    ties small to big).
  - Rel without the line about the number of pages: one postcondition error, at StepRel's ensures
    (related location: your line that ties small to big).
  - Rel without the line that ties them: three errors, the precondition error at the WithoutFacts
    call for small and a postcondition error at each ensures of RunRel.
  - WithoutFacts without the recursive call: four postcondition errors, one at each ensures.
    Without the head step: one, at the NoDup line (related location: the body of NoDup).
  - WithoutSnoc without the recursive call, or without the step: one postcondition error.
  - StepRel without either WithoutFacts call, without the split of big, or without the WithoutSnoc
    call: one postcondition error each time. The related location is your line that ties small to
    big, except without WithoutFacts at big: then it is your line about repeated pages.
  - RunRel without the StepRel call: three precondition errors at the recursive call, one for each
    line of Rel. Without the recursive call: two postcondition errors, one at each ensures.
  - Inclusion without the RunRel call, or proved by a recursive call Inclusion(t[1..], k) instead:
    one postcondition error.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
// LRU is a stack algorithm: the k-frame state is the first k entries of the (k + 1)-frame state.
lemma Inclusion(t: seq<int>, k: nat)
  ensures Run(t, k, []) == Top(Run(t, k + 1, []), k)
// END SPEC
{
  RunRel(t, [], [], k);
}

/* SKELETON · MoreFramesNeverMissMore
  1. The count needs the states: a request that hits in small also hits in big, because small is a
     prefix of big. Along a run that is known only while the states stay related, so the count is
     proved in the same induction, as RunRel's second ensures. This lemma is one call to it. R6, W1
  Checkpoints. Without the call: one error, "a postcondition could not be proved on this return
  path". RunRel without its second ensures: the same single error, here.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
// No Belady anomaly under LRU: one more frame never misses more.
lemma MoreFramesNeverMissMore(t: seq<int>, k: nat)
  ensures Misses(t, k + 1, []) <= Misses(t, k, [])
// END SPEC
{
  RunRel(t, [], [], k);
}

// ---- the two runs side by side ---------------------------------------------------------------

// The pairs of states (k frames, k + 1 frames) that the two runs can be in at the same time.
ghost predicate Rel(small: seq<int>, big: seq<int>, k: nat)
{
  // WHY: the first two lines rule out pairs no run reaches, from which a request breaks the third.
  && NoDup(big)
  && |big| <= k + 1
  && small == Top(big, k)
}

// MILESTONE (optional: change or delete)
// What Without does to a list with no repeated page.
lemma {:induction false} WithoutFacts(s: seq<int>, x: int)
  requires NoDup(s)
  ensures NoDup(Without(s, x))
  ensures forall y :: y in Without(s, x) <==> y in s && y != x
  ensures x !in s ==> Without(s, x) == s
  ensures x in s ==> |Without(s, x)| == |s| - 1
{
  if |s| > 0 {
    WithoutFacts(s[1..], x);
    assert s[0] !in s[1..];
  }
}

// MILESTONE (optional: change or delete)
// Without on a list with one page added at the end.
lemma {:induction false} WithoutSnoc(s: seq<int>, y: int, x: int)
  ensures Without(s + [y], x) == Without(s, x) + (if y == x then [] else [y])
{
  if |s| > 0 {
    WithoutSnoc(s[1..], y, x);
    assert (s + [y])[1..] == s[1..] + [y];
  }
}

// MILESTONE (optional: change or delete)
// One request keeps the two states related.
lemma StepRel(small: seq<int>, big: seq<int>, k: nat, x: int)
  requires Rel(small, big, k)
  ensures Rel(Step(small, x, k), Step(big, x, k + 1), k)
{
  WithoutFacts(big, x);
  WithoutFacts(small, x);
  if |big| == k + 1 {
    assert big == big[..k] + [big[k]];
    WithoutSnoc(big[..k], big[k], x);
  }
}

// MILESTONE (optional: change or delete)
// Both results, from ANY related pair of states.
lemma {:induction false} RunRel(t: seq<int>, small: seq<int>, big: seq<int>, k: nat)
  requires Rel(small, big, k)
  ensures Run(t, k, small) == Top(Run(t, k + 1, big), k)
  ensures Misses(t, k + 1, big) <= Misses(t, k, small)
{
  if |t| > 0 {
    StepRel(small, big, k, t[0]);
    RunRel(t[1..], Step(small, t[0], k), Step(big, t[0], k + 1), k);
  }
}

/* SKELETON · FifoIsNotAStack
  1. Find the trace on paper, with k = 2 against 3 frames. Under FIFO a hit does not refresh a
     page. So use a page that hits with 3 frames, and so stays old there, but misses with 2 and is
     loaded again; one more new page then pushes it out of the 3 frames only. Five requests are
     enough.
  2. Assign t, k and x. The assignment alone fails: the verifier does not carry a run of five
     requests through by itself. Write a helper above the lemma that takes ONE request,
       requires |t| > 0 && FifoStep(s, t[0], k) == s'
       ensures  FifoRun(t, k, s) == FifoRun(t[1..], k, s')
     (its body is empty) and call it once per request at t[0..], t[1..], …, with the states of
     your paper run written out; once for 2 frames, once for 3.                               R7
  Checkpoints. The witness without the calls: two errors, "a postcondition could not be proved on
  this return path", at the two halves of the ensures. A wrong next state s' in one call: "a
  precondition for this call could not be proved", at that call; for some wrong states also a
  postcondition error at the ensures. Fix the state at the call first.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
// one FIFO request with k frames: a hit changes nothing, a miss loads x in front and keeps k
function FifoStep(s: seq<int>, x: int, k: nat): seq<int>
{
  if x in s then s else Top([x] + s, k)
}

// the FIFO state after the trace t, from the state s
function FifoRun(t: seq<int>, k: nat, s: seq<int>): seq<int>
{
  if |t| == 0 then s else FifoRun(t[1..], k, FifoStep(s, t[0], k))
}

// FIFO has no inclusion: with one frame more it can lack a page that it holds with k.
lemma FifoIsNotAStack() returns (t: seq<int>, k: nat, x: int)
  ensures x in FifoRun(t, k, []) && x !in FifoRun(t, k + 1, [])
// END SPEC
{
  t, k, x := [1, 2, 3, 1, 4], 2, 1;
  FifoOne(t[0..], 2, [], [1]);
  FifoOne(t[1..], 2, [1], [2, 1]);
  FifoOne(t[2..], 2, [2, 1], [3, 2]);
  FifoOne(t[3..], 2, [3, 2], [1, 3]);   // 1 misses: loaded again
  FifoOne(t[4..], 2, [1, 3], [4, 1]);
  FifoOne(t[0..], 3, [], [1]);
  FifoOne(t[1..], 3, [1], [2, 1]);
  FifoOne(t[2..], 3, [2, 1], [3, 2, 1]);
  FifoOne(t[3..], 3, [3, 2, 1], [3, 2, 1]);   // 1 hits: it stays the oldest
  FifoOne(t[4..], 3, [3, 2, 1], [4, 3, 2]);
}

// one request of a FIFO run
lemma FifoOne(t: seq<int>, k: nat, s: seq<int>, s': seq<int>)
  requires |t| > 0 && FifoStep(s, t[0], k) == s'
  ensures FifoRun(t, k, s) == FifoRun(t[1..], k, s')
{
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Do not start the induction at []. Relate the two states (Rel), show that one request keeps
    them related (StepRel, R5), and run the induction from any related pair (RunRel, R6). Both
    main lemmas are then one call (W1). For FIFO, find the five requests on paper first.
H2. In StepRel the hard case is |big| == k + 1: small is then big without its last page. Split
    that page off (R4) and let WithoutSnoc (R3) say what Without does to it. The other cases
    follow from WithoutFacts (R1, R2) at big and at small. The two lines of Rel about big are "no
    page twice" and "at most k + 1 pages". The FIFO trace: load three pages, request the first one
    again, then load a fourth (R7).
H3. Rel:  && NoDup(big)
          && |big| <= k + 1
          && small == Top(big, k)
    StepRel, after WithoutFacts(big, x); WithoutFacts(small, x);
      if |big| == k + 1 { assert big == big[..k] + [big[k]]; WithoutSnoc(big[..k], big[k], x); }
    RunRel's recursive call:
      RunRel(t[1..], Step(small, t[0], k), Step(big, t[0], k + 1), k);
    FIFO: t, k, x := [1, 2, 3, 1, 4], 2, 1; with 2 frames the states are [1], [2, 1], [3, 2],
      [1, 3], [4, 1]; with 3 frames [1], [2, 1], [3, 2, 1], [3, 2, 1], [4, 3, 2].
*/
