// H132 | atomicAdd histogram equals the sequential histogram in any order | 45-75 min | lemma, induction, {:induction false}, set comprehension, set cardinality, permutation, sequence slices, forall statement, milestones, atomicAdd, CUDA histogram
// GOAL
//   The global-memory CUDA histogram: thread t runs atomicAdd(&hist[x[t]], 1), an indivisible
//   read-modify-write, so no update is lost, but the ORDER in which the atomics land is open.
//   x is pre-binned: Binned(x) says 0 <= x[t] < NBINS = 16 for every t. order[k] is the thread
//   whose atomicAdd ran k-th; IsPerm(order, n) says order lists each of 0 .. n - 1 exactly once,
//   Threads(order, n) only that every entry is in 0 .. n - 1. Apply(h, x, order) runs those
//   atomics, front first, on a histogram h of NBINS counters. Count(x, bin) is the number of
//   positions t with x[t] == bin (peeling the LAST element of x); SeqHist(x), the sequential
//   histogram, holds Count(x, bin) in counter bin. Prove HistogramAnyOrder: for every order with
//   IsPerm(order, |x|), all the atomics run from all-zero counters give exactly SeqHist(x).
//   The milestones carry {:induction false}, so their induction calls are yours to write.
//   Values are int, with no overflow. CUDA subset: atomicAdd only.
//
// GUIDE
//   Entries R1–R5, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used. Each MILESTONE
//   has its own short SKELETON.

// BEGIN SPEC
const NBINS: int := 16   // histogram bins

// order[k] is the thread whose atomicAdd ran k-th: each of 0 .. n - 1 exactly once.
predicate IsPerm(order: seq<int>, n: int) {
  |order| == n
  && (forall k :: 0 <= k < n ==> 0 <= order[k] < n)
  && (forall i, j :: 0 <= i < j < n ==> order[i] != order[j])
  && (forall t :: 0 <= t < n ==> t in order)
}

// Pre-binned input: every element is a bin index.
predicate Binned(x: seq<int>) { forall i :: 0 <= i < |x| ==> 0 <= x[i] < NBINS }

// Every entry of order is a thread id 0 .. n - 1 (repeats and gaps allowed).
predicate Threads(order: seq<int>, n: int) { forall k :: 0 <= k < |order| ==> 0 <= order[k] < n }

// How many positions of x hold bin: one counter of the sequential histogram.
function Count(x: seq<int>, bin: int): int {
  if |x| == 0 then 0 else Count(x[..|x| - 1], bin) + (if x[|x| - 1] == bin then 1 else 0)
}

// The sequential histogram as a whole: counter bin holds Count(x, bin).
function SeqHist(x: seq<int>): seq<int> {
  seq(NBINS, bin => Count(x, bin))
}

// CUDA by Example, ch. 9, histo_kernel (global-memory atomics), with one element per thread,
// NBINS bins instead of 256, and its buffer named x:
//   int i = threadIdx.x + blockIdx.x * blockDim.x;   -> thread t, one per element of x
//   if (i < size) atomicAdd(&histo[x[i]], 1);        -> one step of Apply: h[x[t]] += 1, indivisible
// The atomics land one at a time; Apply runs them in the order given.
function Apply(h: seq<int>, x: seq<int>, order: seq<int>): seq<int>
  requires |h| == NBINS && Binned(x) && Threads(order, |x|)
  ensures |Apply(h, x, order)| == NBINS
  decreases |order|
{
  if |order| == 0 then h
  else Apply(h[x[order[0]] := h[x[order[0]]] + 1], x, order[1..])
}
// END SPEC

// MILESTONE (optional: change or delete; ApplyCount uses Distinct)
// The atomics of any list of distinct threads, from any starting histogram h, add to bin the
// number of listed threads whose element is bin.
/* SKELETON · ApplyCount (milestone)
  The statement is stronger than the theorem in two ways, and the induction needs both: any
  starting h (after the first atomic, the rest run on an updated histogram), and any list of
  distinct thread ids (order[1..] is no longer a permutation of 0 .. n - 1).
  1. Induction on order, peeling its FIRST entry t = order[0], as Apply does: call ApplyCount
     on order[1..], with the histogram after t's atomic in place of h.                        R1
  2. Name the smaller set S exactly as that call's ensures writes it (over order[1..]). The
     set for order is S + {t} when x[t] == bin, and S when not: assert the one that holds, in
     an if on x[t] == bin.                                                                     R2
  3. The size of S + {t} is |S| + 1 only because t is not in S. That follows from Distinct
     with no step (R3), as long as Distinct(order) is in the requires.
  Checkpoints (try each on a copy of this file with `tools/check-file <copy>`). The empty
  body: "a postcondition could not be proved on this return path" at the body's `{` (related
  location: the ensures). Step 1 without its call: the same error, but at the
  `if x[t] == bin {` branch, the same place as a missing step-2 assert, so check the call
  first. Without the assert of either case of step 2: the same error, at that case's branch.
  S written over order with u != t instead of over order[1..]: the same error, at the
  x[t] == bin branch.
*/
predicate Distinct(order: seq<int>) {
  forall i, j :: 0 <= i < j < |order| ==> order[i] != order[j]
}

lemma {:induction false} ApplyCount(h: seq<int>, x: seq<int>, order: seq<int>, bin: int)
  requires |h| == NBINS && Binned(x) && Threads(order, |x|) && Distinct(order)
  requires 0 <= bin < NBINS
  ensures Apply(h, x, order)[bin] == h[bin] + |set t | t in order && x[t] == bin|
  decreases |order|
{
  if |order| > 0 {
    var t := order[0];
    ApplyCount(h[x[t] := h[x[t]] + 1], x, order[1..], bin);
    var S := set u | u in order[1..] && x[u] == bin;
    if x[t] == bin {
      assert (set u | u in order && x[u] == bin) == S + {t};
    } else {
      assert (set u | u in order && x[u] == bin) == S;
    }
  }
}

// MILESTONE (optional: change or delete)
// The sequential histogram counts a set: the positions of x that hold bin.
/* SKELETON · CountIsCard (milestone)
  1. Induction on x, peeling its LAST element, as Count does: with n = |x| - 1, call
     CountIsCard on x[..n].                                                                    R1
  2. That call's set is written with x[..n][t], not x[t]. Name S with exactly that term; the
     set for x is then S + {n} or S, as in ApplyCount's step 2.                            R2, R4
  Checkpoints. The empty body: "a postcondition could not be proved on this return path" at
  the body's `{` (related location: the ensures). Step 1 without its call: the same error, at
  the `if x[n] == bin {` branch, like a missing step-2 assert. S written with x[t] in place of
  x[..n][t]: the same error, at the x[n] == bin branch (to keep x[t], also assert that the two
  ways of writing S are equal, R4).
*/
lemma {:induction false} CountIsCard(x: seq<int>, bin: int)
  ensures Count(x, bin) == |set t | 0 <= t < |x| && x[t] == bin|
{
  if |x| > 0 {
    var n := |x| - 1;
    CountIsCard(x[..n], bin);
    // WHY: the call's set is written with x[..n][t]; with x[t] it is a different set to the verifier.
    var S := set t | 0 <= t < n && x[..n][t] == bin;
    if x[n] == bin {
      assert (set t | 0 <= t < |x| && x[t] == bin) == S + {n};
    } else {
      assert (set t | 0 <= t < |x| && x[t] == bin) == S;
    }
  }
}

/* SKELETON · HistogramAnyOrder
  Two sequences of NBINS counters are equal when they agree at every bin, and the verifier
  sees that by itself once it knows every bin's value.
  1. A forall statement over the bins 0 <= bin < NBINS, ensuring that counter bin of the
     atomic run equals Count(x, bin). Its body proves one arbitrary bin (steps 2-4).          R5
  2. ApplyCount at the all-zero histogram seq(NBINS, _ => 0): IsPerm(order, |x|) supplies
     its Threads and Distinct requires with no step.
  3. CountIsCard at x.
  4. The two milestones are about two different sets: the threads listed in order, and the
     positions 0 .. |x| - 1. IsPerm says they have the same members, but the verifier
     compares two set comprehensions only when told to: assert that the two are equal.      R4
  Milestones: ApplyCount, CountIsCard.
  Checkpoints. The empty body, or steps 2-4 for a single bin with no forall statement: "a
  postcondition could not be proved on this return path" (related location: the ensures).
  Without any one of steps 2-4: "possible violation of postcondition of forall statement", at
  the forall statement's ensures. The forall statement without its ensures: two warnings
  (warnings fail the checker), "the conclusion of the body of this forall statement will not
  be known outside the forall statement" and "Could not find a trigger", and the
  postcondition error.
*/

// BEGIN SPEC
lemma HistogramAnyOrder(x: seq<int>, order: seq<int>)
  requires Binned(x) && IsPerm(order, |x|)
  ensures Apply(seq(NBINS, _ => 0), x, order) == SeqHist(x)
// END SPEC
{
  forall bin | 0 <= bin < NBINS
    ensures Apply(seq(NBINS, _ => 0), x, order)[bin] == Count(x, bin)
  {
    ApplyCount(seq(NBINS, _ => 0), x, order, bin);
    CountIsCard(x, bin);
    assert (set t | t in order && x[t] == bin) == (set t | 0 <= t < |x| && x[t] == bin);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Count peels the last element of x, Apply the first entry of order, so there are two
    inductions, one per milestone (R1), and they meet in the middle at a set size. Every
    induction step rewrites the set of the bigger list as the smaller set plus at most one
    element (R2); Distinct is what makes that element new (R3).
H2. ApplyCount: call it on order[1..] with h[x[t] := h[x[t]] + 1]; S is the set over
    order[1..]. CountIsCard: call it on x[..n]; S uses x[..n][t] (R4). HistogramAnyOrder: no
    induction, a forall statement over the bins (R5) whose body is the two milestone calls
    plus one set equality (R4).
H3. The two induction calls, each inside `if |order| > 0` (`if |x| > 0`):
      ApplyCount(h[x[t] := h[x[t]] + 1], x, order[1..], bin);   with t = order[0]
      CountIsCard(x[..n], bin);                                  with n = |x| - 1
    and the key set equality of ApplyCount's x[t] == bin branch, with
    S = set u | u in order[1..] && x[u] == bin:
      assert (set u | u in order && x[u] == bin) == S + {t};
    HistogramAnyOrder opens with
      forall bin | 0 <= bin < NBINS
        ensures Apply(seq(NBINS, _ => 0), x, order)[bin] == Count(x, bin)
*/
