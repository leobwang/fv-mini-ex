// M229 | Grid-stride loop processes every element exactly once | 10-15 min | lemma, multiset, multiset count, recursive function, induction, generalization, decreases, automatic induction, % by a constant, GPU kernel, CUDA, grid-stride loop
// GOAL
//   CUDA subset: blockIdx.x, threadIdx.x, blockDim.x, gridDim.x and a loop that writes one
//   element per pass; no shared memory, no barrier. The host launches GRID = 4 blocks of
//   BLOCK = 128 threads, so G = GRID * BLOCK = 512 threads; thread t of block b has the global
//   index b * BLOCK + t, and these indices are exactly 0 .. G - 1, so the spec names a thread
//   by its global index alone (BLOCK and GRID are documentation only). To handle any number N
//   of elements, each thread runs a grid-stride loop: it starts at its global index and steps
//   by G while below N. Iters(i, N) is the multiset of elements one thread writes when its loop
//   starts at i, and AllWrites(k, N) adds up (multiset sum) the writes of the threads with
//   global index 0 .. k - 1. For a multiset m, m[x] is how many times x occurs in m. Prove
//   ExactlyOnce: in AllWrites(G, N) every element 0 <= x < N occurs exactly once and nothing
//   else occurs, so no element is skipped, none is written twice, and nothing past the end is
//   touched. Hence the threads' writes are disjoint (no write-write race); the lemma proves this
//   coverage fact, not a statement about execution order. Indices are mathematical ints (no
//   overflow).
//
// GUIDE
//   Entries R1–R4, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
const BLOCK: int := 128   // threads per block (blockDim.x); documentation only
const GRID: int := 4      // blocks in the grid (gridDim.x); documentation only
const G: int := 512       // GRID * BLOCK, written as a literal so that `% G` is by a literal

// "CUDA Pro Tip: Write Flexible Kernels with Grid-Stride Loops" (saxpy), launched <<<GRID, BLOCK>>>:
//   for (int i = blockIdx.x * blockDim.x + threadIdx.x;   -> the start i: the global index
//        i < n;                                           -> Iters stops once i >= N
//        i += blockDim.x * gridDim.x)                     -> Iters(i + G, N)
//     y[i] = a * x[i] + y[i];                             -> one write of element i: multiset{i}
function Iters(i: int, N: int): multiset<int>
  decreases N - i
{
  if i >= N then multiset{} else multiset{i} + Iters(i + G, N)
}

// The writes of the threads with global index 0 .. k - 1 together. A multiset sum, so an
// element written by two threads would count 2.
function AllWrites(k: int, N: int): multiset<int>
  requires 0 <= k
{
  if k == 0 then multiset{} else AllWrites(k - 1, N) + Iters(k - 1, N)
}
// END SPEC

lemma IterCount(i: int, N: int, x: int)
  ensures Iters(i, N)[x] == (if i <= x < N && x % G == i % G then 1 else 0)
  // WHY: the induction goes up, from i to i + G. The default measure (the parameters in order)
  // does not shrink on that call; N - i does, and it is what automatic induction follows too.
  decreases N - i
{
  if i < N { IterCount(i + G, N, x); }
}

lemma AllCount(k: int, N: int, x: int)
  requires 0 <= k <= G
  ensures AllWrites(k, N)[x] == (if 0 <= x < N && x % G < k then 1 else 0)
{
  if k > 0 {
    AllCount(k - 1, N, x);
    IterCount(k - 1, N, x);
  }
}

/* SKELETON · ExactlyOnce
  ExactlyOnce is about all G threads and starts fixed at 0 .. G - 1, and neither recursion
  keeps them fixed: Iters moves its start up by G, AllWrites moves its thread count down by 1.
  So prove two stronger helper lemmas of your own (outside the spec regions), each for EVERY
  value of the moving argument, then finish with one call.
  1. Per thread, any start i: Iters(i, N)[x] is 1 exactly when x is at least i, below N, and
     has the same remainder mod G as i; otherwise 0. The induction goes UP from i to i + G, so
     give the lemma `decreases N - i`, then call it on i + G when i < N. Once the
     decreases is there the call is optional: automatic induction supplies it.       R1, R2, R3
     The remainder of i + G is the remainder of i with no step: G is a literal.           R4
  2. Per prefix of threads, any k with 0 <= k <= G: AllWrites(k, N)[x] is 1 exactly when x is
     in 0 .. N - 1 and its remainder mod G is below k; otherwise 0. Induction on k down to 0:
     when k > 0, call step 1's lemma on the last thread's start k - 1. The call on k - 1
     itself is optional: automatic induction supplies it.                            R3, W1
     The remainder facts (an x >= 0 with remainder k - 1 is at least k - 1) need no step.  R4
  3. In ExactlyOnce: step 2's lemma at k = G. Every remainder is below G; nothing else.    W1
  Checkpoints (try each on a copy of this file with `tools/check-file <copy>`). The empty body
  (the stub), or step 3 without its call: "a postcondition could not be proved on this return
  path" (related location: the ensures of ExactlyOnce). Step 1 without `decreases N - i`: "cannot
  prove termination; try supplying a decreases clause" and "decreases expression at index 0
  must be bounded below by 0" at the call on i + G; with neither the decreases nor the call:
  the postcondition error on your step-1 ensures. Step 1 with the call removed but the
  decreases kept: it still verifies (R3). Step 1 with `x % G == i` for `x % G == i % G`, or
  step 2 without `k <= G` or without the call of step 1: the postcondition error on that
  lemma's ensures.
*/

// BEGIN SPEC
lemma ExactlyOnce(N: int, x: int)
  requires N >= 0
  ensures AllWrites(G, N)[x] == (if 0 <= x < N then 1 else 0)
// END SPEC
{
  AllCount(G, N, x);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Calling ExactlyOnce on a smaller N does not help: the count at N - 1 says nothing about
    Iters(i, N) for the same starts, and relating the two needs an induction over each
    thread's start anyway. Ask instead which elements ONE thread writes from an arbitrary
    start i, and which elements the FIRST k threads write together. Each is an induction along
    one recursion (R2, W1).
H2. Two helper lemmas. Per thread: by induction up from i (`decreases N - i`, call on i + G),
    the count of x is 1 iff i <= x < N and x has i's remainder mod G (R2, R4). Per prefix: by
    induction on k (0 <= k <= G), using the per-thread lemma at start k - 1 (W1). Then
    ExactlyOnce is the prefix lemma at k = G.
H3. The two statements (helpers outside the spec regions):
      ensures Iters(i, N)[x] == (if i <= x < N && x % G == i % G then 1 else 0)
      requires 0 <= k <= G  ensures AllWrites(k, N)[x] == (if 0 <= x < N && x % G < k then 1 else 0)
    with `decreases N - i` on the first. The second calls the first at start k - 1.
*/
