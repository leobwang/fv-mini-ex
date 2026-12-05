// M226 | Shared-memory tree reduction equals the sum | 15-20 min | lemma, helper lemmas, induction, halving stride, slices, sequence extensionality, barrier phases, synchronous semantics, CUDA reduction
// GOAL
//   Harris's CUDA reduction kernel #3 ("sequential addressing") sums the BLOCK = 128 ints of a
//   thread block's shared-memory array sh. For s = 64, 32, ..., 1, every thread tid < s runs
//   sh[tid] += sh[tid + s], and a barrier (__syncthreads: no thread passes it until all have
//   reached it) ends the phase; at the end sh[0] holds the total. RedStep(sh, s) is one phase,
//   Run(sh, s) runs the phases at strides s, s / 2, ..., 1 (Run(sh, 0) == sh), and Sum(a) is the
//   sum of the ints in a. Prove that the kernel leaves Sum(input) in cell 0. Each phase is
//   modeled synchronously (every thread reads sh as it was before the phase, and all writes land
//   together at the barrier), which is sound because the phase is race-free: thread tid < s
//   reads cells tid and tid + s and writes cell tid; no other thread writes cell tid, and no
//   thread writes tid + s, which lies in s .. 2s - 1. CUDA subset: __syncthreads only. Values
//   are int (no overflow).
//
// GUIDE
//   Entries R1–R5, W1–W2: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
const BLOCK: int := 128   // threads per block (blockDim.x), one sh cell per thread

function Sum(a: seq<int>): int { if |a| == 0 then 0 else Sum(a[..|a| - 1]) + a[|a| - 1] }

// Harris, "Optimizing Parallel Reduction in CUDA", kernel #3 (sequential addressing):
//   for (unsigned int s = blockDim.x / 2; s > 0; s >>= 1) {   -> Run(sh, s), from s = BLOCK / 2
//     if (tid < s) sdata[tid] += sdata[tid + s];               -> RedStep(sh, s)
//     __syncthreads();                                         -> the end of one RedStep phase
//   }
//   if (tid == 0) g_odata[blockIdx.x] = sdata[0];              -> Run(input, BLOCK / 2)[0]
function RedStep(sh: seq<int>, s: int): seq<int>
  requires |sh| == BLOCK && 0 <= s && 2 * s <= BLOCK
  ensures |RedStep(sh, s)| == BLOCK
  ensures forall tid :: 0 <= tid < BLOCK ==>
            RedStep(sh, s)[tid] == (if tid < s then sh[tid] + sh[tid + s] else sh[tid])
{
  seq(BLOCK, tid requires 0 <= tid < BLOCK =>
    if tid < s then sh[tid] + sh[tid + s] else sh[tid])
}

function Run(sh: seq<int>, s: int): seq<int>
  requires |sh| == BLOCK && 0 <= s && 2 * s <= BLOCK
  ensures |Run(sh, s)| == BLOCK
  decreases s
{
  if s == 0 then sh else Run(RedStep(sh, s), s / 2)
}
// END SPEC

lemma {:induction false} SumAppend(a: seq<int>, b: seq<int>)
  ensures Sum(a + b) == Sum(a) + Sum(b)
  decreases |b|
{
  if |b| == 0 {
    assert a + b == a;
  } else {
    assert (a + b)[..|a + b| - 1] == a + b[..|b| - 1];
    SumAppend(a, b[..|b| - 1]);
  }
}

lemma SumPairwise(x: seq<int>, a: seq<int>, b: seq<int>)
  requires |x| == |a| == |b|
  requires forall i :: 0 <= i < |x| ==> x[i] == a[i] + b[i]
  ensures Sum(x) == Sum(a) + Sum(b)
{
}

// One phase folds the live part sh[..2 * s] into its first s cells and keeps its total.
lemma StepSum(sh: seq<int>, s: int)
  requires |sh| == BLOCK && 0 <= s && 2 * s <= BLOCK
  ensures Sum(RedStep(sh, s)[..s]) == Sum(sh[..2 * s])
{
  SumPairwise(RedStep(sh, s)[..s], sh[..s], sh[s..2 * s]);
  assert sh[..2 * s] == sh[..s] + sh[s..2 * s];
  SumAppend(sh[..s], sh[s..2 * s]);
}

// WHY: KernelSum is only the case s = 64, and the induction needs every stride the kernel runs.
// The set lists them: with the range 1 <= s <= 64 the statement is false (s = 3 skips cell 2).
lemma {:induction false} Gen(sh: seq<int>, s: int)
  requires |sh| == BLOCK && s in {1, 2, 4, 8, 16, 32, 64}
  ensures Run(sh, s)[0] == Sum(sh[..2 * s])
  decreases s
{
  StepSum(sh, s);
  if s > 1 {
    Gen(RedStep(sh, s), s / 2);
  }
}

/* SKELETON · KernelSum
  Before the phase at stride s, the cells still to be added are the LIVE part sh[..2 * s]; the
  phase folds it into its first s cells and keeps its total. Prove that, and what it gives for
  Run, as helper lemmas of your own (outside the spec regions); KernelSum then uses it once.
  1. Helper: Sum(a + b) == Sum(a) + Sum(b), with {:induction false} and induction on |b|. Each
     case needs one extensionality step: a + b is a when b is empty, and otherwise (a + b)
     without its last element is a + (b without its last element).              R1, R2, W1
  2. Helper: if x[i] == a[i] + b[i] at every index (x, a, b of one length), then
     Sum(x) == Sum(a) + Sum(b). Leave {:induction false} off: Dafny's automatic induction
     proves it with an empty body (it makes the recursive call on the three prefixes that R2
     writes by hand). Step 1 still needs its two extensionality steps.            R2
  3. Helper (one phase keeps the live total): Sum(RedStep(sh, s)[..s]) == Sum(sh[..2 * s]).
     Step 2 on the first s cells of RedStep(sh, s) against sh[..s] and sh[s..2 * s], then
     write sh[..2 * s] as that concatenation and apply step 1.                  R3, W2
  4. Helper (the generalization): for every stride s in {1, 2, 4, 8, 16, 32, 64}, Run(sh, s)[0]
     in terms of the live part of sh at stride s. Use the set as the requires, with
     {:induction false} and decreases s: step 3 at s, then the recursive call on
     (RedStep(sh, s), s / 2) when s > 1. That s / 2 is again in the set, by itself; that Run
     unfolds one phase, and the case s = 1, by themselves (R4). Only powers of two work: a
     phase at an odd stride such as 3 leaves cell 2 out of the next phase.      R4
  5. In KernelSum: step 4 at s = BLOCK / 2, then one extensionality step turning input[..BLOCK]
     into input.                                                                R5
  Checkpoints (try each on a copy of this file with `tools/check-file <copy>`). The empty body
  (the stub): "a postcondition could not be proved on this return path" (related location:
  KernelSum's ensures). Step 5 without the extensionality step: "Verification out of resource"
  on KernelSum. Step 1 without either extensionality step, or without the recursive call: the
  postcondition error on that path, related location your helper's ensures. Step 2 with
  {:induction false} and still an empty body: the same error on step 2's ensures. Step 3
  without the step-2 call, or without the concatenation step: the same error on step 3's
  ensures. Step 3 without the step-1 call: "Verification out of resource" on step 3's helper,
  not a clean error (guide W2 shows a postcondition error there). Step 4 without the recursive
  call, or with 1 <= s <= 64 in place of the set: the postcondition error on step 4's ensures.
*/

// BEGIN SPEC
lemma KernelSum(input: seq<int>)
  requires |input| == BLOCK
  ensures Run(input, BLOCK / 2)[0] == Sum(input)
// END SPEC
{
  Gen(input, BLOCK / 2);
  assert input[..BLOCK] == input;
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Each phase halves the live part sh[..2 * s] and keeps its total. So prove a statement for
    EVERY stride in {1, 2, ..., 64} by induction (R4), and KernelSum is its case s = 64 plus one
    extensionality step (R5).
H2. Three helpers about Sum first: over an append (R1, R2, as in W1), over a pointwise sum of
    two sequences (automatic induction, empty body), and one phase (W2: the pointwise helper, a
    concatenation step R3, then the append helper). Then the stride induction: the one-phase
    helper, then the recursive call on (RedStep(sh, s), s / 2).
H3. The generalization (step 4):
      lemma {:induction false} Gen(sh: seq<int>, s: int)
        requires |sh| == BLOCK && s in {1, 2, 4, 8, 16, 32, 64}
        ensures Run(sh, s)[0] == Sum(sh[..2 * s])
        decreases s
    and the body of KernelSum:  Gen(input, BLOCK / 2); assert input[..BLOCK] == input;
*/
