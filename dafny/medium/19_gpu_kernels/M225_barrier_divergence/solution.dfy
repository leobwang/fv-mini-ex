// M225 | Barrier divergence: misplaced and early-exit __syncthreads | 10-15 min | lemma, lambda, forall statement, witness, induction, iff, barrier divergence, CUDA reduction
// GOAL
//   __syncthreads() is a block-wide barrier: no thread of the block passes it until every thread
//   has reached it. CUDA requires all threads of a block to reach the same barriers in the same
//   order; a barrier inside a branch that only some threads take is undefined behaviour (the
//   block hangs or mismatches barriers), which GPUVerify reports as barrier divergence. The
//   topic's synchronous phase model (every thread reads memory as it was before the phase, and
//   all writes land together) assumes it never happens. A block has BLOCK = 128 threads
//   t = 0 .. BLOCK - 1. In the reduction loop `for (s = ...; s > 0; s >>= 1)` (s >>= 1 is
//   s / 2) the barrier sits either after the `if (tid < s)` (inside = false, Harris's kernel #3)
//   or inside it (inside = true, the bug). Meets(inside, t, s) says whether thread t reaches the
//   barrier of the pass with stride s, and the trace Trace(inside, t, s) is the list of strides
//   at which t reaches it. A trace map tr gives each thread its trace (the lambda
//   `t => Trace(false, t, s)` sends t to Trace(false, t, s)), and NonDivergent(tr) says all
//   BLOCK threads have the same trace. Prove five lemmas. Two are facts at every stride:
//   SameOutside (with the barrier after the `if`, any two threads have the same trace) and
//   SilentInside (with the barrier inside, a thread t >= s never reaches it). Both carry
//   {:induction false}, which turns off Dafny's automatic induction, so you write it. Then
//   (a) GoodNonDivergent: kernel #3 never diverges, for every start stride s. (b) BadDiverges:
//   the bug diverges for every start stride 1 <= s < BLOCK. (c) EarlyExitDivergence: block
//   b >= 0 of a launch over n elements, where thread t has the global index Gid(b, t) =
//   b * BLOCK + t and returns before the loop when Gid(b, t) >= n, diverges exactly when it is
//   partial: some of its threads have Gid(b, t) < n and some do not.
//
// GUIDE
//   Entries R1–R4, W1–W2: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each lemma below has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
const BLOCK: int := 128   // threads per block (blockDim.x)

// unsigned int i = blockIdx.x * blockDim.x + threadIdx.x;   with blockDim.x == BLOCK
function Gid(b: int, t: int): int { b * BLOCK + t }

// Harris, "Optimizing Parallel Reduction in CUDA", kernel #3 (sequential addressing), and the
// same loop with the barrier moved into the branch:
//   for (unsigned int s = blockDim.x / 2; s > 0; s >>= 1) {   -> Trace(inside, t, s), then s / 2
//     if (tid < s) sdata[tid] += sdata[tid + s];               -> inside == false:
//     __syncthreads();                                         ->   every thread meets it
//   }
//     if (tid < s) { sdata[tid] += sdata[tid + s]; __syncthreads(); }
//                                                              -> inside == true: only t < s
function Meets(inside: bool, t: int, s: int): bool {
  if inside then t < s else true
}

// The strides of the passes in which thread t reaches the barrier, in order.
function Trace(inside: bool, t: int, s: int): seq<int>
  decreases s
{
  if s <= 0 then [] else (if Meets(inside, t, s) then [s] else []) + Trace(inside, t, s / 2)
}

// Kernel #3 with an early return instead of padding the last block with 0:
//   if (i >= n) return;                                        -> [] (no barrier at all)
//   sdata[tid] = g_idata[i]; ... the loop above ...            -> Trace(false, t, BLOCK / 2)
// (The __syncthreads() after the load is left out of the traces.)
function EarlyExit(b: int, t: int, n: int): seq<int>
{
  if Gid(b, t) >= n then [] else Trace(false, t, BLOCK / 2)
}

// All BLOCK threads reach the same barriers in the same order.
ghost predicate NonDivergent(tr: int -> seq<int>) {
  forall t, u :: 0 <= t < BLOCK && 0 <= u < BLOCK ==> tr(t) == tr(u)
}
// END SPEC

/* SKELETON · SameOutside
  1. Induction on the stride: when s > 0, call SameOutside at s / 2 (under the `if`, so that
     the stride goes down). Trace(false, t, s) and Trace(false, u, s) unfold one level by
     themselves, and Meets(false, _, s) is true for both threads; the call says the two tails
     are equal. When s <= 0 both traces are [], with no step.                                R1
  Checkpoints (try each on a copy of this file with `tools/check-file <copy>`). The stub's
  empty body: "a postcondition could not be proved on this return path" (related location: the
  ensures). The call without the `if`: two errors on the call, the first "cannot prove
  termination; try supplying a decreases clause".
*/

// BEGIN SPEC
lemma {:induction false} SameOutside(t: int, u: int, s: int)
  ensures Trace(false, t, s) == Trace(false, u, s)
// END SPEC
{
  if s > 0 { SameOutside(t, u, s / 2); }
}

/* SKELETON · GoodNonDivergent
  1. The verifier applies the lambda by itself, so NonDivergent needs
     Trace(false, t, s) == Trace(false, u, s) for every pair t, u. Lift SameOutside to all
     pairs with a forall statement.                                                         R2
  Checkpoints. The stub's empty body, or one call such as SameOutside(0, BLOCK - 1, s)
  instead of the forall statement: "a postcondition could not be proved on this return path"
  (related location: the ensures).
*/

// BEGIN SPEC
lemma GoodNonDivergent(s: int)
  ensures NonDivergent(t => Trace(false, t, s))
// END SPEC
{
  forall t, u ensures Trace(false, t, s) == Trace(false, u, s) { SameOutside(t, u, s); }
}

/* SKELETON · SilentInside
  1. Induction on the stride, as in SameOutside: when s > 0, call SilentInside at s / 2. Its
     requires holds there by itself (t >= s >= s / 2). Meets(true, t, s) is false because
     t >= s, so the first pass adds nothing.                                            R1, W1
  Checkpoints. The stub's empty body: "a postcondition could not be proved on this return
  path" (related location: the ensures).
*/

// BEGIN SPEC
lemma {:induction false} SilentInside(t: int, s: int)
  requires t >= s
  ensures Trace(true, t, s) == []
// END SPEC
{
  if s > 0 { SilentInside(t, s / 2); }
}

/* SKELETON · BadDiverges
  1. Two witnesses on the two sides of the guard: thread 0 is active in the first pass, so its
     trace starts with s (one unfolding, no step); thread BLOCK - 1 >= s never meets the
     barrier (call SilentInside for it).                                                    W1
  2. To refute NonDivergent, name the trace map with the SAME lambda as the ensures,
     `var tr := t => Trace(true, t, s);`, and assert that tr differs at the two threads.    R3
  Checkpoints. The stub's empty body: "a postcondition could not be proved on this return
  path" (related location: the ensures). Step 2 without the call of step 1: "assertion might
  not hold" on that assert. An assert about Trace(true, 0, s) and Trace(true, BLOCK - 1, s)
  instead of tr(0) and tr(BLOCK - 1): it verifies, and the postcondition error stays.
*/

// BEGIN SPEC
lemma BadDiverges(s: int)
  requires 1 <= s < BLOCK
  ensures !NonDivergent(t => Trace(true, t, s))
// END SPEC
{
  SilentInside(BLOCK - 1, s);
  // WHY: the verifier refutes the forall in NonDivergent only at terms it sees as applications
  // of this lambda; `assert Trace(true, 0, s) != Trace(true, BLOCK - 1, s);` verifies but does not.
  var tr := t => Trace(true, t, s);
  assert tr(0) != tr(BLOCK - 1);
}

/* SKELETON · EarlyExitDivergence
  The iff is two implications. Write one line for each failing case; the rest is automatic.
  1. ==>, by contraposition: when the block is partial, b * BLOCK < n < (b + 1) * BLOCK, name
     the trace map and assert two threads with different traces, inside an `if` on that
     condition. Pick one thread that runs the loop and one that returns early (trace []).  R4, R3
  2. <==: when no thread runs the loop (n <= b * BLOCK) every trace is [], with no step. When
     every thread runs it ((b + 1) * BLOCK <= n) every trace is Trace(false, t, BLOCK / 2),
     and the verifier needs SameOutside lifted to all pairs at s = BLOCK / 2, with the same
     forall statement as in GoodNonDivergent (calling GoodNonDivergent itself does not help:
     it is about a different lambda). The Gid arithmetic needs no step.                  R2, W2
  Checkpoints. The stub's empty body, or either step alone: "a postcondition could not be
  proved on this return path" (related location: the ensures; without step 2 the error points
  at the `if` of step 1). A witness pair of two threads that both run the loop, such as tr(0)
  and tr(1): "assertion might not hold" on it.
*/

// BEGIN SPEC
lemma EarlyExitDivergence(b: int, n: int)
  requires b >= 0
  ensures NonDivergent(t => EarlyExit(b, t, n)) <==> (n <= b * BLOCK || (b + 1) * BLOCK <= n)
// END SPEC
{
  var tr := t => EarlyExit(b, t, n);
  if b * BLOCK < n < (b + 1) * BLOCK {
    assert tr(0) != tr(BLOCK - 1);
  }
  forall t, u ensures Trace(false, t, BLOCK / 2) == Trace(false, u, BLOCK / 2) {
    SameOutside(t, u, BLOCK / 2);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The two helpers are inductions on the stride: call the lemma itself at s / 2 (R1). Proving
    NonDivergent needs a fact for every pair of threads (a forall statement, R2); refuting it
    needs two named threads whose traces differ, written as applications of the trace map (R3).
H2. SameOutside and SilentInside: `if s > 0 { <the lemma>(…, s / 2); }` (R1, W1). (a) lifts
    SameOutside (R2). (b) uses SilentInside at thread BLOCK - 1, with thread 0 as the other
    witness (R3). (c) has W2's parts: a witness in the partial case (R4), and SameOutside lifted
    at BLOCK / 2 for the full case (R2).
H3. The key lines of (b) and (c):
      SilentInside(BLOCK - 1, s);
      var tr := t => Trace(true, t, s); assert tr(0) != tr(BLOCK - 1);
      var tr := t => EarlyExit(b, t, n);
      if b * BLOCK < n < (b + 1) * BLOCK { assert tr(0) != tr(BLOCK - 1); }
      forall t, u ensures Trace(false, t, BLOCK / 2) == Trace(false, u, BLOCK / 2) { SameOutside(t, u, BLOCK / 2); }
*/
