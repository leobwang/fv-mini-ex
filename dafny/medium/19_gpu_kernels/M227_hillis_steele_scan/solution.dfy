// M227 | Hillis-Steele inclusive scan | 15-20 min | lemma, seq comprehension, induction on a doubling stride, decreases, forall statement, range sums, double buffering, CUDA scan
// GOAL
//   The naive (Hillis-Steele) inclusive scan of GPU Gems 3, ch. 39. A block of BLOCK = 128
//   threads scans an array of BLOCK ints in shared memory, so that element t ends up holding
//   SumR(input, 0, t + 1), where SumR(a, lo, hi) = a[lo] + ... + a[hi - 1] (0 when lo == hi).
//   The kernel runs barrier phases with strides s = 1, 2, 4, ..., 64. In the phase with stride s,
//   thread t (0 <= t < BLOCK) adds the element s places to its left when t >= s, and keeps its
//   element when t < s: that phase is HSStep(sh, s). Run(sh, s) applies the phases from stride s
//   on, doubling s while s < BLOCK, and Scan(input) = Run(input, 1). Each phase is modeled
//   synchronously (every thread reads the buffer as it was before the phase, and all writes land
//   together), which is exact here because the kernel double-buffers: it reads one shared buffer
//   and writes the other. CUDA subset: __syncthreads only. Prove ScanCorrect: every element of
//   Scan(input) is the sum of input up to and including it. Values are int (no overflow).
//
// GUIDE
//   Entries R1–R3, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
const BLOCK: int := 128   // threads per block (blockDim.x), and the array length n

// SumR(a, lo, hi) = a[lo] + ... + a[hi - 1]; 0 when lo == hi.
function SumR(a: seq<int>, lo: int, hi: int): int
  requires 0 <= lo <= hi <= |a|
  decreases hi - lo
{
  if lo == hi then 0 else SumR(a, lo, hi - 1) + a[hi - 1]
}

// GPU Gems 3, ch. 39, Example 39-1 (naive double-buffered scan), made inclusive (no shift when
// loading) and with its `+=` line corrected to read only the in-buffer:
//   for (int offset = 1; offset < n; offset *= 2) {   -> Run(sh, s), with s = offset, n = BLOCK
//     pout = 1 - pout; pin = 1 - pout;                -> HSStep reads sh, returns the out-buffer
//     if (thid >= offset)                             -> tid >= s: sh[tid] + sh[tid - s]
//       temp[pout*n+thid] = temp[pin*n+thid] + temp[pin*n+thid - offset];
//     else                                            -> tid < s: sh[tid]
//       temp[pout*n+thid] = temp[pin*n+thid];
//     __syncthreads();                                -> one HSStep per barrier phase
//   }
function HSStep(sh: seq<int>, s: int): seq<int>
  requires |sh| == BLOCK && 0 <= s < BLOCK
{
  seq(BLOCK, tid requires 0 <= tid < BLOCK => if tid >= s then sh[tid] + sh[tid - s] else sh[tid])
}

function Run(sh: seq<int>, s: int): seq<int>
  requires |sh| == BLOCK && s >= 1
  ensures |Run(sh, s)| == BLOCK
  decreases BLOCK - s
{
  if s >= BLOCK then sh else Run(HSStep(sh, s), 2 * s)
}

// The kernel's loop starts at offset = 1.
function Scan(input: seq<int>): seq<int>
  requires |input| == BLOCK
{
  Run(input, 1)
}
// END SPEC

// The window start: t - s + 1, clamped at 0.
function Win(s: int, t: int): int { if t - s + 1 < 0 then 0 else t - s + 1 }

lemma Split(a: seq<int>, lo: int, mid: int, hi: int)
  requires 0 <= lo <= mid <= hi <= |a|
  ensures SumR(a, lo, mid) + SumR(a, mid, hi) == SumR(a, lo, hi)
{
}

lemma StepInv(input: seq<int>, sh: seq<int>, s: int)
  requires |input| == BLOCK && |sh| == BLOCK && 1 <= s < BLOCK
  requires forall t :: 0 <= t < BLOCK ==> sh[t] == SumR(input, Win(s, t), t + 1)
  ensures forall t :: 0 <= t < BLOCK ==> HSStep(sh, s)[t] == SumR(input, Win(2 * s, t), t + 1)
{
  forall t | s <= t < BLOCK ensures HSStep(sh, s)[t] == SumR(input, Win(2 * s, t), t + 1) {
    // WHY: sh[t] covers Win(s, t) = t - s + 1 .. t and sh[t - s] covers Win(2 * s, t) .. t - s;
    // the verifier glues the two sums only at that meeting point.
    Split(input, Win(2 * s, t), t - s + 1, t + 1);
  }
}

lemma RunInv(input: seq<int>, sh: seq<int>, s: int)
  requires |input| == BLOCK && |sh| == BLOCK && s >= 1
  requires forall t :: 0 <= t < BLOCK ==> sh[t] == SumR(input, Win(s, t), t + 1)
  ensures forall t :: 0 <= t < BLOCK ==> Run(sh, s)[t] == SumR(input, 0, t + 1)
  decreases BLOCK - s
{
  if s < BLOCK {
    StepInv(input, sh, s);
    RunInv(input, HSStep(sh, s), 2 * s);
  }
}

/* SKELETON · ScanCorrect
  ScanCorrect is about the last phase only. Prove a stronger fact that holds before EVERY phase,
  about any buffer, and use it once at s = 1. Your helpers go outside the spec regions.
  1. The window. Before the phase with stride s, element t holds the sum of the s inputs ending
     at t, cut off at index 0: SumR(input, <start>, t + 1), where the start is t - s + 1 clamped
     at 0. Name the start as a function of (s, t) of your own, written with if-then-else.     W1
  2. A split lemma: SumR(a, lo, mid) + SumR(a, mid, hi) == SumR(a, lo, hi) for
     0 <= lo <= mid <= hi <= |a|. Dafny proves it by automatic induction: the body can be empty.
  3. One phase. If every element t of sh holds its window sum for s, then every element t of
     HSStep(sh, s) holds its window sum for 2 * s. A forall statement over the active threads
     s <= t < BLOCK, with one split call where the two windows meet. The inactive threads
     t < s need no step (both windows already start at 0), and neither do the elements of the
     seq comprehension.                                                                 R1, R2, W1
  4. The run. If every element t of sh holds its window sum for s (any s >= 1), then every element
     t of Run(sh, s) is SumR(input, 0, t + 1). R3's shape: decreases BLOCK - s, and a case split
     on s < BLOCK (step 3 requires it); in that case step 3 at s, then this lemma at
     (HSStep(sh, s), 2 * s). The base case s >= BLOCK needs no step: Run returns sh unchanged,
     and every window already starts at 0.                                                   R3
  5. In ScanCorrect: one call of step 4 at s = 1. That input[t] is its own window sum for s = 1
     needs no step.
  Checkpoints (try each on a copy of this file with `tools/check-file <copy>`). The empty body
  (the stub): "a postcondition could not be proved on this return path" (related location: the
  ensures of ScanCorrect). Step 3 without the split call, or with the split started at 0 (lo = 0)
  instead of at the start of the 2 * s window: "possible violation of postcondition of forall
  statement" on the forall's ensures. With the cut at 0 (mid = 0) instead of where the windows
  meet, that error comes with a second one, "a precondition for this call could not be proved" at
  the split call (related location: `lo <= mid`), since the 2 * s window starts above 0 once
  t >= 2 * s. Step 3 with the forall over every thread 0 <= t < BLOCK: "a precondition for this call
  could not be proved" at the split call (related location: `lo <= mid`). Step 4 without the
  decreases: "cannot prove termination; try supplying a decreases clause" at the recursive call;
  without the step 3 call: "a precondition for this call could not be proved" at the recursive
  call. Step 4 without the recursive call still verifies: Dafny's automatic induction supplies it.
*/

// BEGIN SPEC
lemma ScanCorrect(input: seq<int>)
  requires |input| == BLOCK
  ensures forall t :: 0 <= t < BLOCK ==> Scan(input)[t] == SumR(input, 0, t + 1)
// END SPEC
{
  RunInv(input, input, 1);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. An induction over the phases needs a hypothesis that holds before every phase, not only
    the first. What does element t hold just before the phase with stride s? (W1)
H2. Element t holds the sum of the last s inputs ending at t, cut off at 0. Prove that one phase
    takes that window from s to 2 * s, with a split where the two windows meet (R2, W1); then a
    run lemma by induction on the stride with decreases BLOCK - s (R3), called at
    (input, input, 1).
H3. The window start and the invariant, as in W1:
      function Win(s: int, t: int): int { if t - s + 1 < 0 then 0 else t - s + 1 }
      forall t :: 0 <= t < BLOCK ==> sh[t] == SumR(input, Win(s, t), t + 1)
    and the split call inside the phase lemma's forall statement over s <= t < BLOCK, if the
    split lemma is Split(a, lo, mid, hi):
      Split(input, Win(2 * s, t), t - s + 1, t + 1);
*/
