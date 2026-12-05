// E132 | One synchronous shared-memory phase | 1-2 min | seq comprehension, partial lambda, guard in a lambda, barrier phase, synchronous semantics, GPU kernels
// GOAL
//   A CUDA thread block has BLOCK = 128 threads, numbered tid = 0 .. BLOCK - 1, and a
//   shared-memory array sh of BLOCK ints, one cell per thread. A barrier (__syncthreads(): no
//   thread passes it until every thread has reached it) cuts a kernel into phases. We model a
//   phase with SYNCHRONOUS semantics: every thread reads sh as it was before the phase, and all
//   writes land together at the barrier, so a phase is a function from the old sh to the new
//   one. That model is sound only for a race-free phase (no cell is written by one thread and
//   read or written by another). This phase is race-free: thread tid writes only cell tid, and
//   its extra read sh[tid + s] hits a cell s .. 2s - 1 that no thread writes. Write RedStep(sh, s),
//   one step of a tree reduction with stride s, as one seq comprehension over tid; the ensures
//   give its length and every element. CUDA subset: __syncthreads only. Values are int (no
//   overflow).
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The function below has a SKELETON: the order in which those entries are used.

/* SKELETON · RedStep
  1. The body is ONE seq comprehension with one element per thread: element tid is what thread
     tid leaves in its cell sh[tid] at the barrier. The lambda indexes sh, so it needs a
     precondition bounding tid on both sides.                                                R1
  2. Element tid: the CUDA line's `if (tid < s)` becomes an if-then-else inside the lambda. An
     inactive thread (tid >= s) leaves its cell as it was. In the then-branch the guard, with
     the function's requires, keeps the second index in range: no extra step.                R2
  3. Every read is from sh, the memory before the phase (no update sh[i := v], no recursion):
     that is the synchronous model.                                                          R3
  Checkpoints. The lambda without its requires: two errors, "index out of range", at the first
  and the last sh[tid]. No guard (sh[tid] + sh[tid + s] for every tid): "index out of range" at
  sh[tid + s], plus "a postcondition could not be proved on this return path", related location
  the second ensures. The same with the lambda precondition 0 <= tid < s (only active threads):
  "all sequence indices must be in the domain of the initialization function" at `seq`, plus the
  postcondition error. Else-branch 0 (inactive threads clear their cell): the postcondition
  error only.
*/

// BEGIN SPEC
const BLOCK: nat := 128

// Models the loop body of Harris's CUDA reduction kernel 3 (sequential addressing):
//   for (s = blockDim.x / 2; s > 0; s >>= 1) {
//     if (tid < s) sdata[tid] += sdata[tid + s];   // this function, one value of s
//     __syncthreads();
//   }
function RedStep(sh: seq<int>, s: int): seq<int>
  requires |sh| == BLOCK && 0 <= s && 2 * s <= BLOCK
  ensures |RedStep(sh, s)| == BLOCK
  ensures forall tid :: 0 <= tid < BLOCK ==>
            RedStep(sh, s)[tid] == (if tid < s then sh[tid] + sh[tid + s] else sh[tid])
// END SPEC
{
  seq(BLOCK, tid requires 0 <= tid < BLOCK =>
    if tid < s then sh[tid] + sh[tid + s] else sh[tid])
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. One element per thread: seq(BLOCK, <lambda over tid>) (R1). Read element tid off the
    second ensures.
H2. The lambda indexes sh, so give it the precondition 0 <= tid < BLOCK (R1). The CUDA guard is
    an if-then-else in the lambda (R2), and it is also what keeps sh[tid + s] in range.
H3. seq(BLOCK, tid requires 0 <= tid < BLOCK => if tid < s then … else …), with the two
    branches taken from the second ensures.
*/
