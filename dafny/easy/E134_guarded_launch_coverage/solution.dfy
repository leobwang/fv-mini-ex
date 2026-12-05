// E134 | A guarded launch covers exactly 0..N | 2-3 min | forall statement, set comprehension, two bound variables, witness, / and %, ceiling division, GPU kernel, CUDA, guarded launch
// GOAL
//   CUDA subset: blockIdx.x, threadIdx.x, blockDim.x and the guard `if (i < n)`; one write per
//   thread, no shared memory, no barrier. A block has BLOCK = 128 threads; thread t
//   (0 <= t < BLOCK) of block b has the global index Gid(b, t) = b * BLOCK + t. To process n
//   elements the host launches Grid(n) = (n + BLOCK - 1) / BLOCK blocks (n / BLOCK rounded up),
//   and each thread writes element Gid(b, t) only when Gid(b, t) < n. Covered(n) is the set of
//   indices some thread writes. Prove Cover: Covered(n) is exactly 0 .. n - 1, so no element is
//   skipped and no thread writes past the end. Indices are mathematical ints (no overflow).
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used.

// Models the CUDA samples kernel vectorAdd and its launch:
//   __global__ void vectorAdd(const float *A, const float *B, float *C, int n) {
//     int i = blockDim.x * blockIdx.x + threadIdx.x;
//     if (i < n) C[i] = A[i] + B[i];
//   }
//   vectorAdd<<<(n + 127) / 128, 128>>>(A, B, C, n);

/* SKELETON · Cover
  1. The ==> direction (every written index is in 0 .. n - 1) needs no step: membership in
     Covered(n) hands the verifier a pair (b, t) with i == Gid(b, t), and the bounds on i
     follow from the bounds on b, t and the guard.                                       R3
  2. The <== direction: a forall statement over the i with 0 <= i < n, whose ensures is
     i in Covered(n).                                                                    R3
  3. In its body, name the thread that writes i: block i / BLOCK, lane i % BLOCK. The
     verifier knows that pair is in range and recombines to i, but it uses the pair only
     once the term Gid(<block>, <lane>) is in the proof: assert that it equals i.        R1, R2
     That block lies inside the grid with no step: Grid(n) rounds up.                    R4
  Checkpoints. The stub's empty body: "a postcondition could not be proved on this return
  path" (related location: the ensures). The forall statement of step 2 with an empty body:
  "possible violation of postcondition of forall statement" on its ensures. A body that
  asserts only the bounds of the pair (0 <= i / BLOCK < Grid(n) && 0 <= i % BLOCK < BLOCK)
  and never mentions Gid of it: the same forall error.
*/

// BEGIN SPEC
const BLOCK: int := 128

// int i = blockDim.x * blockIdx.x + threadIdx.x;   with blockDim.x == BLOCK
function Gid(b: int, t: int): int { b * BLOCK + t }

// gridDim.x = (n + 127) / 128;   the launch <<<Grid(n), BLOCK>>>
function Grid(n: int): int { (n + BLOCK - 1) / BLOCK }

// if (i < n) C[i] = ...;   the indices the launched threads write
function Covered(n: int): set<int> {
  set b, t | 0 <= b < Grid(n) && 0 <= t < BLOCK && Gid(b, t) < n :: Gid(b, t)
}

lemma Cover(n: int)
  requires n >= 0
  ensures forall i :: i in Covered(n) <==> 0 <= i < n
// END SPEC
{
  // WHY: the verifier never invents the pair (b, t); naming Gid(i / BLOCK, i % BLOCK) supplies it.
  forall i | 0 <= i < n
    ensures i in Covered(n)
  {
    assert Gid(i / BLOCK, i % BLOCK) == i;
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Only one direction needs work: a member of Covered(n) is already a Gid(b, t) < n (R3).
    For an i in 0 .. n - 1, which block and which lane write it? (R1, R2)
H2. A forall statement over 0 <= i < n with ensures i in Covered(n) (R3). Its body names the
    witness pair (i / BLOCK, i % BLOCK) through the term Gid of it (R2). Grid(n) needs no step (R4).
H3. The body of the forall statement is one line: assert Gid(i / BLOCK, i % BLOCK) == i;
*/
