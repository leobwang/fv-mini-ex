// M231 | Tiled shared-memory transpose for any multiple-of-32 size | 15-20 min | lemma, opaque/reveal, nonlinear arithmetic, helper lemmas, set comprehension, tuples, witness, / and %, forall statement, GPU kernel, CUDA, shared memory, matrix transpose
// GOAL
//   CUDA subset: blockIdx.x/.y, threadIdx.x/.y, one __shared__ tile and one __syncthreads. The
//   kernel transposes an R x C matrix inp (inp[row][col]) into a C x R row-major output, where
//   R = TILE * GR and C = TILE * GC for TILE = 32 and any grid size GR x GC (symbolic). Block
//   (bx, bY), with 0 <= bx < GC and 0 <= bY < GR (bY, not by: `by` is a Dafny keyword), has
//   TILE x TILE threads (tx, ty), each in 0 .. TILE - 1, and copies one 32 x 32 tile. Phase 1:
//   thread (tx, ty) stores input element (bY * TILE + ty, bx * TILE + tx) into slot Slot(ty, tx)
//   of a shared tile whose rows are padded to PITCH = 33 slots. The padding only avoids bank
//   conflicts in shared memory (a speed matter): nothing here depends on it or proves it. Phase 2,
//   after the barrier: it reads slot Slot(tx, ty) (tx and ty swapped), the value OutVal, and
//   writes it to the output index OutIdx = Flat(R, bx * TILE + ty, bY * TILE + tx), where
//   Flat(R, r, c) = r * R + c is element (r, c) of a matrix whose rows have length R. OutWrites
//   is the set of (OutIdx, OutVal) pairs of all threads. Phases are synchronous: every phase-1
//   write lands at once, and phase 2 reads the finished tile. Phase 1 is given as its result,
//   the tile LoadTile, slot by slot; that each slot has exactly one writer is built into it,
//   not proved (with the constant pitch it is automatic). Prove OutInRange (every write lands
//   in 0 .. C * R - 1), OutInjective (two threads never write the same index) and OutCovers
//   (for every output element (r, c), the pair (Flat(R, r, c), inp[c][r]) is in OutWrites).
//   Flat is opaque: its body is known only after `reveal Flat();`.
//
// GUIDE
//   Entries R1–R4, W1–W3: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemmas below have SKELETONs: the order in which those entries are used.

// BEGIN SPEC
const TILE: int := 32    // TILE_DIM: a block is TILE x TILE threads and copies one tile
const PITCH: int := 33   // TILE_DIM + 1: the padded row length of the shared tile

// inp is an R x C matrix: R rows, each of length C.
predicate Shape(inp: seq<seq<int>>, R: int, C: int) {
  |inp| == R && forall i :: 0 <= i < R ==> |inp[i]| == C
}

// Thread (tx, ty) of block (bx, bY) in the launch <<<dim3(GC, GR), dim3(TILE, TILE)>>>.
predicate Thread(GR: int, GC: int, bx: int, bY: int, tx: int, ty: int) {
  0 <= bx < GC && 0 <= bY < GR && 0 <= tx < TILE && 0 <= ty < TILE
}

// Element (r, c) of a row-major matrix whose rows have length R.
opaque function Flat(R: int, r: int, c: int): int { r * R + c }

// CUDA samples, transpose.cu, kernel transposeNoBankConflicts, with BLOCK_ROWS == TILE_DIM
// (one element per thread), width = C and height = R:
//   __shared__ float tile[TILE_DIM][TILE_DIM + 1];      -> Slot(i, j) is tile[i][j], flattened
//   tile[threadIdx.y][threadIdx.x] = idata[index_in];   -> LoadTile
//   __syncthreads();                                    -> phase 2 reads the finished LoadTile
//   odata[index_out] = tile[threadIdx.x][threadIdx.y];  -> OutIdx (index_out) and OutVal
// index_in is element (bY * TILE + ty, bx * TILE + tx) of idata; index_out is element
// (bx * TILE + ty, bY * TILE + tx) of odata, a C x R matrix whose rows have length R.
function Slot(i: int, j: int): int { i * PITCH + j }

// Phase 1 of block (bx, bY), as the tile it leaves: slot Slot(ty, tx), that is k with
// ty = k / PITCH and tx = k % PITCH, gets thread (tx, ty)'s input element. No thread writes the
// padding slots (k % PITCH == TILE) and phase 2 never reads them; the model puts 0 there.
function LoadTile(inp: seq<seq<int>>, GR: int, GC: int, bx: int, bY: int): seq<int>
  requires Shape(inp, TILE * GR, TILE * GC) && 0 <= bx < GC && 0 <= bY < GR
{
  seq(TILE * PITCH, k requires 0 <= k < TILE * PITCH =>
    if k % PITCH < TILE then inp[bY * TILE + k / PITCH][bx * TILE + k % PITCH] else 0)
}

// Phase 2: the output index that thread (tx, ty) of block (bx, bY) writes, and its value.
function OutIdx(GR: int, bx: int, bY: int, tx: int, ty: int): int {
  Flat(TILE * GR, bx * TILE + ty, bY * TILE + tx)
}

function OutVal(inp: seq<seq<int>>, GR: int, GC: int, bx: int, bY: int, tx: int, ty: int): int
  requires Shape(inp, TILE * GR, TILE * GC) && Thread(GR, GC, bx, bY, tx, ty)
{
  LoadTile(inp, GR, GC, bx, bY)[Slot(tx, ty)]
}

// The global writes of phase 2 over the whole grid: one (index, value) pair per thread.
ghost function OutWrites(inp: seq<seq<int>>, GR: int, GC: int): set<(int, int)>
  requires Shape(inp, TILE * GR, TILE * GC)
{
  set bx, bY, tx, ty | 0 <= bx < GC && 0 <= bY < GR && 0 <= tx < TILE && 0 <= ty < TILE
    :: (OutIdx(GR, bx, bY, tx, ty), OutVal(inp, GR, GC, bx, bY, tx, ty))
}
// END SPEC

lemma MulMono(a: int, b: int, n: int)
  requires a <= b && n >= 0
  ensures a * n <= b * n
{
}

lemma FlatBound(R: int, C: int, r: int, c: int)
  requires 0 <= r < C && 0 <= c < R
  ensures 0 <= Flat(R, r, c) < C * R
{
  reveal Flat();
  MulMono(r + 1, C, R);
}

/* SKELETON · OutInRange
  Flat is opaque, and with the symbolic row length R its body r * R + c is nonlinear: the
  verifier does not compare r * R with C * R by itself. Two helper lemmas of your own (outside
  the spec regions), each small, so that the nonlinear fact is proved where nothing else is:
  1. Monotonicity: a <= b && n >= 0 ==> a * n <= b * n. The body is empty: alone, this fact
     is easy for the verifier.                                                              R2
  2. A bound for Flat: 0 <= r < C && 0 <= c < R ==> 0 <= Flat(R, r, c) < C * R. Reveal Flat,
     then call step 1's helper at the next row, r + 1. The lower bound needs no step.   R1, W1
  3. In OutInRange: one call of step 2's helper, at R = TILE * GR, C = TILE * GC and the row
     and column that OutIdx passes to Flat.                                                 R1
  Checkpoints (try each on a copy of this file with `tools/check-file <copy>`). The stub's
  empty body: two errors "a postcondition could not be proved on this return path", one on
  each half of the ensures (related locations: `0 <= OutIdx(...)` and `... < (TILE * GC) *
  (TILE * GR)`). Step 2 without the reveal: the same two errors on your helper's ensures.
  Step 2 without the call: one of them, on the upper half `< C * R` of your helper's ensures.
  Only `reveal Flat();` in OutInRange instead of steps 1-3: "Verification out of resource".
*/

// BEGIN SPEC
lemma OutInRange(GR: int, GC: int, bx: int, bY: int, tx: int, ty: int)
  requires Thread(GR, GC, bx, bY, tx, ty)
  ensures 0 <= OutIdx(GR, bx, bY, tx, ty) < (TILE * GC) * (TILE * GR)
// END SPEC
{
  FlatBound(TILE * GR, TILE * GC, bx * TILE + ty, bY * TILE + tx);
}

lemma FlatLess(R: int, r: int, c: int, r2: int, c2: int)
  requires r < r2 && 0 <= c < R && 0 <= c2 < R
  ensures Flat(R, r, c) < Flat(R, r2, c2)
{
  reveal Flat();
  MulMono(1, r2 - r, R);
}

lemma FlatRowCol(R: int, r: int, c: int, r2: int, c2: int)
  requires 0 <= c < R && 0 <= c2 < R && Flat(R, r, c) == Flat(R, r2, c2)
  ensures r == r2 && c == c2
{
  // WHY: r * R is nonlinear. Each order of the rows goes through FlatLess, where the nonlinear
  // step sits alone; without either call this lemma runs out of resource. The reveal settles
  // only the equal-row case (c == c2).
  if r < r2 { FlatLess(R, r, c, r2, c2); }
  if r2 < r { FlatLess(R, r2, c2, r, c); }
  reveal Flat();
}

/* SKELETON · OutInjective
  Two threads with the same output index have the same output row and column (a fact about
  Flat), and the row bx * TILE + ty and column bY * TILE + tx determine the thread. That second
  half needs no step: TILE is a constant and ty, tx < TILE, so it comes by itself (R3).
  1. A later row has a larger flat index: r < r2, with both columns in 0 .. R - 1, gives
     Flat(R, r, c) < Flat(R, r2, c2). Reveal Flat and call the monotonicity helper on the row
     difference, as in W2: r2 - r >= 1 rows are at least R apart, and columns differ by less
     than R.                                                                            R1, W2
  2. Flat is injective on columns 0 .. R - 1: equal flat indices give r == r2 && c == c2.
     Split by cases. r < r2 and r2 < r each contradict step 1 (call it in each order). For
     r == r2, reveal Flat and the columns follow.                                           R1
  3. In OutInjective: one call of step 2's helper; the thread coordinates follow by
     themselves.                                                                            R3
  Checkpoints. The stub's empty body: four errors "a postcondition could not be proved on this
  return path", one on each conjunct of the ensures. Step 1 without the call: "Verification out
  of resource" on that helper. Step 2 with one of the two calls missing, or with only the
  reveal: "Verification out of resource" on step 2's helper. Step 2 without the reveal: "a
  postcondition could not be proved on this return path" (related location: its `c == c2`).
*/

// BEGIN SPEC
lemma OutInjective(GR: int, GC: int, bx: int, bY: int, tx: int, ty: int,
                   bx2: int, bY2: int, tx2: int, ty2: int)
  requires Thread(GR, GC, bx, bY, tx, ty) && Thread(GR, GC, bx2, bY2, tx2, ty2)
  requires OutIdx(GR, bx, bY, tx, ty) == OutIdx(GR, bx2, bY2, tx2, ty2)
  ensures bx == bx2 && bY == bY2 && tx == tx2 && ty == ty2
// END SPEC
{
  FlatRowCol(TILE * GR, bx * TILE + ty, bY * TILE + tx, bx2 * TILE + ty2, bY2 * TILE + tx2);
}

/* SKELETON · OutCovers
  Output element (r, c) is row r, column c of the C x R result. No reveal is needed here.
  1. A forall statement over 0 <= r < TILE * GC and 0 <= c < TILE * GR, whose ensures is the
     membership.                                                                            W3
  2. In its body, name the thread that writes (r, c). The output row is bx * TILE + ty, so
     bx = r / TILE and ty = r % TILE; the output column is bY * TILE + tx, so bY = c / TILE
     and tx = c % TILE. The verifier knows that thread is in range and that the pieces
     recombine to r and c (R3), but it uses the thread only once the term OutIdx of it is in
     the proof: assert that it equals Flat(TILE * GR, r, c). That holds without a reveal: the
     arguments of Flat are equal.                                                       R3, R4
  3. The value needs no step: OutVal at that thread unfolds through LoadTile and Slot to
     inp[c][r] (PITCH is a constant).                                                       R3
  Checkpoints. The stub's empty body: "a postcondition could not be proved on this return path"
  (related location: the ensures). The forall statement with an empty body, or with a body that
  asserts only the bounds of the four thread coordinates: "possible violation of postcondition
  of forall statement". The same equation with Flat of the recombined pieces on the left
  instead of OutIdx: the same error. The witness with tx and ty exchanged: the same error, plus
  "assertion might not hold" on the assert.
*/

// BEGIN SPEC
lemma OutCovers(inp: seq<seq<int>>, GR: int, GC: int)
  requires Shape(inp, TILE * GR, TILE * GC)
  ensures forall r, c :: 0 <= r < TILE * GC && 0 <= c < TILE * GR ==>
            (Flat(TILE * GR, r, c), inp[c][r]) in OutWrites(inp, GR, GC)
// END SPEC
{
  forall r, c | 0 <= r < TILE * GC && 0 <= c < TILE * GR
    ensures (Flat(TILE * GR, r, c), inp[c][r]) in OutWrites(inp, GR, GC)
  {
    assert OutIdx(GR, r / TILE, c / TILE, c % TILE, r % TILE) == Flat(TILE * GR, r, c);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Keep the nonlinear arithmetic out of the spec lemmas: reveal Flat only inside small helper
    lemmas of your own, and give each a monotonicity call (R1, R2, as in W1 and W2). OutCovers
    needs no reveal, only a witness thread (R4, W3).
H2. Four helpers: MulMono (a <= b, n >= 0 ==> a * n <= b * n, empty body); FlatBound (reveal,
    then MulMono at the next row); FlatLess (r < r2 ==> smaller Flat: reveal, then MulMono on
    the row difference, W2); FlatRowCol (FlatLess in each order, then reveal for equal rows).
    OutInRange calls FlatBound, OutInjective calls FlatRowCol. OutCovers: a forall statement
    whose body names block (r / TILE, c / TILE) and thread (c % TILE, r % TILE).
H3. The key lines: in FlatLess, after `reveal Flat();`, the call `MulMono(1, r2 - r, R);`. In
    FlatRowCol:
      if r < r2 { FlatLess(R, r, c, r2, c2); }
      if r2 < r { FlatLess(R, r2, c2, r, c); }
      reveal Flat();
    In the body of OutCovers' forall statement:
      assert OutIdx(GR, r / TILE, c / TILE, c % TILE, r % TILE) == Flat(TILE * GR, r, c);
*/
