// H133 | Shared-memory tiled GEMM kernel equals naive GEMM | 45-90 min | lemma, helper lemmas, milestones, induction, {:induction false}, opaque/reveal, clamped bound, set comprehension, forall statement, witness, masked load, data races, barrier phases, synchronous semantics, GPU kernel, CUDA, tiled GEMM
// GOAL
//   The shared-memory matrix multiplication of the CUDA Programming Guide computes C = A * B
//   for an M x K matrix A and a K x N matrix B, over int (no floats, no overflow). A Gemm g
//   holds A, B and the sizes M, K, N; Valid(g) says the shapes fit. Each block of TILE x TILE
//   = 16 x 16 threads computes one 16 x 16 tile of C: thread (tx, ty) of block (bx, bY) owns
//   C[Row(bY, ty)][Col(bx, tx)], with Row(bY, ty) = bY * 16 + ty and Col(bx, tx) = bx * 16 + tx.
//   The K dimension is walked in NumTiles(K) = ceil(K / 16) steps. In step t every thread loads
//   one element of A into the shared tile As and one element of B into Bs (LoadA and LoadB,
//   which load 0 outside the matrices, so M, K, N need not be multiples of 16), and a barrier
//   (__syncthreads: no thread of the block passes it until all have reached it) ends that
//   phase. Then every thread adds the 16 products As[ty][k] * Bs[k][tx] to its accumulator
//   (TileDot), and a second barrier ends that phase. Smem(g, bx, bY, t) is the block's shared
//   memory after the load phase of step t, Acc the accumulator after t steps, Kernel the final
//   one, and Dot(g, r, c, n) = A[r][0] * B[0][c] + ... + A[r][n - 1] * B[n - 1][c].
//   An Access is (tid, addr, write): which thread, which shared address, a write or a read. Two
//   accesses Conflict when different threads touch the same address and at least one writes,
//   and a phase (the set of all accesses between two barriers) is RaceFree when no two of its
//   accesses conflict. LoadStep() and ComputeStep() are the accesses of the two phases, listed
//   by hand from the same CUDA lines as LoadA/LoadB and TileDot.
//   Prove (1) SecondBarrierNeeded: without the barrier after the compute phase, step t's
//   compute and step t + 1's load form one phase, and it has a race (without the first
//   barrier, step t's load and compute form the same union); and (2) TiledEqualsNaive: the set
//   CStores(g) of (row, col, value) stores of the whole grid is C = A * B, that is, it holds
//   (r, c, Dot(g, r, c, K)) for every r < M and c < N, and nothing else.
//   Each phase is modeled synchronously (every thread reads the memory as it was before the
//   phase, and all writes land together at the barrier), which is sound because each phase on
//   its own is race-free (H130 proves that a race-free phase leaves the same memory in every
//   thread order as this synchronous model); the verifier proves RaceFree(LoadStep()) and
//   RaceFree(ComputeStep()) with no help, so they are not part of the exercise. Smem is opaque:
//   its body is known only after `reveal Smem();`. CUDA subset: __shared__ arrays and
//   __syncthreads only.
//
// GUIDE
//   Entries R1–R8, W1–W3: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   SecondBarrierNeeded, TiledEqualsNaive and each MILESTONE have a SKELETON: the order in which
//   those entries are used.

// BEGIN SPEC
// The race model (a GPUVerify subset): one Access per shared-memory read or write of a phase.
datatype Access = Access(tid: int, addr: int, write: bool)

predicate Conflict(a: Access, b: Access) {
  a.tid != b.tid && a.addr == b.addr && (a.write || b.write)
}

ghost predicate RaceFree(ph: set<Access>) {
  forall a, b :: a in ph && b in ph ==> !Conflict(a, b)
}

const TILE: int := 16   // TILE_WIDTH: a block is TILE x TILE threads; As and Bs are TILE x TILE

// The linear thread id of thread (tx, ty): threadIdx.y * blockDim.x + threadIdx.x.
function Tid(tx: int, ty: int): int { ty * TILE + tx }

// Shared memory holds As (row-major) at addresses 0 .. TILE * TILE - 1, then Bs after it.
function AsAt(i: int, j: int): int { i * TILE + j }               // As[i][j]
function BsAt(i: int, j: int): int { TILE * TILE + i * TILE + j }  // Bs[i][j]

// An instance: A is an M x K matrix and B a K x N matrix, as rows.
datatype Gemm = Gemm(A: seq<seq<int>>, B: seq<seq<int>>, M: int, K: int, N: int)

predicate Valid(g: Gemm) {
  g.M >= 0 && g.K >= 0 && g.N >= 0 && |g.A| == g.M && |g.B| == g.K
  && (forall i :: 0 <= i < g.M ==> |g.A[i]| == g.K)
  && (forall i :: 0 <= i < g.K ==> |g.B[i]| == g.N)
}

// Thread (tx, ty) of block (bx, bY).
predicate Thread(bx: int, bY: int, tx: int, ty: int) {
  bx >= 0 && bY >= 0 && 0 <= tx < TILE && 0 <= ty < TILE
}

// The CUDA C++ Programming Guide, "Shared Memory", MatMulKernel with BLOCK_SIZE = TILE, with
// zero-filled loads at the edges so that M, K, N need not be multiples of TILE:
//   int row = blockIdx.y * TILE + threadIdx.y;                      -> Row(bY, ty)
//   int col = blockIdx.x * TILE + threadIdx.x;                      -> Col(bx, tx)
//   for (int t = 0; t < (K + TILE - 1) / TILE; ++t) {               -> NumTiles(K) steps
//     As[ty][tx] = (row < M && t*TILE+tx < K) ? A[row][t*TILE+tx] : 0;   -> LoadA, AsAt(ty, tx)
//     Bs[ty][tx] = (t*TILE+ty < K && col < N) ? B[t*TILE+ty][col] : 0;   -> LoadB, BsAt(ty, tx)
//     __syncthreads();                                              -> Smem after the phase
//     for (int k = 0; k < TILE; ++k)
//       acc += As[ty][k] * Bs[k][tx];                               -> TileDot
//     __syncthreads();                                              -> SecondBarrierNeeded
//   }
//   if (row < M && col < N) C[row][col] = acc;                      -> CStores
function Row(bY: int, ty: int): int { bY * TILE + ty }
function Col(bx: int, tx: int): int { bx * TILE + tx }

function NumTiles(K: int): int { (K + TILE - 1) / TILE }

// The accesses of a load phase: thread (tx, ty) writes As[ty][tx] and Bs[ty][tx].
ghost function LoadStep(): set<Access> {
  (set tx, ty | 0 <= tx < TILE && 0 <= ty < TILE :: Access(Tid(tx, ty), AsAt(ty, tx), true))
  + (set tx, ty | 0 <= tx < TILE && 0 <= ty < TILE :: Access(Tid(tx, ty), BsAt(ty, tx), true))
}

// The accesses of a compute phase: thread (tx, ty) reads As[ty][k] and Bs[k][tx], every k.
ghost function ComputeStep(): set<Access> {
  (set tx, ty, k | 0 <= tx < TILE && 0 <= ty < TILE && 0 <= k < TILE
     :: Access(Tid(tx, ty), AsAt(ty, k), false))
  + (set tx, ty, k | 0 <= tx < TILE && 0 <= ty < TILE && 0 <= k < TILE
     :: Access(Tid(tx, ty), BsAt(k, tx), false))
}

// What thread (tx, ty) writes into As[ty][tx] and Bs[ty][tx] in step t.
function LoadA(g: Gemm, bY: int, t: int, tx: int, ty: int): int
  requires Valid(g) && bY >= 0 && t >= 0 && 0 <= tx < TILE && 0 <= ty < TILE
{
  if Row(bY, ty) < g.M && t * TILE + tx < g.K then g.A[Row(bY, ty)][t * TILE + tx] else 0
}

function LoadB(g: Gemm, bx: int, t: int, tx: int, ty: int): int
  requires Valid(g) && bx >= 0 && t >= 0 && 0 <= tx < TILE && 0 <= ty < TILE
{
  if t * TILE + ty < g.K && Col(bx, tx) < g.N then g.B[t * TILE + ty][Col(bx, tx)] else 0
}

// The shared memory of block (bx, bY) after the load phase of step t. Every address of As and
// Bs is written in the phase, so the memory before it does not matter. Address a of As is
// As[a / TILE][a % TILE], written by thread (a % TILE, a / TILE); the same for Bs.
opaque function Smem(g: Gemm, bx: int, bY: int, t: int): seq<int>
  requires Valid(g) && bx >= 0 && bY >= 0 && t >= 0
  ensures |Smem(g, bx, bY, t)| == 2 * TILE * TILE
{
  seq(2 * TILE * TILE, a requires 0 <= a < 2 * TILE * TILE =>
    if a < TILE * TILE then LoadA(g, bY, t, a % TILE, a / TILE)
    else LoadB(g, bx, t, (a - TILE * TILE) % TILE, (a - TILE * TILE) / TILE))
}

// Thread (tx, ty)'s sum of As[ty][k] * Bs[k][tx] over k < j, read from the shared memory sh.
function TileDot(sh: seq<int>, tx: int, ty: int, j: int): int
  requires |sh| == 2 * TILE * TILE && 0 <= tx < TILE && 0 <= ty < TILE && 0 <= j <= TILE
  decreases j
{
  if j == 0 then 0 else TileDot(sh, tx, ty, j - 1) + sh[AsAt(ty, j - 1)] * sh[BsAt(j - 1, tx)]
}

// Thread (tx, ty)'s accumulator after the first t steps, and after all of them.
function Acc(g: Gemm, bx: int, bY: int, tx: int, ty: int, t: int): int
  requires Valid(g) && Thread(bx, bY, tx, ty) && t >= 0
  decreases t
{
  if t == 0 then 0 else Acc(g, bx, bY, tx, ty, t - 1) + TileDot(Smem(g, bx, bY, t - 1), tx, ty, TILE)
}

function Kernel(g: Gemm, bx: int, bY: int, tx: int, ty: int): int
  requires Valid(g) && Thread(bx, bY, tx, ty)
{
  Acc(g, bx, bY, tx, ty, NumTiles(g.K))
}

// The stores of the whole grid, NumTiles(N) x NumTiles(M) blocks: one (row, col, value) per
// thread that passes the guard row < M && col < N.
ghost function CStores(g: Gemm): set<(int, int, int)>
  requires Valid(g)
{
  set bx, bY, tx, ty | 0 <= bx < NumTiles(g.N) && 0 <= bY < NumTiles(g.M)
                       && 0 <= tx < TILE && 0 <= ty < TILE && Row(bY, ty) < g.M && Col(bx, tx) < g.N
    :: (Row(bY, ty), Col(bx, tx), Kernel(g, bx, bY, tx, ty))
}

// The naive product: A[r][0] * B[0][c] + ... + A[r][n - 1] * B[n - 1][c].
function Dot(g: Gemm, r: int, c: int, n: int): int
  requires Valid(g) && 0 <= r < g.M && 0 <= c < g.N && 0 <= n <= g.K
  decreases n
{
  if n == 0 then 0 else Dot(g, r, c, n - 1) + g.A[r][n - 1] * g.B[n - 1][c]
}
// END SPEC

/* SKELETON · SecondBarrierNeeded
  A race needs two accesses of the union: different threads, one address, one of them a
  write. Pick them, and put each into the context as a member of its own phase.
  1. A read of step t's compute phase: some thread (tx, ty) reads a slot As[ty][k].         R1
  2. A write of step t + 1's load phase: the thread that loads that same slot. Choose k so
     that this writer is not the reader (a thread that rereads its own slot is no race).   R1
     Write each as an assert that the Access is in ComputeStep() or LoadStep(), with every
     field in its named form, exactly as the comprehension builds it: Tid(…, …) for the
     thread, AsAt(…, …) for the address. The same values as plain numbers are not found.
  No step for the rest: membership in the union, Conflict, and the negated forall follow by
  themselves (R1).
  Checkpoints (try each on a copy of this file with `tools/check-file <copy>`). The empty body
  (the stub), or either assert missing: "a postcondition could not be proved on this return
  path" (related location: the ensures). The read with its thread id and address written as
  plain integers instead of Tid(…, …) and AsAt(…, …): "assertion might not hold" on that
  assert.
*/

// BEGIN SPEC
lemma SecondBarrierNeeded()
  ensures !RaceFree(ComputeStep() + LoadStep())
// END SPEC
{
  assert Access(Tid(0, 0), AsAt(0, 1), false) in ComputeStep();
  assert Access(Tid(1, 0), AsAt(0, 1), true) in LoadStep();
}

function Min(x: int, y: int): int { if x < y then x else y }

// MILESTONE (optional: change or delete)
/* SKELETON · ReadShared (milestone)
  After the barrier, thread (tx, ty) reads As[ty][k] and Bs[k][tx]: slots that OTHER threads
  wrote. As[ty][k] was written by thread (k, ty), Bs[k][tx] by thread (tx, k). The statement
  names those writers through LoadA and LoadB.
  1. Make Smem's body known in this lemma. Nothing else: decoding the address AsAt(ty, k)
     into row ty and column k (a / TILE and a % TILE) is division by a constant, and needs
     no step.                                                                         R2, R3
  Checkpoint. The empty body: "a postcondition could not be proved on this return path" on
  each of the two ensures.
*/
lemma ReadShared(g: Gemm, bx: int, bY: int, tx: int, ty: int, t: int, k: int)
  requires Valid(g) && Thread(bx, bY, tx, ty) && t >= 0 && 0 <= k < TILE
  ensures Smem(g, bx, bY, t)[AsAt(ty, k)] == LoadA(g, bY, t, k, ty)
  ensures Smem(g, bx, bY, t)[BsAt(k, tx)] == LoadB(g, bx, t, tx, k)
{
  reveal Smem();
}

// MILESTONE (optional: change or delete)
/* SKELETON · TileStep (milestone)
  One step of the K-loop, for its first j products: they are the naive dot product from the
  clamped start of the tile to its clamped end. The clamp Min(…, K) lets one statement cover
  full tiles, the zero-filled tail tile, and tiles past the end.                           R5
  1. {:induction false} and decreases j: when j > 0, the induction hypothesis is a
     recursive call that you write.                                                        R4
  2. Smem is opaque, so the two slots TileDot reads for its last product are unknown
     numbers: one ReadShared call, at the right k, puts them in the context.               R6
  No step for the rest: that LoadA and LoadB are A's and B's elements inside the matrix and 0
  past K, and that the clamped end moves by one or stays, follow by themselves (R5). W1 is
  this lemma on the guide's objects.                                                       W1
  Checkpoints. Without the recursive call, or without the ReadShared call: "a postcondition
  could not be proved on this return path" on the `if j > 0` path (related location: the
  ensures). `reveal Smem();` in place of the ReadShared call: the same error.
*/
lemma {:induction false} TileStep(g: Gemm, bx: int, bY: int, tx: int, ty: int, t: int, j: int)
  requires Valid(g) && Thread(bx, bY, tx, ty) && t >= 0 && 0 <= j <= TILE
  requires Row(bY, ty) < g.M && Col(bx, tx) < g.N
  ensures TileDot(Smem(g, bx, bY, t), tx, ty, j)
          == Dot(g, Row(bY, ty), Col(bx, tx), Min(t * TILE + j, g.K))
             - Dot(g, Row(bY, ty), Col(bx, tx), Min(t * TILE, g.K))
  decreases j
{
  if j > 0 {
    TileStep(g, bx, bY, tx, ty, t, j - 1);
    // WHY: Smem is opaque, so the slots As[ty][j - 1] and Bs[j - 1][tx] that TileDot reads
    // are unknown numbers until this call names their writers.
    ReadShared(g, bx, bY, tx, ty, t, j - 1);
  }
}

// MILESTONE (optional: change or delete)
/* SKELETON · AccPrefix (milestone)
  The first t steps: the accumulator is the naive dot product up to the clamped end of t
  tiles.
  1. {:induction false} and decreases t: when t > 0, the recursive call, and TileStep for
     the last of the t steps, with all of its products.                                R4, W2
  Checkpoint. Without either call: "a postcondition could not be proved on this return
  path" on the `if t > 0` path.
*/
lemma {:induction false} AccPrefix(g: Gemm, bx: int, bY: int, tx: int, ty: int, t: int)
  requires Valid(g) && Thread(bx, bY, tx, ty) && t >= 0
  requires Row(bY, ty) < g.M && Col(bx, tx) < g.N
  ensures Acc(g, bx, bY, tx, ty, t) == Dot(g, Row(bY, ty), Col(bx, tx), Min(t * TILE, g.K))
  decreases t
{
  if t > 0 {
    AccPrefix(g, bx, bY, tx, ty, t - 1);
    TileStep(g, bx, bY, tx, ty, t - 1, TILE);
  }
}

// MILESTONE (optional: change or delete)
/* SKELETON · ThreadResult (milestone)
  One thread's final accumulator is its element of A * B.
  1. AccPrefix after every step of the K-loop. That the clamp then gives K needs no
     step (R7).                                                                         R7, W3
  Checkpoint. The empty body: "a postcondition could not be proved on this return path".
*/
lemma ThreadResult(g: Gemm, bx: int, bY: int, tx: int, ty: int)
  requires Valid(g) && Thread(bx, bY, tx, ty)
  requires Row(bY, ty) < g.M && Col(bx, tx) < g.N
  ensures Kernel(g, bx, bY, tx, ty) == Dot(g, Row(bY, ty), Col(bx, tx), g.K)
{
  AccPrefix(g, bx, bY, tx, ty, NumTiles(g.K));
}

/* SKELETON · TiledEqualsNaive
  1. Every element is stored (first ensures): a forall statement over r < M and c < N. Its
     body names the block and the thread that store (r, c), by inverting Row and Col (R3),
     with ONE call: ThreadResult at that thread. Its ensures mentions Row(…), Col(…) and
     Kernel(g, …) at the witness, which is the comprehension's term, and it gives the value. R8
     That this thread is in the grid and stores (r, c) needs no step.                    R3, R7
  2. Nothing else is stored (second ensures): no step. Two stores with the same row and
     column come from the same thread (linear arithmetic, TILE is a constant), so once the
     first ensures is known the second follows by itself.                                     R8
  Checkpoints. The empty body (the stub): "a postcondition could not be proved on this
  return path" (related location: the first ensures; the second is not reported, as it
  follows from the first). The forall statement with an empty body, or with only an assert
  that the witness's Row and Col are r and c, or with only an assert that the witness's own
  store (Row(…), Col(…), Kernel(g, …)) is in CStores(g), in place of the call: "possible
  violation of postcondition of forall statement" (the value is unknown without
  ThreadResult). An assert of the goal itself, `(r, c, Dot(g, r, c, g.K)) in CStores(g)`,
  fails earlier: "assertion might not hold" on that assert.
*/

// BEGIN SPEC
lemma TiledEqualsNaive(g: Gemm)
  requires Valid(g)
  ensures forall r, c :: 0 <= r < g.M && 0 <= c < g.N ==> (r, c, Dot(g, r, c, g.K)) in CStores(g)
  ensures forall r, c, v :: (r, c, v) in CStores(g) ==> 0 <= r < g.M && 0 <= c < g.N && v == Dot(g, r, c, g.K)
// END SPEC
{
  forall r, c | 0 <= r < g.M && 0 <= c < g.N
    ensures (r, c, Dot(g, r, c, g.K)) in CStores(g)
  {
    ThreadResult(g, c / TILE, r / TILE, c % TILE, r % TILE);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Two separate parts. The race is a witness: one read of the compute phase and one write of
    the load phase at the same address (R1). The equality is the 1-D tiled K-loop argument
    moved into shared memory: read the slots through their writers (ReadShared, R2), then the
    two clamped inductions TileStep and AccPrefix (W1, W2), then ThreadResult (W3), then one
    forall statement over the elements of C (R8).
H2. ReadShared is `reveal Smem();`. TileStep: the recursive call at j - 1 and ReadShared at
    k = j - 1 (R6). AccPrefix: the recursive call and TileStep at (t - 1, TILE).
    ThreadResult: AccPrefix at NumTiles(K). TiledEqualsNaive: a forall statement over (r, c)
    whose body calls ThreadResult at the thread that stores (r, c).
H3. SecondBarrierNeeded:
      assert Access(Tid(0, 0), AsAt(0, 1), false) in ComputeStep();
      assert Access(Tid(1, 0), AsAt(0, 1), true) in LoadStep();
    TiledEqualsNaive:
      forall r, c | 0 <= r < g.M && 0 <= c < g.N ensures (r, c, Dot(g, r, c, g.K)) in CStores(g)
      { ThreadResult(g, c / TILE, r / TILE, c % TILE, r % TILE); }
*/
