// M232 | Tiled K-loop with zero-padded tail equals the naive dot product | 12-18 min | lemma, helper lemmas, induction, {:induction false}, clamped bound, seq comprehension, masked load, ceil-div, GPU kernel, Triton, tiled K-loop
// GOAL
//   A Triton kernel is launched as a grid of programs (instances of the kernel). In Triton's
//   matmul tutorial each program computes one tile of the output; each element of that tile is
//   a dot product of length K = |a|, which the program accumulates by loading a and b in tiles
//   of TILE = 16 elements (the tutorial's BLOCK_SIZE_K). When K is not a multiple of 16 the
//   last tile is ragged, and the masked load fills its missing slots with 0. Dot(a, b, n) is
//   the naive sum a[0] * b[0] + ... + a[n - 1] * b[n - 1]. LoadTile(a, t) is tile t of a:
//   slot k (0 <= k < TILE) holds a[t * TILE + k] when that index is below |a|, and 0
//   otherwise. Acc(a, b, t) is the accumulator after t loop iterations, each adding the 16
//   products of one pair of tiles, and Kernel(a, b) runs NumTiles(|a|) = ceil(|a| / TILE)
//   iterations (Triton's tl.cdiv, ceiling division). Prove Kernel(a, b) == Dot(a, b, |a|)
//   for all a, b with |a| == |b|, of ANY length.
//   Triton subset: tl.load with mask and other=0, tl.dot, and the loop over
//   tl.cdiv(K, BLOCK_SIZE_K). Unlike this topic's shared-memory problems, there is no barrier
//   phase whose threads must all read memory as it was before the phase (the synchronous-
//   semantics model): the loop is one program's own sequential work in registers. Values are
//   int (exact, no floats, no overflow).
//
// GUIDE
//   Entries R1–R5, W1–W3: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
const TILE: int := 16   // BLOCK_SIZE_K: the K-elements one loop iteration loads

// The naive dot product of the first n elements.
function Dot(a: seq<int>, b: seq<int>, n: int): int
  requires |a| == |b| && 0 <= n <= |a|
  decreases n
{
  if n == 0 then 0 else Dot(a, b, n - 1) + a[n - 1] * b[n - 1]
}

// Triton tutorial 03-matrix-multiplication.py, matmul_kernel's K-loop, for one output element
// (a is a row of A, b a column of B, K = |a|; Triton's loop variable k is t here):
//   offs_k = tl.arange(0, BLOCK_SIZE_K)                                 -> slot k of a tile
//   for k in range(0, tl.cdiv(K, BLOCK_SIZE_K)):                        -> NumTiles(K) iterations
//     a = tl.load(a_ptrs, mask=offs_k < K - k * BLOCK_SIZE_K, other=0)  -> LoadTile(a, t)
//     b = tl.load(b_ptrs, mask=offs_k < K - k * BLOCK_SIZE_K, other=0)  -> LoadTile(b, t)
//     accumulator += tl.dot(a, b)                                       -> Acc(a, b, t + 1)
//     a_ptrs += BLOCK_SIZE_K * stride_ak                                -> tile t is at t * TILE
function NumTiles(K: int): int { (K + TILE - 1) / TILE }

function LoadTile(a: seq<int>, t: int): seq<int>
  requires t >= 0
{
  seq(TILE, k requires 0 <= k < TILE => if k < |a| - t * TILE then a[t * TILE + k] else 0)
}

// The accumulator after the first t iterations.
function Acc(a: seq<int>, b: seq<int>, t: int): int
  requires |a| == |b| && t >= 0
  decreases t
{
  if t == 0 then 0 else Acc(a, b, t - 1) + Dot(LoadTile(a, t - 1), LoadTile(b, t - 1), TILE)
}

function Kernel(a: seq<int>, b: seq<int>): int
  requires |a| == |b|
{
  Acc(a, b, NumTiles(|a|))
}
// END SPEC

function Min(x: int, y: int): int { if x < y then x else y }

// WHY: the clamp Min(i, |a|) keeps every Dot argument in 0 .. |a|. With t * TILE + j instead,
// the statement is not even well-formed for the padded tail tile or for tiles past the end.
lemma {:induction false} TileStep(a: seq<int>, b: seq<int>, t: int, j: int)
  requires |a| == |b| && t >= 0 && 0 <= j <= TILE
  ensures Dot(LoadTile(a, t), LoadTile(b, t), j)
          == Dot(a, b, Min(t * TILE + j, |a|)) - Dot(a, b, Min(t * TILE, |a|))
  decreases j
{
  if j > 0 {
    TileStep(a, b, t, j - 1);
  }
}

lemma {:induction false} Tiles(a: seq<int>, b: seq<int>, t: int)
  requires |a| == |b| && t >= 0
  ensures Acc(a, b, t) == Dot(a, b, Min(t * TILE, |a|))
  decreases t
{
  if t > 0 {
    Tiles(a, b, t - 1);
    TileStep(a, b, t - 1, TILE);
  }
}

/* SKELETON · KLoop
  KLoop is about the whole loop, so it has no smaller instance to induct on. Prove two
  generalized facts as helper lemmas of your own (outside the spec regions), and clamp every
  index that may pass the end of a: define Min(x, y) and write Min(i, |a|) for i. The clamp
  is what lets ONE statement cover full tiles, the zero-padded tail tile, and tiles past the
  end. Without it Dot's requires 0 <= n <= |a| fails.                                    R2
  1. Inner helper, one tile, for 0 <= j <= TILE: the first j products of tile t equal the
     naive dot product up to the clamped end of those j slots, minus the naive dot product up
     to the clamped start of the tile. {:induction false}, decreases j, and the recursive
     call at j - 1 when j > 0. No step for the rest: Dafny knows by itself that slot j - 1 is
     a's element or 0 (R1) and that the clamped end moves by one or stays (R2). W1 is the
     full-tile version, which needs no clamp.                                     R1, R2, R3, W1
  2. Outer helper, the first t iterations: Acc(a, b, t) is the naive dot product up to the
     clamped bound of t tiles. {:induction false}, decreases t: when t > 0, the recursive call
     at t - 1 and step 1 at tile t - 1 with j = TILE.                                R3, R4, W2
  3. In KLoop: step 2 at t = NumTiles(|a|). No step for the rest: Dafny knows by itself that
     NumTiles(|a|) * TILE >= |a|, so the clamp gives |a| (R5).                          R5, W3
  Checkpoints (try each on a copy of this file with `tools/check-file <copy>`). The empty body
  (the stub): "a postcondition could not be proved on this return path" (related location:
  KLoop's ensures). Step 1 without the recursive call: the same error on the `if j > 0` path,
  related location your helper's ensures. Step 2 without either call: the same error on step
  2's `if t > 0` path. Step 2 with t * TILE in place of the clamp: "function precondition
  could not be proved" on your ensures (related location: Dot's requires), then postcondition
  errors on step 2 and on KLoop that follow from it. Step 1 with W1's full-tile requires
  (t + 1) * TILE <= |a| in place of the clamps: "a precondition for this call could not be
  proved" on step 2's call at j = TILE, since the last tile may be partial. Step 2 with the
  requires t * TILE <= |a| and t * TILE in place of the clamp: the same error on KLoop's call.
  Without {:induction false}, Dafny's automatic induction proves both helpers by itself
  (step 2 still calls step 1); with it, as in the guide, every hypothesis is a call you see.
*/

// BEGIN SPEC
lemma KLoop(a: seq<int>, b: seq<int>)
  requires |a| == |b|
  ensures Kernel(a, b) == Dot(a, b, |a|)
// END SPEC
{
  Tiles(a, b, NumTiles(|a|));
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. KLoop has no smaller instance. Generalize twice: to every prefix j of one tile, and to
    every iteration count t, with each bound clamped to |a| (R2). KLoop is the second fact at
    t = NumTiles(|a|) (R5, W3).
H2. Two helpers with {:induction false}: the inner one by induction on j (W1 with the bounds
    clamped), the outer one by induction on t, calling the inner one at j = TILE (W2).
H3. With Min(x, y) = if x < y then x else y, the two statements:
      ensures Dot(LoadTile(a, t), LoadTile(b, t), j)
              == Dot(a, b, Min(t * TILE + j, |a|)) - Dot(a, b, Min(t * TILE, |a|))
      ensures Acc(a, b, t) == Dot(a, b, Min(t * TILE, |a|))
    and, if the second is Tiles(a, b, t), the body of KLoop:  Tiles(a, b, NumTiles(|a|));
*/
