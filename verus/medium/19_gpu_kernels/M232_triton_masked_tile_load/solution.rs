// M232 | Masked 2D tile load stays in bounds | 10-15 min | Triton masked 2D load, row-major index with a variable stride, by (nonlinear_arith) index bound, && mask before the index, nested for loops with two-level invariants, #[trigger] on a flat index
// GOAL
//   Model: the A-tile load of Triton's matmul tutorial, tl.load(a_ptrs, mask=..., other=0), for
//   one BLOCK_M x BLOCK_K = 4 x 4 tile, with i32 values. a is an m x k matrix (m rows, k columns)
//   stored row-major in one Vec: element (r, c), row r and column c, sits at a[r * k + c], and
//   a.len() == m * k. The tile's top-left corner is matrix position (row0, col0). Tile element
//   (i, j), for 0 <= i, j < 4, is matrix element (row0 + i, col0 + j) when the mask
//   row0 + i < m && col0 + j < k holds, and the fill value 0 when it does not: the tile may hang
//   over the bottom or the right edge. masked_at(a, m, k, r, c) is that value for position
//   (r, c). (The tutorial wraps rows with % M and masks only K; here both are masks, the
//   bounds-checked form.) Implement load_tile: return the 16 tile elements in row-major order,
//   element (i, j) at t[i * 4 + j]. A masked-off position's flat index may lie past the end of
//   a: no read may go out of bounds and no exec index computation may overflow usize.
//
// GUIDE
//   Entries R1–R4 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
// MODELS: Triton tutorial 03-matrix-multiplication: one lane of the A-tile load tl.load(a_ptrs, mask=offs_k[None, :] < K - k * BLOCK_SIZE_K, other=0.0), with stride_am = K and stride_ak = 1, and the row wrap offs_am % M replaced by a row mask, giving the 2D mask (rows < M) & (cols < K) that the tutorial's C store uses
pub open spec fn masked_at(a: Seq<i32>, m: int, k: int, r: int, c: int) -> i32 {
    if r < m && c < k { a[r * k + c] } else { 0 }
}
// END SPEC

/* SKELETON · load_tile
  The tile is 16 pushes in row-major order: element (i, j) lands at t[i * 4 + j], since
  t.len() == i * 4 + j just before it is pushed.
  1. t = Vec::new(), then `for i in 0..4usize` around `for j in 0..4usize`, one push per pass.  R4
  2. Outer invariants: the requires the body needs (loop isolation), t.len() == i * 4, and
     "every element of the full rows ii < i is right": a forall over (ii, jj) whose right side
     is masked_at at (row0 + ii, col0 + jj). Mark its t[…] term #[trigger].                     R4
  3. Inner invariants: the outer ones again, the outer loop's range fact i < 4 (R3), the
     length t.len() == i * 4 + j, and the partial row: every element (i, jj) with jj < j.     R3 R4
  4. Body: r = row0 + i and c = col0 + j (the restated requires keep both in usize). Test the
     mask with && (R2). Under it the flat index r * k + c holds a product of two unknowns:
     bound the index by m * k with one nonlinear_arith assert (R1, W1), then push the element.
     Otherwise push 0.
  5. After the loops the outer invariants at i = 4 are the ensures: nothing more to add.
  Checkpoints.
    Without the nonlinear_arith assert: "possible arithmetic underflow/overflow" on
      `a[r * k + c]`, with ✘ `r * k < 18446744073709551616` in the tree.
    The same assert with only `requires r < m`: "assertion failed" on that assert.
    Without i < 4 in the inner invariant: "possible arithmetic underflow/overflow" on
      `let r = row0 + i;`.
    Without the partial-row invariant: "invariant not satisfied at end of loop body" on the
      outer loop's full-rows forall.
    A forall invariant without #[trigger]: "Could not automatically infer triggers for this
      quantifier", and nothing is verified.
    `let idx = r * k + c;` before the mask test: "possible arithmetic underflow/overflow" there.
  Try a checkpoint on a copy: `tools/check-file <copy>`.
*/
// BEGIN SPEC
// MODELS: Triton tutorial 03-matrix-multiplication: a = tl.load(a_ptrs, mask=..., other=0.0), for one BLOCK_SIZE_M x BLOCK_SIZE_K = 4 x 4 tile at (pid_m * BLOCK_SIZE_M, k * BLOCK_SIZE_K)
fn load_tile(a: &Vec<i32>, m: usize, k: usize, row0: usize, col0: usize) -> (t: Vec<i32>)
    requires
        a.len() == m * k,
        row0 + 4 <= usize::MAX,
        col0 + 4 <= usize::MAX,
    ensures
        t.len() == 16,
        forall|i: int, j: int| 0 <= i < 4 && 0 <= j < 4 ==>
            #[trigger] t[i * 4 + j] == masked_at(a@, m as int, k as int, row0 + i, col0 + j),
// END SPEC
{
    let mut t: Vec<i32> = Vec::new();
    for i in 0..4usize
        invariant
            a.len() == m * k,
            row0 + 4 <= usize::MAX,
            col0 + 4 <= usize::MAX,
            t.len() == i * 4,
            forall|ii: int, jj: int| 0 <= ii < i && 0 <= jj < 4 ==>
                #[trigger] t[ii * 4 + jj] == masked_at(a@, m as int, k as int, row0 + ii, col0 + jj),
    {
        for j in 0..4usize
            invariant
                a.len() == m * k,
                row0 + 4 <= usize::MAX,
                col0 + 4 <= usize::MAX,
                i < 4,
                t.len() == i * 4 + j,
                forall|ii: int, jj: int| 0 <= ii < i && 0 <= jj < 4 ==>
                    #[trigger] t[ii * 4 + jj] == masked_at(a@, m as int, k as int, row0 + ii, col0 + jj),
                forall|jj: int| 0 <= jj < j ==>
                    #[trigger] t[i * 4 + jj] == masked_at(a@, m as int, k as int, row0 + i, col0 + jj),
        {
            let r = row0 + i;
            let c = col0 + j;
            if r < m && c < k {
                // WHY: r < m alone does not give r * k < m * k: the verifier does not multiply bounds.
                assert(r * k + c < m * k) by (nonlinear_arith) requires r < m, c < k;
                t.push(a[r * k + c]);
            } else {
                t.push(0);
            }
        }
    }
    t
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Two nested loops push the tile row by row, as R4 builds its checkerboard. Each element is a
    masked read whose flat index needs a product bound: the mask in an && test (R2), the bound
    from nonlinear_arith inside it (R1, W1).
H2. Outer invariant: the three requires, t.len() == i * 4, and the full rows (R4). Inner
    invariant: the same, plus i < 4 (R3), t.len() == i * 4 + j and the partial row (R4). Body:
    if r < m && c < k { assert(r * k + c < m * k) by (nonlinear_arith) requires …; push } else
    { push 0 }.
H3. outer invariant:
        a.len() == m * k, row0 + 4 <= usize::MAX, col0 + 4 <= usize::MAX, t.len() == i * 4,
        forall|ii: int, jj: int| 0 <= ii < i && 0 <= jj < 4 ==>
            #[trigger] t[ii * 4 + jj] == masked_at(a@, m as int, k as int, row0 + ii, col0 + jj),
    inner invariant: the same with t.len() == i * 4 + j, plus i < 4 and
        forall|jj: int| 0 <= jj < j ==>
            #[trigger] t[i * 4 + jj] == masked_at(a@, m as int, k as int, row0 + i, col0 + jj),
    body:
        let r = row0 + i;
        let c = col0 + j;
        if r < m && c < k {
            assert(r * k + c < m * k) by (nonlinear_arith) requires r < m, c < k;
            t.push(a[r * k + c]);
        } else {
            t.push(0);
        }
*/
