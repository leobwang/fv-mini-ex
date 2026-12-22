// M282 | Game of Life step into a second buffer | 20 min | row-major index with a variable width (nonlinear_arith), guarded neighbour read, writing through &mut Vec, two-level loop invariant, assert forall over computed indices
// GOAL
//   One step of Conway's Game of Life, a cellular automaton, on a grid of h rows and w columns
//   (1 <= w, h <= 1024). A grid is one flat Vec<u8>, stored row by row: the cell in row r, column c
//   is entry r * w + c. A nonzero entry is a live cell, 0 a dead one.
//   The boundary rule: every cell outside the grid is dead. In the spec:
//     alive(g, w, h, r, c)      1 if (r, c) lies in the grid g and is live, else 0
//     nbrs(g, w, h, r, c)       how many of the 8 cells around (r, c) are live
//     life_cell(g, w, h, r, c)  the cell one step later (rule B3/S23): 1 if it has exactly 3 live
//                               neighbours, or if it is live and has exactly 2; otherwise 0
//   Implement step(cur, next, w, h): read the grid cur and write the grid one step later into next,
//   whose old entries mean nothing. This is "double buffering": an update inside one buffer would
//   count neighbours that were already updated. The types enforce it: step(&g, &mut g, w, h) is
//   rejected by Rust's borrow checker.
//   Example (w = h = 3, rows separated by /): 000/111/000 becomes 010/010/010.
//
// GUIDE
//   Entries R1–R6 and worked combinations W1–W2, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · step
  1. A helper proof fn about products, outside the spec region: the cell in row r, column c of a
     grid of h rows and w columns has its index inside the Vec. Steps 2, 5 and 6 use it.        R1
  2. A helper fn that reads one cell and returns 0 or 1, exactly `alive`: that is its `ensures`.
     Its row and column are signed, because a neighbour can be one step outside the grid; test
     all four sides before the read (R3). The index r * w + c needs step 1 (R2).            R2, R3
  3. Two loops, i over the rows and j over the columns, each with its invariant (R5):
       the limits on w and h, and cur.len()  restated from `requires`, in both loops
       i < h                                 in the inner loop
       next.len() == h * w                   in both loops: they change next                    W1
       the rows above row i are right        in both loops: the last `ensures` clause with h
                                             replaced by i                                      W2
       the first j cells of row i are right  in the inner loop                                  W2
  4. In the body: add up the 8 neighbours with step 2's helper, and compute the new cell by the
     rule in life_cell. The sum fits in a u8: the helper's `ensures` says each term is 0 or 1.
  5. Write the new cell at index i * w + j, with step 1 for this cell.                      R2, R4
  6. The write must not have changed a cell in a row above. W2 needs nothing here, because its
     width is a literal; with the variable width w it is a fact about products. Prove the "rows
     above" invariant again for the new next, one cell at a time.                           R1, R6
     Row i needs no step, and after the loops nothing more is needed.
  Checkpoints.
  - Without step 1's fact in step 2 or in step 5: "possible arithmetic underflow/overflow" on the
    index of the read or of the write (on the product, and again on the sum).
  - Without the two column tests in step 2: "precondition not satisfied" at the call of step 1's
    helper, and "possible arithmetic underflow/overflow" on the index of the read. (As a plain index,
    column -1 is the last cell of the row above.)
  - Without the `ensures` of step 2's helper: "possible arithmetic underflow/overflow" on the sum of
    the neighbours.
  - Without next.len() in the inner loop: "precondition not satisfied" at the write, and "invariant
    not satisfied at end of loop body" twice.
  - Without "the first j cells of row i": "invariant not satisfied at end of loop body" on the outer
    "rows above" invariant.
  - With a wrong rule (survival with 2 forgotten, or the cell counted as its own neighbour):
    "invariant not satisfied at end of loop body" on the row-i invariant.
  - Without step 6: "invariant not satisfied at end of loop body" on the inner "rows above"
    invariant.
  (Try a checkpoint on a copy of this file: tools/check-file <copy>.)
*/
// BEGIN SPEC
// 1 if the cell in row r, column c lies in the grid and is live, else 0.
spec fn alive(g: Seq<u8>, w: int, h: int, r: int, c: int) -> int {
    if 0 <= r < h && 0 <= c < w && g[r * w + c] != 0 { 1 } else { 0 }
}

// The number of live cells among the 8 around (r, c).
spec fn nbrs(g: Seq<u8>, w: int, h: int, r: int, c: int) -> int {
    alive(g, w, h, r - 1, c - 1) + alive(g, w, h, r - 1, c) + alive(g, w, h, r - 1, c + 1)
        + alive(g, w, h, r, c - 1) + alive(g, w, h, r, c + 1)
        + alive(g, w, h, r + 1, c - 1) + alive(g, w, h, r + 1, c) + alive(g, w, h, r + 1, c + 1)
}

// The cell (r, c) one step later: born with 3 live neighbours, survives with 2 or 3.
spec fn life_cell(g: Seq<u8>, w: int, h: int, r: int, c: int) -> u8 {
    let n = nbrs(g, w, h, r, c);
    if n == 3 || (alive(g, w, h, r, c) == 1 && n == 2) { 1 } else { 0 }
}

fn step(cur: &Vec<u8>, next: &mut Vec<u8>, w: usize, h: usize)
    requires
        1 <= w <= 1024,
        1 <= h <= 1024,
        cur.len() == h * w,
        old(next).len() == h * w,
    ensures
        final(next).len() == h * w,
        forall|r: int, c: int| 0 <= r < h && 0 <= c < w ==>
            #[trigger] final(next)[r * w + c] == life_cell(cur@, w as int, h as int, r, c),
// END SPEC
{
    for i in 0..h
        invariant
            w <= 1024,
            h <= 1024,
            cur.len() == h * w,
            next.len() == h * w,
            forall|r: int, c: int| 0 <= r < i && 0 <= c < w ==>
                #[trigger] next[r * w + c] == life_cell(cur@, w as int, h as int, r, c),
    {
        for j in 0..w
            invariant
                i < h,
                w <= 1024,
                h <= 1024,
                cur.len() == h * w,
                next.len() == h * w,
                forall|r: int, c: int| 0 <= r < i && 0 <= c < w ==>
                    #[trigger] next[r * w + c] == life_cell(cur@, w as int, h as int, r, c),
                forall|c: int| 0 <= c < j ==>
                    #[trigger] next[i * w + c] == life_cell(cur@, w as int, h as int, i as int, c),
        {
            let r = i as i64;
            let c = j as i64;
            let n = cell(cur, w, h, r - 1, c - 1) + cell(cur, w, h, r - 1, c) + cell(cur, w, h, r - 1, c + 1)
                + cell(cur, w, h, r, c - 1) + cell(cur, w, h, r, c + 1)
                + cell(cur, w, h, r + 1, c - 1) + cell(cur, w, h, r + 1, c) + cell(cur, w, h, r + 1, c + 1);
            let new = if n == 3 || (cell(cur, w, h, r, c) == 1 && n == 2) { 1 } else { 0 };
            proof { lemma_index(w as int, h as int, i as int, j as int); }
            next.set(i * w + j, new);
            assert forall|r: int, c: int| 0 <= r < i && 0 <= c < w implies
                #[trigger] next[r * w + c] == life_cell(cur@, w as int, h as int, r, c) by {
                // WHY: the rows above row i are a grid of i rows, so their indices are below i * w:
                // the write at i * w + j did not touch them.
                lemma_index(w as int, i as int, r, c);
            }
        }
    }
}

// The cell (r, c) of an h x w grid stored row by row has its index inside the Vec.
proof fn lemma_index(w: int, h: int, r: int, c: int)
    requires
        0 <= r < h,
        0 <= c < w,
    ensures
        0 <= r * w + c < h * w,
{
    // WHY: Verus does not multiply bounds: r < h alone does not give r * w < h * w.
    assert(0 <= r * w + c < h * w) by (nonlinear_arith) requires 0 <= r < h, 0 <= c < w;
}

// `alive` as exec code. r and c are signed: a neighbour may lie one step outside the grid.
fn cell(g: &Vec<u8>, w: usize, h: usize, r: i64, c: i64) -> (a: u8)
    requires
        w <= 1024,
        h <= 1024,
        g.len() == h * w,
    ensures
        a == alive(g@, w as int, h as int, r as int, c as int),
{
    if 0 <= r && r < h as i64 && 0 <= c && c < w as i64 {
        proof { lemma_index(w as int, h as int, r as int, c as int); }
        if g[r as usize * w + c as usize] != 0 { 1 } else { 0 }
    } else {
        0
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. W1 writes from one buffer into another, and W2 fills a table with two loops. step is both, with
    three additions: the reads can leave the grid on four sides (R3), the index bound is a fact about
    products (R1, R2), and after each write you must show that the rows above are unchanged (R6).
H2. Helpers: a proof fn for "r < h and c < w put r * w + c below h * w" (R1), and an exec fn that
    returns `alive` for i64 coordinates (R3). The invariants are W2's with w for 7. After the write,
    `assert forall` the "rows above" invariant for the new next (R6). Its body needs r * w + c to be
    below i * w + j. The rows above row i are themselves a grid, of i rows: the same proof fn helps.
H3. proof fn lemma_index(w: int, h: int, r: int, c: int)
        requires 0 <= r < h, 0 <= c < w,  ensures 0 <= r * w + c < h * w
        body: assert(…the ensures…) by (nonlinear_arith) requires 0 <= r < h, 0 <= c < w;
    fn cell(g: &Vec<u8>, w: usize, h: usize, r: i64, c: i64) -> (a: u8)
        requires w <= 1024, h <= 1024, g.len() == h * w,
        ensures a == alive(g@, w as int, h as int, r as int, c as int)
    row i:  forall|c: int| 0 <= c < j ==>
                #[trigger] next[i * w + c] == life_cell(cur@, w as int, h as int, i as int, c)
    after the write:  assert forall|r: int, c: int| 0 <= r < i && 0 <= c < w implies
                #[trigger] next[r * w + c] == life_cell(cur@, w as int, h as int, r, c) by {
                lemma_index(w as int, i as int, r, c); }
*/
