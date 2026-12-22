// H148 | Integral image: O(1) costmap footprint check | 1-2 h | 2-D recursive sums, inductions that cut a range, nested build loop with a ghost snapshot, flat-index products, u32 subtraction order
// GOAL
//   Model: the footprint check of ROS 2 costmap_2d (does the robot, at this pose, cover only free
//   cells?), made O(1) per query with an integral image (a summed-area table, OpenCV's `integral`).
//   The costmap g has w columns and h rows (each <= 4096) of u8 costs, stored row by row: the cost
//   of column x, row y is cell(g, w, x, y) = g[y * w + x]. Cost 0 is costmap_2d's FREE_SPACE. A
//   footprint is a rectangle of cells: columns x0..x1 and rows y0..y1, upper ends excluded.
//     rect(g, w, x0, y0, x1, y1)   the sum of the costs in that rectangle
//     pre(g, w, x, y)              the same for the corner rectangle, columns 0..x and rows 0..y
//   The integral image s stores pre(g, w, x, y) at s[y * (w + 1) + x], for 0 <= x <= w and
//   0 <= y <= h. So it has one more row and one more column than g; row 0 and column 0 are zero.
//   Write and verify:
//     build            the integral image of g
//     rect_sum         the sum of any rectangle, from four entries of s
//     footprint_free   true exactly when every cell of the rectangle has cost 0
//   The two queries get g only as a ghost value, so they have to work from s.
//   Example with w = 3, h = 2:    g = 1 2 3      s = 0  0  0  0
//                                     4 5 6          0  1  3  6
//                                                    0  5 12 21
//   Columns 1..3 of row 1 (x0 = 1, y0 = 1, x1 = 3, y1 = 2) sum to 5 + 6 = 11, which comes from the
//   four entries 21, 6, 5 and 1.
//   The largest possible sum is 255 * 4096 * 4096 = 4_278_190_080, just below 2^32: u32 is enough,
//   but only if no intermediate value is larger or negative.
//   Left out: rotated footprints (this is their bounding rectangle), the different meanings of the
//   nonzero costs, and updates of g. In costmap_2d, 254 is an obstacle, 1..253 are inflated costs
//   around one, and 255 is an unknown cell (NO_INFORMATION). Here every nonzero cost counts as not
//   free, so the check is stricter than "covers no obstacle". That rect_sum takes constant time is
//   the point of the algorithm, but the contracts do not check it.
//
// GUIDE
//   Entries R1–R8: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below has a SKELETON: the order in which those entries are used. The SKELETONs
//   also plan the five milestones, which hold the inductions.
use vstd::prelude::*;

verus! {

/* SKELETON · build
  Two milestones come first.
  A. lemma_index: one assert of the whole `ensures`, with the `requires` handed to it.        R1
  B. lemma_rect_bound: a sum of sums.
     1. Your own helper first: the same two-sided bound for one row_sum, by induction.        R3
     2. Then the rows: the lemma itself with one row less, the helper for the row that is
        added, and the equation between the two products.                                W1, R2
  C. build itself.
     1. Row 0 of s: w + 1 zeros, pushed by a loop.
     2. for y in 0..h. Invariants: `grid` restated; s.len() == … (how many rows are done, times
        w + 1); the finished rows are right, a forall of the shape that `integral` has, with
        the same trigger.                                                                 W2, R4
        At y = 0 the length invariant contains a product with the constant 0 + 1. In a finished
        file the solver usually sees through it. While other holes are open it may not, and then
        you get "invariant not satisfied before loop" on s.len() == …. Which open holes cause
        that is not predictable (removing a comment changed it), so assert the product.      W2
     3. Start row y + 1: take a snapshot of s (R5), then push the entry of column 0. That entry is
        a sum of y + 1 empty rows. It is 0, but only an induction shows it: a lemma you already
        have gives it at the right arguments.
     4. for x in 0..w, with a running total `row: u32`. Invariants: what step 5 needs of the outer
        ones, restated, about the snapshot; R5's three (length, old entries kept, the row in
        progress); and one that says what `row` is the sum of.                               R5
     5. Body. The new entry is the entry above it plus the running total, once the new cell is in
        the total. In this order: read the entry above and say which `pre` it is (R4), add the
        cell to `row`, push the sum. Before that, in a proof block: both indices are in range
        (R1, twice, with different row lengths), and the entry that will be pushed fits in u32
        (lemma_rect_bound there, plus a literal bound on that rectangle's area).
     6. After the inner loop: one row more is w + 1 entries more (R2), and an `assert forall`
        joins the finished rows and the new one.                                             W2
  Checkpoints, each with only that step missing.
    Step 3's lemma: "invariant not satisfied before loop" on the row-in-progress invariant.
    Step 5's fact that the new entry fits: "possible arithmetic underflow/overflow" twice, on
    `row + …` and on the push.
    Step 4's invariant about `row`, or step 5's "which pre" assert: three things fail. They are
    those two overflows, and "invariant not satisfied at end of loop body" on the row in progress.
    Verus lists only two of the three, plus the note "not all errors may have been reported".
    Which two depends on details such as names and the order of the functions in the file.
    Step 4's "old entries kept": "assertion failed" on step 5's assert and in step 6's
    `assert forall`.
    Step 6's product: "invariant not satisfied at end of loop body" on s.len() == ….
    The textbook rule `above + left - diagonal + cell` in place of step 5: "possible arithmetic
    underflow/overflow", with ✘ on `above + left < 4294967296`.
  (Try a checkpoint on a copy of this file: tools/check-file <copy>.)
*/
// BEGIN SPEC
spec fn grid(g: Seq<u8>, w: int, h: int) -> bool {
    0 <= w <= 4096 && 0 <= h <= 4096 && g.len() == h * w
}

spec fn cell(g: Seq<u8>, w: int, x: int, y: int) -> int {
    g[y * w + x] as int
}

// Row y, columns x0..x1.
spec fn row_sum(g: Seq<u8>, w: int, x0: int, x1: int, y: int) -> int
    decreases x1 - x0,
{
    if x1 <= x0 { 0 } else { row_sum(g, w, x0, x1 - 1, y) + cell(g, w, x1 - 1, y) }
}

spec fn rect(g: Seq<u8>, w: int, x0: int, y0: int, x1: int, y1: int) -> int
    decreases y1 - y0,
{
    if y1 <= y0 { 0 } else { rect(g, w, x0, y0, x1, y1 - 1) + row_sum(g, w, x0, x1, y1 - 1) }
}

spec fn pre(g: Seq<u8>, w: int, x: int, y: int) -> int {
    rect(g, w, 0, 0, x, y)
}

spec fn integral(s: Seq<u32>, g: Seq<u8>, w: int, h: int) -> bool {
    &&& s.len() == (h + 1) * (w + 1)
    &&& forall|x: int, y: int| 0 <= x <= w && 0 <= y <= h ==>
            s[y * (w + 1) + x] == #[trigger] pre(g, w, x, y)
}

fn build(g: &Vec<u8>, w: usize, h: usize) -> (s: Vec<u32>)
    requires grid(g@, w as int, h as int),
    ensures integral(s@, g@, w as int, h as int),
// END SPEC
{
    let mut s: Vec<u32> = Vec::new();
    for x in 0..w + 1
        invariant
            s.len() == x,
            forall|i: int| 0 <= i < x ==> s[i] == 0,
    {
        s.push(0);
    }
    // WHY: the length invariant at y = 0. Verus usually sees this alone, but not reliably.
    assert((0 + 1) * (w + 1) == w + 1) by (nonlinear_arith);
    for y in 0..h
        invariant
            grid(g@, w as int, h as int),
            s.len() == (y + 1) * (w + 1),
            forall|i: int, j: int| 0 <= i <= w && 0 <= j <= y ==>
                s[j * (w + 1) + i] == #[trigger] pre(g@, w as int, i, j),
    {
        let ghost done = s@;
        // WHY: "y + 1 empty rows sum to 0" needs induction; the bound 255 * (0 * (y + 1)) gives it.
        proof { lemma_rect_bound(g@, w as int, 0, 0, 0, y + 1); }
        s.push(0);
        let mut row: u32 = 0;
        for x in 0..w
            invariant
                grid(g@, w as int, h as int),
                y < h,
                done.len() == (y + 1) * (w + 1),
                forall|i: int, j: int| 0 <= i <= w && 0 <= j <= y ==>
                    done[j * (w + 1) + i] == #[trigger] pre(g@, w as int, i, j),
                s.len() == done.len() + x + 1,
                forall|k: int| 0 <= k < done.len() ==> s[k] == done[k],
                forall|i: int| 0 <= i <= x ==>
                    s[done.len() + i] == #[trigger] pre(g@, w as int, i, y + 1),
                row == row_sum(g@, w as int, 0, x as int, y as int),
        {
            proof {
                lemma_index(w as int, h as int, x as int, y as int);
                lemma_index(w + 1, y + 1, x + 1, y as int);
                lemma_rect_bound(g@, w as int, 0, 0, x + 1, y + 1);
                assert((x + 1) * (y + 1) <= 4096 * 4096) by (nonlinear_arith)
                    requires 0 <= x < 4096, 0 <= y < 4096;
            }
            let above = s[y * (w + 1) + (x + 1)];
            assert(above == pre(g@, w as int, x + 1, y as int));
            row = row + g[y * w + x] as u32;
            s.push(above + row);
        }
        proof {
            assert((y + 2) * (w + 1) == (y + 1) * (w + 1) + (w + 1)) by (nonlinear_arith);
            assert forall|i: int, j: int| 0 <= i <= w && 0 <= j <= y + 1 implies
                s[j * (w + 1) + i] == #[trigger] pre(g@, w as int, i, j) by {
                if j <= y {
                    lemma_index(w + 1, y + 1, i, j);
                }
            }
        }
    }
    s
}

// MILESTONE (optional: change or delete)
// The flat index of column x, row y in a table with n columns and m rows is in range and small.
proof fn lemma_index(n: int, m: int, x: int, y: int)
    requires 0 <= x < n <= 4097, 0 <= y < m <= 4097,
    ensures 0 <= y * n, y * n + x < m * n <= 4097 * 4097,
{
    assert(0 <= y * n && y * n + x < m * n && m * n <= 4097 * 4097) by (nonlinear_arith)
        requires 0 <= x < n <= 4097, 0 <= y < m <= 4097;
}

// MILESTONE (optional: change or delete)
// Every rectangle sum is non-negative and at most 255 per cell.
proof fn lemma_rect_bound(g: Seq<u8>, w: int, x0: int, y0: int, x1: int, y1: int)
    requires x0 <= x1, y0 <= y1,
    ensures 0 <= rect(g, w, x0, y0, x1, y1) <= 255 * ((x1 - x0) * (y1 - y0)),
    decreases y1 - y0,
{
    if y0 < y1 {
        lemma_rect_bound(g, w, x0, y0, x1, y1 - 1);
        lemma_row_bound(g, w, x0, x1, y1 - 1);
        assert((x1 - x0) * (y1 - y0) == (x1 - x0) * (y1 - 1 - y0) + (x1 - x0)) by (nonlinear_arith);
    }
}

proof fn lemma_row_bound(g: Seq<u8>, w: int, x0: int, x1: int, y: int)
    requires x0 <= x1,
    ensures 0 <= row_sum(g, w, x0, x1, y) <= 255 * (x1 - x0),
    decreases x1 - x0,
{
    if x0 < x1 {
        lemma_row_bound(g, w, x0, x1 - 1, y);
    }
}

/* SKELETON · rect_sum
  A. lemma_split_rows: induction with the cut m fixed. `rect` peels its last row.             R6
  B. lemma_split_cols: the cut goes through every row.
     1. Your own helper first: cut one row_sum at m.                                          R6
     2. Then the rows, as in W1 but with nothing to multiply.
  C. rect_sum itself.
     1. The four indices are in range: lemma_index, in a proof block. The calls for column x1
        are enough, since x0 <= x1.                                                           R1
     2. Read the four entries and say which `pre` each one is, with one assert per entry.     R4
     3. Combine them into two differences, then subtract those. Every `-` is checked, so pick an
        order in which nothing goes below 0 (R7). Each difference is itself the `rect` of a band
        of whole rows: find the two bands, and let one cut per band prove it. One cut of the other
        kind relates the two bands, and lemma_rect_bound says what is not negative.
  Checkpoints. Without any one of step 2's asserts, step 3's cuts or step 3's bounds: "possible
  arithmetic underflow/overflow", twice, on the line of step 3. Without an assert or a cut the
  `ensures` fails too ("postcondition not satisfied"). Verus lists only two of these three errors,
  so you may see it in place of one overflow. With all the steps in place but the four
  entries combined from left to right, where a and d are the entries that are added, b is the entry
  at column x1, row y0 and c the one at column x0, row y1: a - b - c + d gives the same error once,
  with ✘ on `0 <= … - c`, and a - c - b + d gives it twice, with ✘ on `0 <= a - c`.
*/
// BEGIN SPEC
fn rect_sum(
    s: &Vec<u32>, w: usize, h: usize, Ghost(g): Ghost<Seq<u8>>,
    x0: usize, y0: usize, x1: usize, y1: usize,
) -> (r: u32)
    requires
        grid(g, w as int, h as int),
        integral(s@, g, w as int, h as int),
        x0 <= x1 <= w,
        y0 <= y1 <= h,
    ensures r == rect(g, w as int, x0 as int, y0 as int, x1 as int, y1 as int),
// END SPEC
{
    proof {
        lemma_index(w + 1, h + 1, x1 as int, y1 as int);
        lemma_index(w + 1, h + 1, x1 as int, y0 as int);
        lemma_split_rows(g, w as int, 0, 0, x1 as int, y1 as int, y0 as int);
        lemma_split_rows(g, w as int, 0, 0, x0 as int, y1 as int, y0 as int);
        lemma_split_cols(g, w as int, 0, y0 as int, x1 as int, y1 as int, x0 as int);
        lemma_rect_bound(g, w as int, 0, y0 as int, x0 as int, y1 as int);
        lemma_rect_bound(g, w as int, x0 as int, y0 as int, x1 as int, y1 as int);
    }
    let a = s[y1 * (w + 1) + x1];
    let b = s[y0 * (w + 1) + x1];
    let c = s[y1 * (w + 1) + x0];
    let d = s[y0 * (w + 1) + x0];
    assert(a == pre(g, w as int, x1 as int, y1 as int));
    assert(b == pre(g, w as int, x1 as int, y0 as int));
    assert(c == pre(g, w as int, x0 as int, y1 as int));
    assert(d == pre(g, w as int, x0 as int, y0 as int));
    // WHY: each bracket is the sum of a band of rows y0..y1, so it is >= 0; a - b - c + d can underflow.
    (a - b) - (c - d)
}

// MILESTONE (optional: change or delete)
// Cut a rectangle into rows y0..m and rows m..y1.
proof fn lemma_split_rows(g: Seq<u8>, w: int, x0: int, y0: int, x1: int, y1: int, m: int)
    requires y0 <= m <= y1,
    ensures rect(g, w, x0, y0, x1, y1) == rect(g, w, x0, y0, x1, m) + rect(g, w, x0, m, x1, y1),
    decreases y1 - m,
{
    if m < y1 {
        lemma_split_rows(g, w, x0, y0, x1, y1 - 1, m);
    }
}

// MILESTONE (optional: change or delete)
// Cut a rectangle into columns x0..m and columns m..x1.
proof fn lemma_split_cols(g: Seq<u8>, w: int, x0: int, y0: int, x1: int, y1: int, m: int)
    requires x0 <= m <= x1,
    ensures rect(g, w, x0, y0, x1, y1) == rect(g, w, x0, y0, m, y1) + rect(g, w, m, y0, x1, y1),
    decreases y1 - y0,
{
    if y0 < y1 {
        lemma_split_cols(g, w, x0, y0, x1, y1 - 1, m);
        lemma_split_row(g, w, x0, x1, y1 - 1, m);
    }
}

proof fn lemma_split_row(g: Seq<u8>, w: int, x0: int, x1: int, y: int, m: int)
    requires x0 <= m <= x1,
    ensures row_sum(g, w, x0, x1, y) == row_sum(g, w, x0, m, y) + row_sum(g, w, m, x1, y),
    decreases x1 - m,
{
    if m < x1 {
        lemma_split_row(g, w, x0, x1 - 1, y, m);
    }
}

/* SKELETON · footprint_free
  A. lemma_zero, in two layers again.
     1. Your own helper first: the same `<==>` for one row_sum. Induction, plus the reason why
        two numbers that sum to 0 are both 0.                                                 R8
     2. Then the rows: the lemma itself, the helper, and that reason for both numbers.   W1, R8
        The two directions of `<==>` and the `forall` need no extra step.
  B. footprint_free itself: one lemma call, one call of rect_sum (hand the ghost grid on as
     Ghost(g)), one comparison.
  Checkpoints. Without the lemma call in B: "postcondition not satisfied" on `b <==> …`. Without one
  of the bounds in A.2: "postcondition not satisfied" on lemma_zero's `ensures`.
*/
// BEGIN SPEC
fn footprint_free(
    s: &Vec<u32>, w: usize, h: usize, Ghost(g): Ghost<Seq<u8>>,
    x0: usize, y0: usize, x1: usize, y1: usize,
) -> (b: bool)
    requires
        grid(g, w as int, h as int),
        integral(s@, g, w as int, h as int),
        x0 <= x1 <= w,
        y0 <= y1 <= h,
    ensures
        b <==> forall|x: int, y: int|
            x0 <= x < x1 && y0 <= y < y1 ==> #[trigger] cell(g, w as int, x, y) == 0,
// END SPEC
{
    proof { lemma_zero(g, w as int, x0 as int, y0 as int, x1 as int, y1 as int); }
    rect_sum(s, w, h, Ghost(g), x0, y0, x1, y1) == 0
}

// MILESTONE (optional: change or delete)
// A rectangle sums to 0 exactly when each of its cells is 0.
proof fn lemma_zero(g: Seq<u8>, w: int, x0: int, y0: int, x1: int, y1: int)
    requires x0 <= x1, y0 <= y1,
    ensures
        rect(g, w, x0, y0, x1, y1) == 0 <==> forall|x: int, y: int|
            x0 <= x < x1 && y0 <= y < y1 ==> #[trigger] cell(g, w, x, y) == 0,
    decreases y1 - y0,
{
    if y0 < y1 {
        lemma_zero(g, w, x0, y0, x1, y1 - 1);
        lemma_row_zero(g, w, x0, x1, y1 - 1);
        lemma_rect_bound(g, w, x0, y0, x1, y1 - 1);
        lemma_row_bound(g, w, x0, x1, y1 - 1);
    }
}

proof fn lemma_row_zero(g: Seq<u8>, w: int, x0: int, x1: int, y: int)
    requires x0 <= x1,
    ensures
        row_sum(g, w, x0, x1, y) == 0 <==> forall|x: int|
            x0 <= x < x1 ==> #[trigger] cell(g, w, x, y) == 0,
    decreases x1 - x0,
{
    if x0 < x1 {
        lemma_row_zero(g, w, x0, x1 - 1, y);
        lemma_row_bound(g, w, x0, x1 - 1, y);
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Prove the milestones in file order. Each fact about `rect` is an induction over rows that needs
    the same fact about one `row_sum`, so write that helper first (R3, R6, R8, combined as in W1).
    build is W2 with a zero row and a zero column added, and with entries that depend on the entry
    above. In rect_sum, draw the rectangle inside its four corner rectangles before choosing cuts.
H2. build: with done = s@ taken before column 0 is pushed, the inner invariants are R5's three, the
    facts about done restated, and "row is the sum of this row up to column x". The new entry is
    pre(x + 1, y + 1) = pre(x + 1, y) + (that row up to x + 1), which is the definition of rect one
    level deep. Column 0: lemma_rect_bound with x1 = x0 = 0 bounds the sum by 255 * 0.
    rect_sum: (entry at x1,y1 - entry at x1,y0) is rows y0..y1 of columns 0..x1; the same at x0 is
    rows y0..y1 of columns 0..x0. Each is a lemma_split_rows at y0. The answer is their difference,
    by lemma_split_cols at x0. All parts are >= 0 (lemma_rect_bound).
    lemma_zero: each sum is a smaller sum plus one more part, both >= 0 (R8).
H3. build, inner loop:
      invariant grid(g@, w as int, h as int), y < h, done.len() == (y + 1) * (w + 1),
          s.len() == done.len() + x + 1, forall|k: int| 0 <= k < done.len() ==> s[k] == done[k],
          forall|i: int| 0 <= i <= x ==> s[done.len() + i] == #[trigger] pre(g@, w as int, i, y + 1),
          row == row_sum(g@, w as int, 0, x as int, y as int),
          and the outer forall with done in place of s.
      let above = s[y * (w + 1) + (x + 1)]; assert(above == pre(g@, w as int, x + 1, y as int));
    rect_sum: lemma_split_rows(g, w as int, 0, 0, x1 as int, y1 as int, y0 as int), the same with x0,
      lemma_split_cols(g, w as int, 0, y0 as int, x1 as int, y1 as int, x0 as int), then
      (a - b) - (c - d) with a, b in column x1 and c, d in column x0.
    helper for lemma_zero:
      ensures row_sum(g, w, x0, x1, y) == 0 <==> forall|x: int| x0 <= x < x1 ==>
          #[trigger] cell(g, w, x, y) == 0,
*/
