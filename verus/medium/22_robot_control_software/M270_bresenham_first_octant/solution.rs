// M270 | Bresenham raytrace picks the nearest cells | 15-20 min | incremental error term, nonlinear_arith product steps, loop-built Vec, i64 widening
// GOAL
//   Bresenham's line walk, after Costmap2D::raytraceLine / bresenham2D in the ROS costmap_2d package,
//   which visits the grid cells between a range sensor and the obstacle it hit, to mark them free.
//   Subset modeled: the first octant only. The beam goes from cell (0, 0) to cell (dx, dy) with
//   0 <= dy <= dx and 1 <= dx <= 2^16 (0x1_0000), so there is one cell per column. (2^16 cells is
//   more than a real map needs. No step of the proof uses that bound.) Left out: the other octants,
//   the map's bounds and its flat index, and the maximum range. Added: the walk returns its rows
//   instead of calling an action on each cell. All numbers are whole cells; x counts columns, y counts
//   rows.
//   ys[i] is the row visited in column i, for i = 0 .. dx. The ideal line has height dy * i / dx in
//   column i, and ys[i] must be the row nearest to it. nearest(dx, dy, x, y) says so without a
//   division: it is  -1/2 < dy * x / dx - y <= 1/2  (exact fractions) multiplied by 2 * dx.
//   Exactly one row per column satisfies it. When two rows are equally near, it is the lower one
//   (costmap_2d takes the upper one). Also prove that the row rises by 0 or 1 per column, so
//   neighbouring cells touch, and that the walk ends in the cell (dx, dy).
//   Example: dx = 4, dy = 2 has ideal heights 0, 0.5, 1, 1.5, 2, and the result is [0, 0, 1, 1, 2].
//   Like the real routine, use only additions, subtractions and doublings: no division, and no
//   product of two variables in exec code. (That is part of the task; the spec does not check it.)
//
// GUIDE
//   Entries R1–R6: one per construct, each an experiment (toggle its step, see the error it fixes;
//   R1 has no step, only probes to uncomment).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · bresenham
  1. Column 0 is known: a new Vec, then push row 0. Keep the current row in y: u32, start 0.    R2
  2. An error term e: i64, start 0: how far the ideal line runs above row y in the current column,
     scaled to a whole number. It is never computed from products; it only changes by additions
     and subtractions of doubled dx and dy.                                                  R1, R3
  3. One loop, for i in 0..dx: column i is done when a pass starts, the pass fills column i + 1.
  4. Invariants:
       dy <= dx                restated from `requires`                                          R5
       ys.len() == i + 1       where the next push lands                                         R2
       ys[i as int] == …       the link: the last row pushed is the current one                  R2
       y <= …                  the walk has not risen more often than it has moved, so that
                               y + 1 cannot overflow                                             R2
       e == …                  what e means in column i, over the products of dy and dx that
                               `nearest` uses                                                R3, R4
       … < e <= …              the window: row y is the nearest one in column i                  R3
         (the next clause at k = i says the same, so the proof also passes without this one)
       forall|k: int| …        two of them: the second and third postcondition, for the columns
                               pushed so far                                                     R2
  5. In the body: multiply out the two products that change, the one for column i + 1 and the one
     for row y + 1. Do it before y changes, so that y is still the old row.                      R4
     Then move e to the next column. If that takes it out of its window, the row rises by one and
     e is corrected; which test that is (and where a tie goes) follows from `nearest`. Push y.   R3
  6. After the loop, the last postcondition: `nearest` in column dx leaves only the row dy. This
     needs one more step with a `requires`.                                                      R6
  Checkpoints, for a loop that has the window among its invariants. They are the same whether e is
  moved before the `if` or after it.
  - Without either product step, or with the one for y + 1 placed after y has changed: "invariant
    not satisfied at end of loop body" on the e equation and on the `nearest` invariant.
  - Without the e equation: the same message, on the `nearest` invariant only.
  - Without the restated dy <= dx, or when the row also rises on a tie (>= for >): the same message,
    on the window and on the `nearest` invariant.
  - Without the bound on y: "possible arithmetic underflow/overflow" on y + 1.
  - Without ys.len() == i + 1: "postcondition not satisfied" on the length, and "invariant not
    satisfied at end of loop body" on the link and on the `nearest` invariant.
  - Without the link between ys and y: "invariant not satisfied at end of loop body" on the
    neighbour invariant, and "postcondition not satisfied" on the last clause.
  - Without the `nearest` invariant, or without the neighbour invariant: "postcondition not
    satisfied" on that clause.
  - Without step 6: "postcondition not satisfied" on ys[dx as int] == dy.
  - If you left the window out, put it back before you compare. Without it, a missing e equation, link
    or `nearest` invariant can give other errors: "requires not satisfied" on step 6, "possible
    arithmetic underflow/overflow" where e is moved, or "Resource limit (rlimit) exceeded".
  (Try a checkpoint on a copy of this file: tools/check-file <copy>.)
*/
// BEGIN SPEC
// Row y is the row nearest to the ideal line in column x; of two equally near rows, the lower one.
spec fn nearest(dx: int, dy: int, x: int, y: int) -> bool {
    -dx < 2 * (dy * x - dx * y) <= dx
}

fn bresenham(dx: u32, dy: u32) -> (ys: Vec<u32>)
    requires
        0 < dx <= 0x1_0000,
        dy <= dx,
    ensures
        ys.len() == dx + 1,
        forall|i: int| 0 <= i <= dx ==> nearest(dx as int, dy as int, i, #[trigger] ys[i] as int),
        forall|i: int| 1 <= i <= dx ==> ys[i - 1] <= #[trigger] ys[i] <= ys[i - 1] + 1,
        ys[dx as int] == dy,
// END SPEC
{
    let mut ys: Vec<u32> = Vec::new();
    ys.push(0);
    let mut y: u32 = 0;
    let mut e: i64 = 0;
    for i in 0..dx
        invariant
            dy <= dx,
            ys.len() == i + 1,
            ys[i as int] == y,
            y <= i,
            e == 2 * (dy * i - dx * y),
            -dx < e <= dx,
            forall|k: int| 0 <= k <= i ==> nearest(dx as int, dy as int, k, #[trigger] ys[k] as int),
            forall|k: int| 1 <= k <= i ==> ys[k - 1] <= #[trigger] ys[k] <= ys[k - 1] + 1,
    {
        // WHY: the solver does not multiply out dy * (i + 1) by itself.
        assert(dy * (i + 1) == dy * i + dy) by (nonlinear_arith);
        assert(dx * (y + 1) == dx * y + dx) by (nonlinear_arith);
        e = e + 2 * (dy as i64);
        if e > dx as i64 {
            y = y + 1;
            e = e - 2 * (dx as i64);
        }
        ys.push(y);
    }
    assert(y == dy) by (nonlinear_arith) requires -dx < 2 * (dy * dx - dx * y) <= dx;
    ys
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The test in `nearest` at column i and row y is a test on one number, 2 * (dy * i - dx * y). Keep
    that number in e and work out what one more column adds to it, and what one more row takes away
    (R3). The guide's level has a one-sided window; this one lies around zero.
H2. Start with ys = [0], y = 0, e = 0. In each pass add 2 * dy to e. If e is now above dx, add 1 to y
    and subtract 2 * dx from e. Then push y. The invariant has the meaning of e and its window (R3),
    the link ys[i] == y, y <= i, and the two `forall` postconditions up to column i (R2). The solver
    needs dy * (i + 1) and dx * (y + 1) multiplied out (R4), and the factor dx cancelled at the
    end (R6).
H3. invariant dy <= dx, ys.len() == i + 1, ys[i as int] == y, y <= i,
        e == 2 * (dy * i - dx * y), -dx < e <= dx, and the two foralls with k <= i,
    body: assert(dy * (i + 1) == dy * i + dy) by (nonlinear_arith); the same for dx * (y + 1);
    end: assert(y == dy) by (nonlinear_arith) requires -dx < 2 * (dy * dx - dx * y) <= dx;
*/
