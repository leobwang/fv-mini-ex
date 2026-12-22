// H151 | OctoMap-style log-odds raytrace update, all octants | 1-2 h | Bresenham error term in all octants, axis swap restated in a loop, uniqueness and bounds by nonlinear_arith, flat-index injectivity, exists-based loop invariant, clamped i16 updates through &mut Vec, milestones
// GOAL
//   One beam of a laser range finder updates an occupancy grid: the cells the beam crossed become
//   more likely free, the cell it hit more likely occupied. After OctoMap's insertRay (the update
//   rule and its constants) and costmap_2d's raytraceLine (the 2-D cell walk).
//   The map: w columns and h rows, at most 1024 each. Cell (x, y), column x and row y, is entry
//   y * w + x of l, which at(l, w, x, y) reads. An entry is the cell's log-odds, ln(p / (1 - p)) for
//   the probability p that the cell is occupied, times 1000 and rounded to an integer. A crossed cell
//   gets MISS = -400 added, the hit cell HIT = 850, and clamp keeps the result in L_MIN .. L_MAX =
//   -2000 .. 3500 (both included), so that a few new readings can still turn a cell around.
//   map_ok(l, w, h): the sizes fit and every entry is in that range.
//   The beam goes from cell s (the sensor) to cell e (the hit), in any direction. dx and dy are
//   the distances between them in x and y (never negative; span computes them). The axis with
//   the larger distance is the major one; if dx == dy it is x. The ray has one cell per step along
//   the major axis, from s on, without e: ray_len(s, e) = max(dx, dy) cells, none if s == e.
//   along(a, b, c) counts the steps from a to c in the direction of b. Cell number i lies i steps
//   along the major axis, and its steps along the minor axis are the ones M270's rule `nearest`
//   picks: the nearest to the ideal line, and of two equally near ones the one closer to s.
//   ray_cell(s, e, i, x, y) says that (x, y) is this cell.
//   Example: s = (4, 1), e = (0, 3) has dx = 4, dy = 2. The ray is (4, 1), (3, 1), (2, 2), (1, 2).
//   1. ray_cells(s, e): the cells of the ray, in order (OctoMap's computeRayKeys).
//   2. integrate_beam(l, w, h, s, e): add MISS to every cell of the ray and HIT to e, clamped,
//      and change nothing else.
//   Subset: 2-D, one beam, integers. Left out: beams that hit nothing within range, probabilities
//   as floats. OctoMap itself walks every voxel that the beam touches, not one per step.
//   As in the real code, ray_cells uses no division and no product of two variables, and
//   integrate_beam visits only the cells of the ray. (Part of the task; the spec does not check it.)
//   The MILESTONE helpers are optional.
//
// GUIDE
//   Entries R1–R7 and worked combinations W1, W2: one per construct, each an experiment (toggle
//   its step, see the error it fixes). M270's entries (the first octant) are assumed.
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each of the two functions below has a SKELETON: the order in which those entries are used. The
//   MILESTONE helpers are named in them.

use vstd::prelude::*;

verus! {

/* SKELETON · ray_cells
  1. Reduce to M270's octant: the exec distances dx and dy (a branch each), then n and b, the
     larger and the smaller of them. Decide a tie as ray_cell does.                        R1 R2
  2. M270's walk over (n, b): m: u32 counts the minor steps, err: i64 is the error term. One loop,
     for i in 0..n. Here a pass pushes cell i first, then moves m and err on to i + 1.        R3
  3. The cell: i steps along the major axis, m along the minor one. The milestone toward(a, b, k)
     gives the coordinate that lies k steps from a in the direction of b. Which axis gets i is
     step 1's decision again.                                                                 R1
  4. toward needs m <= b. The milestone lemma_minor_bound gets it from the rule `nearest`: call it
     before the push. Its proof is one nonlinear step; mind what that step can see.           R4
  5. Invariants, by role:
       what dx, dy, n and b are, over the inputs (the loop does not know it)                  R2
       a bound on m, so that m + 1 cannot overflow                                            R3
       err == …: the quantity that `nearest` bounds, factor 2 and sign included, for the
       column i and the minor count m of this pass; and the window around zero that `nearest`
       states for it. Which end of it is strict decides the test on err. n may be 0 here
       (s == e), and the window must not claim something false then                           R3
       ray.len() == i, and every cell k pushed so far is cell number k: ray_cell(s, e, k, …)
  6. M270's product steps before m changes. Before the loop, `0 == b * 0` and `0 == n * 0` may
     need an assert.                                                                          R3
  Checkpoints.
  They are the same whether err is moved before the `if` or inside its branches.
  - Without a product step, or with the one for m + 1 placed after m has changed: "invariant not
    satisfied at end of loop body" on the err equation.
  - Without the err equation, or without the window: "precondition not satisfied" on the
    lemma_minor_bound call, with ✘ on nearest(n, b, i, m), and "invariant not satisfied at end of
    loop body" on the invariant about the cells pushed.
  - With a window that is not guarded against n == 0: "invariant not satisfied before loop" on it.
  - With >= for > in the test on err: "invariant not satisfied at end of loop body" on the window.
  - Without what n and b are: "precondition not satisfied" on the lemma_minor_bound call and on a
    toward call.
  - Without what dx is, or without what dy is: "precondition not satisfied" on the two toward calls
    for that axis, and "invariant not satisfied at end of loop body" on the invariant about the
    cells pushed. Without both: "precondition not satisfied" alone, on toward calls for both axes.
  - Without the lemma_minor_bound call: "precondition not satisfied" on both toward calls that get m.
  - With i and m on the wrong axes in one case: "invariant not satisfied at end of loop body" on the
    invariant about the cells pushed, and "precondition not satisfied" on the toward call that gets
    i. With a tie of dx and dy decided for y where the cell is built: the first of these alone. (In the
    line that defines n and b the tie does not matter: both ways give the same pair.)
  - Without the bound on m: "possible arithmetic underflow/overflow" on m + 1.
  - Without the invariant about the cells pushed: "postcondition not satisfied" on the second
    ensures.
  - Without ray.len() == i: "postcondition not satisfied" on both ensures, and "invariant not
    satisfied at end of loop body" on the invariant about the cells pushed.
  (Try a checkpoint on a copy of this file: tools/check-file <copy>.)
*/
// BEGIN SPEC
#[derive(Clone, Copy)]
struct Cell {
    x: u32,
    y: u32,
}

// The rule of the first octant, 0 <= dy <= dx, for a ray from (0, 0) to (dx, dy): row y is the
// nearest one in column x.
spec fn nearest(dx: int, dy: int, x: int, y: int) -> bool {
    -dx < 2 * (dy * x - dx * y) <= dx
}

// The distance between a and b.
spec fn span(a: u32, b: u32) -> int {
    if a <= b { b - a } else { a - b }
}

// How many steps c is from a, counted in the direction of b (negative if it is the other way).
spec fn along(a: u32, b: u32, c: int) -> int {
    if a <= b { c - a } else { a - c }
}

spec fn ray_len(s: Cell, e: Cell) -> int {
    if span(s.x, e.x) >= span(s.y, e.y) { span(s.x, e.x) } else { span(s.y, e.y) }
}

// (x, y) is cell number i of the ray from s to e.
spec fn ray_cell(s: Cell, e: Cell, i: int, x: int, y: int) -> bool {
    let (dx, dy) = (span(s.x, e.x), span(s.y, e.y));
    let (u, v) = (along(s.x, e.x, x), along(s.y, e.y, y));
    &&& 0 <= i < ray_len(s, e)
    &&& if dx >= dy { u == i && nearest(dx, dy, i, v) } else { v == i && nearest(dy, dx, i, u) }
}

fn ray_cells(s: Cell, e: Cell) -> (ray: Vec<Cell>)
    ensures
        ray.len() == ray_len(s, e),
        forall|i: int| 0 <= i < ray.len() ==> ray_cell(s, e, i, #[trigger] ray[i].x as int, ray[i].y as int),
// END SPEC
{
    let dx = if s.x <= e.x { e.x - s.x } else { s.x - e.x };
    let dy = if s.y <= e.y { e.y - s.y } else { s.y - e.y };
    let (n, b) = if dx >= dy { (dx, dy) } else { (dy, dx) };
    let mut ray: Vec<Cell> = Vec::new();
    let mut m: u32 = 0;
    let mut err: i64 = 0;
    // WHY: the solver does not always see that a product with 0 is 0.
    assert(b * 0 == 0 && n * 0 == 0);
    for i in 0..n
        invariant
            dx == span(s.x, e.x),
            dy == span(s.y, e.y),
            (n, b) == if dx >= dy { (dx, dy) } else { (dy, dx) },
            m <= i,
            err == 2 * (b * i - n * m),
            // WHY: when s == e, n is 0 and no err fits the window.
            n > 0 ==> -n < err <= n,
            ray.len() == i,
            forall|k: int| 0 <= k < i ==> ray_cell(s, e, k, #[trigger] ray[k].x as int, ray[k].y as int),
    {
        proof { lemma_minor_bound(n as int, b as int, i as int, m as int); }
        ray.push(if dx >= dy {
            Cell { x: toward(s.x, e.x, i), y: toward(s.y, e.y, m) }
        } else {
            Cell { x: toward(s.x, e.x, m), y: toward(s.y, e.y, i) }
        });
        assert(b * (i + 1) == b * i + b) by (nonlinear_arith);
        assert(n * (m + 1) == n * m + n) by (nonlinear_arith);
        err = err + 2 * (b as i64);
        if err > n as i64 {
            m = m + 1;
            err = err - 2 * (n as i64);
        }
    }
    ray
}

// MILESTONE (optional: change or delete)
// The coordinate k steps from a in the direction of b.
fn toward(a: u32, b: u32, k: u32) -> (c: u32)
    requires
        k <= span(a, b),
    ensures
        along(a, b, c as int) == k,
{
    if a <= b { a + k } else { a - k }
}

// MILESTONE (optional: change or delete)
// In every column before the last, the rule keeps the row between 0 and b.
proof fn lemma_minor_bound(n: int, b: int, i: int, m: int)
    requires
        0 <= b <= n,
        0 <= i < n,
        nearest(n, b, i, m),
    ensures
        0 <= m <= b,
{
    assert(0 <= m <= b) by (nonlinear_arith)
        requires -n < 2 * (b * i - n * m) <= n, 0 <= i < n, 0 <= b <= n;
}

/* SKELETON · integrate_beam
  1. The milestone add_clamped(l, w, h, c, d) updates one cell: read entry y * w + x, add d, clamp,
     write it back. Its ensures speaks about all cells (x, y), so its proof needs product facts:  W1
       the index is in range, and the exec product cannot overflow                            R5
       a different cell has a different index                                                 R5
     map_ok gives the range of the old entry, so the i16 sum fits; the clamp gives it back.   R6
  2. Call ray_cells, then loop over its result with a call of add_clamped(…, MISS) per cell. After
     the loop, one more call for e, with HIT.
  3. add_clamped needs a cell inside the map. The milestone lemma_ray_in_map: a cell of the ray
     lies between s and e on both axes. The major axis needs no proof text; for the minor one use
     lemma_minor_bound, in both cases of the axis swap.
  4. Invariants, by role: map_ok; the four bounds on s and e, and what ray_cells promised about
     its result, both restated; and the state of the map after k cells: every cell of the map,
     compared with old(l). Give "among the first k cells of the ray" a name, a spec fn of your own
     with an `exists`, and use that name wherever you mean it.                             R7 W2
  5. After the call, say for every (x, y) how that spec fn at k + 1 follows from the one at k.
     One direction needs a fact about the ray: only one cell has number k. That is the milestone
     lemma_same_number; its proof is the second half of R4, again once per case.           R4 W2
  6. Nothing to prove: that a cell is not visited twice, and that e is not visited. Their numbers
     along the major axis differ, and the verifier sees that in ray_cell.
  Checkpoints.
  - In add_clamped, without the index in range: "precondition not satisfied" on the read l[j], and
    "possible arithmetic underflow/overflow" on the + d after it. Without the bound on the product:
    the overflow error alone, on the computation of the index.
  - In add_clamped, without the step about a different cell: "assertion failed" on the assert forall
    that contains it. Without that whole assert forall: "postcondition not satisfied" on the clause
    about all cells. Without the clamp: "postcondition not satisfied" on map_ok, and "assertion
    failed" on the assert forall.
  - Without map_ok in the invariant: "precondition not satisfied" on both add_clamped calls.
  - Without the bounds on s or e: the same message, on the lemma_ray_in_map call, with ✘ on the
    bounds that are missing. Without that call: the same, on the add_clamped call in the loop.
  - Without what ray_cells promised: the same, on the calls of both lemmas about the ray. (If you
    assert the missing ray_cell fact before one of these calls, "assertion failed" on that assert
    takes the place of the error on that call and on any later one.)
  - Without step 5: "invariant not satisfied at end of loop body" on the state of the map. With it,
    but without the lemma_same_number call: "assertion failed" on the assert forall, with ✘ on
    x == c.x and y == c.y (c is the cell just updated).
  - Without the state of the map, or without the call for e: "postcondition not satisfied" on the
    clause about all cells. With the call for e before the loop: the same, and "invariant not
    satisfied before loop" on the state of the map.
  - lemma_same_number or lemma_ray_in_map with only the case dx >= dy done: "postcondition not
    satisfied" on the clause about x.
  (Try a checkpoint on a copy of this file: tools/check-file <copy>.)
*/
// BEGIN SPEC
const L_MIN: i16 = -2000;

const L_MAX: i16 = 3500;

const HIT: i16 = 850;

const MISS: i16 = -400;

spec fn clamp(v: int) -> int {
    if v < L_MIN { L_MIN as int } else if v > L_MAX { L_MAX as int } else { v }
}

// The entry of cell (x, y) in a map with w columns.
spec fn at(l: Seq<i16>, w: u32, x: int, y: int) -> int {
    l[y * w + x] as int
}

spec fn map_ok(l: Seq<i16>, w: u32, h: u32) -> bool {
    &&& w <= 1024 && h <= 1024
    &&& l.len() == w * h
    &&& forall|j: int| 0 <= j < l.len() ==> L_MIN <= #[trigger] l[j] <= L_MAX
}

spec fn on_ray(s: Cell, e: Cell, x: int, y: int) -> bool {
    exists|i: int| ray_cell(s, e, i, x, y)
}

fn integrate_beam(l: &mut Vec<i16>, w: u32, h: u32, s: Cell, e: Cell)
    requires
        map_ok(old(l)@, w, h),
        s.x < w && s.y < h,
        e.x < w && e.y < h,
    ensures
        map_ok(final(l)@, w, h),
        forall|x: int, y: int| 0 <= x < w && 0 <= y < h ==> #[trigger] at(final(l)@, w, x, y)
            == if x == e.x && y == e.y {
                clamp(at(old(l)@, w, x, y) + HIT)
            } else if on_ray(s, e, x, y) {
                clamp(at(old(l)@, w, x, y) + MISS)
            } else {
                at(old(l)@, w, x, y)
            },
// END SPEC
{
    let ray = ray_cells(s, e);
    for k in 0..ray.len()
        invariant
            map_ok(l@, w, h),
            s.x < w && s.y < h,
            e.x < w && e.y < h,
            forall|i: int| 0 <= i < ray.len() ==> ray_cell(s, e, i, #[trigger] ray[i].x as int, ray[i].y as int),
            forall|x: int, y: int| 0 <= x < w && 0 <= y < h ==> #[trigger] at(l@, w, x, y)
                == if in_first(s, e, k as int, x, y) {
                    clamp(at(old(l)@, w, x, y) + MISS)
                } else {
                    at(old(l)@, w, x, y)
                },
    {
        let c = ray[k];
        proof { lemma_ray_in_map(s, e, k as int, c.x as int, c.y as int, w, h); }
        add_clamped(l, w, h, c, MISS);
        assert forall|x: int, y: int| in_first(s, e, k + 1, x, y)
            <==> in_first(s, e, k as int, x, y) || (x == c.x && y == c.y) by {
            if ray_cell(s, e, k as int, x, y) {
                lemma_same_number(s, e, k as int, x, y, c.x as int, c.y as int);
            }
        }
    }
    add_clamped(l, w, h, e, HIT);
}

// (x, y) is one of the first k cells of the ray.
spec fn in_first(s: Cell, e: Cell, k: int, x: int, y: int) -> bool {
    exists|i: int| i < k && ray_cell(s, e, i, x, y)
}

// MILESTONE (optional: change or delete)
// Every cell of the ray is in the map.
proof fn lemma_ray_in_map(s: Cell, e: Cell, i: int, x: int, y: int, w: u32, h: u32)
    requires
        ray_cell(s, e, i, x, y),
        s.x < w && s.y < h,
        e.x < w && e.y < h,
    ensures
        0 <= x < w,
        0 <= y < h,
{
    let (dx, dy) = (span(s.x, e.x), span(s.y, e.y));
    if dx >= dy {
        lemma_minor_bound(dx, dy, i, along(s.y, e.y, y));
    } else {
        lemma_minor_bound(dy, dx, i, along(s.x, e.x, x));
    }
}

// MILESTONE (optional: change or delete)
// Only one cell has number i.
proof fn lemma_same_number(s: Cell, e: Cell, i: int, x: int, y: int, x2: int, y2: int)
    requires
        ray_cell(s, e, i, x, y),
        ray_cell(s, e, i, x2, y2),
    ensures
        x == x2,
        y == y2,
{
    let (dx, dy) = (span(s.x, e.x), span(s.y, e.y));
    if dx >= dy {
        lemma_nearest_unique(dx, dy, i, along(s.y, e.y, y), along(s.y, e.y, y2));
    } else {
        lemma_nearest_unique(dy, dx, i, along(s.x, e.x, x), along(s.x, e.x, x2));
    }
}

proof fn lemma_nearest_unique(n: int, b: int, i: int, m1: int, m2: int)
    requires
        nearest(n, b, i, m1),
        nearest(n, b, i, m2),
    ensures
        m1 == m2,
{
    assert(m1 == m2) by (nonlinear_arith)
        requires -n < 2 * (b * i - n * m1) <= n, -n < 2 * (b * i - n * m2) <= n;
}

// MILESTONE (optional: change or delete)
// Add d to the entry of cell c, clamped. Every other cell keeps its entry.
fn add_clamped(l: &mut Vec<i16>, w: u32, h: u32, c: Cell, d: i16)
    requires
        map_ok(old(l)@, w, h),
        c.x < w && c.y < h,
        -1000 <= d <= 1000,
    ensures
        map_ok(final(l)@, w, h),
        forall|x: int, y: int| 0 <= x < w && 0 <= y < h ==> #[trigger] at(final(l)@, w, x, y)
            == if x == c.x && y == c.y { clamp(at(old(l)@, w, x, y) + d) } else { at(old(l)@, w, x, y) },
{
    proof { lemma_index(c.x as int, c.y as int, w as int, h as int); }
    assert(c.y * w <= 1024 * 1024) by (nonlinear_arith) requires c.y < h, w <= 1024, h <= 1024;
    let j = c.y as usize * w as usize + c.x as usize;
    let v = l[j] + d;
    l.set(j, if v < L_MIN { L_MIN } else if v > L_MAX { L_MAX } else { v });
    assert forall|x: int, y: int| 0 <= x < w && 0 <= y < h implies #[trigger] at(l@, w, x, y)
        == if x == c.x && y == c.y { clamp(at(old(l)@, w, x, y) + d) } else { at(old(l)@, w, x, y) } by {
        if y * w + x == j {
            lemma_index_injective(x, y, c.x as int, c.y as int, w as int);
        }
    }
}

proof fn lemma_index(x: int, y: int, w: int, h: int)
    requires
        0 <= x < w,
        0 <= y < h,
    ensures
        0 <= y * w + x < w * h,
{
    assert(0 <= y * w + x < w * h) by (nonlinear_arith) requires 0 <= x < w, 0 <= y < h;
}

proof fn lemma_index_injective(x: int, y: int, x2: int, y2: int, w: int)
    requires
        0 <= x < w,
        0 <= x2 < w,
        y * w + x == y2 * w + x2,
    ensures
        x == x2,
        y == y2,
{
    assert(y == y2) by (nonlinear_arith) requires 0 <= x < w, 0 <= x2 < w, y * w + x == y2 * w + x2;
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The directions are easy: `along` and `span` branch on a <= b, and so does the exec code (R1). The
    axis swap is a tuple `if` that the loop has to be told again (R2). What is left is M270's walk
    over n and b (R3). For the map, write the effect of one update for ALL cells first (W1), then
    loop over the ray as W2 loops over its list.
H2. ray_cells: M270's invariant for (n, b), plus the definitions of dx, dy, n and b, plus "cell k is
    ray_cell number k". lemma_minor_bound: 0 <= m <= b from the window and the ranges of i and b,
    all given to one nonlinear step (R4).
    integrate_beam: a spec fn "some i < k has ray_cell(s, e, i, x, y)" (R7). The invariant says that
    the entry of (x, y) is clamp(old + MISS) if that holds, and the old one otherwise. In the body,
    an assert forall over (x, y): it holds for k + 1 exactly if it holds for k or (x, y) is the
    cell just updated. If (x, y) is cell number k, lemma_same_number says it is that cell.
    add_clamped: as W1, plus the bound on the exec product (R5) and the clamp (R6).
H3. ray_cells, invariant: dx == span(s.x, e.x), dy == span(s.y, e.y),
        (n, b) == if dx >= dy { (dx, dy) } else { (dy, dx) }, m <= i, err == 2 * (b * i - n * m),
        n > 0 ==> -n < err <= n, ray.len() == i,
        forall|k: int| 0 <= k < i ==> ray_cell(s, e, k, #[trigger] ray[k].x as int, ray[k].y as int)
    lemma_minor_bound: assert(0 <= m <= b) by (nonlinear_arith)
        requires -n < 2 * (b * i - n * m) <= n, 0 <= i < n, 0 <= b <= n;
    two rows of one column (for lemma_same_number): assert(m1 == m2) by (nonlinear_arith)
        requires -n < 2 * (b * i - n * m1) <= n, -n < 2 * (b * i - n * m2) <= n;
    integrate_beam: spec fn in_first(s: Cell, e: Cell, k: int, x: int, y: int) -> bool {
        exists|i: int| i < k && ray_cell(s, e, i, x, y) }
    in the loop, after add_clamped: assert forall|x: int, y: int| in_first(s, e, k + 1, x, y)
        <==> in_first(s, e, k as int, x, y) || (x == c.x && y == c.y) by { … }
*/
