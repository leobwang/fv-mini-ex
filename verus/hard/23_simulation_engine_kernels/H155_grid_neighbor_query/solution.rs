// H155 | Grid neighbour query is sound and complete | 45-90 min | closed spec fns of a frozen module, private ghost cost counter, exact result set, no_duplicates, index_of, lemma that returns a witness, nonlinear_arith, uniform grid, spatial hash
// GOAL
//   A particle engine asks, for a particle i: which other particles lie within distance r of it? Testing
//   all n particles is too slow, so space is cut into square cells, and only the 3 x 3 block of cells
//   around i's cell is searched. Write and verify that query, neighbors.
//   Units and cells: a point is a pair (x, y) of u32 world units. A cell is CELL = 16 units wide and
//   high; the world has GW = 64 cells per row and GH = 48 rows, NC = 3072 in all. Point p lies in column
//   cell_x(p) = p.0 / CELL and row cell_y(p) = p.1 / CELL, and that cell has the number
//   cell_of(p) = cell_y(p) * GW + cell_x(p). `/` rounds down.
//   The grid (H154 builds it by counting sort) is two arrays, described by is_grid(ps, starts, order):
//     order    all indices 0..n, each once, sorted by the cell of their point;
//     starts   the bucket of cell c, that is, the points in cell c, is order[starts[c] .. starts[c + 1]].
//   A World holds the points ps(), the grid and a counter. Reading the grid is free: start(c) returns
//   starts[c], and entry(k) returns order[k]. Looking at points is what costs: every call of cell_xy or
//   within adds 1 to cost(). cell_xy(i) returns the column and row of point i's cell. within(i, j, r) tells
//   whether points i and j are at most r apart. It compares squares, dist2 <= r * r, so no root is needed.
//   The fields are private: outside the module world there is no other way to a point, and no way to reset
//   the counter.
//   neighbors(w, i, r), for r <= CELL, returns out with
//     exact            j is in out  <==>  j < n, j is not i, and dist2(point i, point j) <= r * r
//     no duplicates    no index is listed twice
//     same             points and grid are unchanged
//     cost             at most 1 + the number of indices in the 3 x 3 block of buckets (block_size;
//                      a cell outside the world counts 0). So testing all n points is not allowed.
//   The order of the indices in out is free.
//   Assumed (requires): i < n, r <= CELL, and w.wf(), which says that starts and order really are the
//   grid of the points and that every point lies in the world: x < GW * CELL = 1024, y < GH * CELL = 768.
//   Example: points 0 = (5, 5), 1 = (20, 5), 2 = (100, 5) lie in cells 0, 1 and 6. So order = 0 1 2, and
//   starts = 0 1 2 2 2 2 2 3 3 ... . For i = 0 and r = 16 the block holds points 0 and 1. dist2 of
//   0 and 1 is 15 * 15 = 225 <= 256, so out = [1], and at most 1 + 2 = 3 calls are allowed.
//   Left out: building the grid, points outside the world, radii above CELL (they need a larger block),
//   worlds that wrap around.
//
// GUIDE
//   Entries R1–R8 and worked combinations W1–W2, each an experiment (toggle its step, see its error).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used. It also plans the four
//   milestones, which stand below neighbors.

use vstd::prelude::*;

verus! {

/* SKELETON · neighbors
  Prove the milestones first, in this order. slot(order, j) is the position of j in order.
  A. lemma_near_cells: near points lie in cells that touch.
     1. One assert that bounds both coordinate differences by r. It comes from the sum of the two
        squares.                                                                                  R7
     2. The rest is division by the constant CELL: nothing to do.                                 R7
  B. lemma_find_range: position k lies in one of the ranges that starts cuts. Return its number c.
     Look at the last range. If k is not in it, search the ranges before it.                      R6
  C. lemma_slot: j stands in the bucket of its own cell. Let k = slot(order, j).
     1. k really is a position of j.                                                              R4
     2. k lies in some range c (B).                                                               R6
     3. Every entry of range c belongs to cell c: name that for k and c.                          R5
  D. scan_row: search the cells of row y that touch column x, and append the hits to out.
     1. The cells are x - 1, x, x + 1, or only two of them at the edge of the world. Their numbers are
        consecutive, so their buckets form one range lo..hi of order. Read lo and hi with w.start.
     2. Your own helper first: a fn `scan` that goes through order[lo..hi]. Its contract does not
        mention cells, only positions. It is W1's contract, with slot(order, j) in the place of the
        number y, plus "same" and a cost of at most hi - lo.                                  W1, R2
     3. scan's loop. Invariants: w is well-formed and still the same (R1); the cost so far (R2); the list
        is exact for the positions lo..k; no duplicates; the old entries stand before lo; and the
        requires that the body needs. "Same" makes w.ps() and old(w).ps() equal, so the others may
        be written over w or over old(w).                                                 R1, R2, W1
     4. scan's body. First line: R3's `broadcast use`, which says what `contains` means after the
        push. Let j be the entry at k. Before the test: order contains j (R4, and that gives j < n),
        and out does not contain j yet (R3's assert). After it: no other index stands at position k.
        Say it for every index: R8's `assert forall … implies … by`, with R4's assert inside. R3, R4, R8
     5. Back in scan_row, translate between rows and positions with lemma_slot. Before the call:
        entries of earlier rows stand before lo. After it: a near j in row y stands in lo..hi,
        because A bounds its column.                                                              R8
  E. neighbors: read the cell of i, call scan_row for the rows y - 1, y, y + 1 that exist, from the
     lowest up, and join the results: A says that a near j lies in one of these rows.             W2
     The cost needs no proof line in D and E.
  Checkpoints (try them on a copy, with `tools/check-file <copy>`). Verus may print the errors of one
  checkpoint in another order than here.
    A without step 1: "postcondition not satisfied" on both clauses.
    B with "the last range, always": "postcondition not satisfied" on starts[c] <= k < starts[c + 1].
    C without step 1: "precondition not satisfied" on the call of B, and "postcondition not satisfied" on
    order[slot(order, j)] == j and on the bucket clause. Without step 3: only the bucket clause.
    D without the edge test in step 1: x - 1 gives "possible arithmetic underflow/overflow"; x + 1 gives
    "precondition not satisfied" on w.start and on the call of scan, since in the last row there is no such
    cell. With x + 1 guarded in the last row only: "postcondition not satisfied" on scan_row's cost clause.
    In every other row the cell after column 63 exists, but it is the first cell of the next row.
    If hi is the start of the last cell and not its end: "assertion failed" on step 5's exact claim.
    D without one part of step 3: no "same": "postcondition not satisfied" on scan's same clause, and a
    second failure that depends on how you wrote the other invariants. Over w: the same message on its exact
    clause. Over old(w): "precondition not satisfied" on w.entry and "assertion failed" on "order contains
    j". The rest is alike for both. No w.wf(): "assertion failed" on "not in out yet" and "precondition not
    satisfied" on w.within. No cost: "postcondition not satisfied" on scan's cost clause. No "old entries
    before lo": "assertion failed" on "not in out yet".
    D without one part of step 4: no `broadcast use`, or one written before the loop: "invariant not
    satisfied at end of loop body" on the exact invariant. No "order contains j": "precondition not
    satisfied" on w.within, and that invariant message on the exact invariant. No "not in out yet": the
    invariant message on no_duplicates. No "no other index at k", or i not skipped: the invariant message
    on the exact invariant. So when the exact invariant fails, check the `broadcast use` first.
    D without step 5's first part: "precondition not satisfied" on the call of scan. With only one of the
    two lemmas in its second part: "assertion failed" on the exact claim.
    E without A's lemma, or with only row y searched: "assertion failed" on the exact claim. With row y
    before row y - 1: "precondition not satisfied" on the second scan_row. All of order scanned
    in place of the block, with lemma_slot in the join: "postcondition not satisfied" on the cost
    clause, and on nothing else.
*/
// BEGIN SPEC
pub mod world {
    use vstd::prelude::*;

    pub const CELL: u32 = 16;  // side of a square cell, in world units
    pub const GW: u32 = 64;  // cells per row
    pub const GH: u32 = 48;  // rows
    pub const NC: usize = 3072;  // number of cells, GW * GH

    // column and row of the cell of point p, and the cell's number
    pub open spec fn cell_x(p: (u32, u32)) -> int {
        p.0 as int / CELL as int
    }

    pub open spec fn cell_y(p: (u32, u32)) -> int {
        p.1 as int / CELL as int
    }

    pub open spec fn cell_of(p: (u32, u32)) -> int {
        cell_y(p) * GW + cell_x(p)
    }

    // order lists the indices of the points ps bucket by bucket; bucket c is
    // order[starts[c] .. starts[c + 1]].
    pub open spec fn is_grid(ps: Seq<(u32, u32)>, starts: Seq<usize>, order: Seq<usize>) -> bool {
        // every point lies in the world
        &&& forall|j: int| 0 <= j < ps.len() ==> (#[trigger] ps[j]).0 < GW * CELL && ps[j].1 < GH * CELL
        // starts cuts order into NC ranges, one after the other (a range can be empty)
        &&& starts.len() == NC + 1
        &&& starts[0] == 0
        &&& starts[NC as int] == order.len()
        &&& forall|a: int, b: int| 0 <= a <= b <= NC ==> starts[a] <= starts[b]
        // order lists every index exactly once
        &&& forall|j: usize| #[trigger] order.contains(j) <==> j < ps.len()
        &&& order.no_duplicates()
        // the entries of range c are the points of cell c
        &&& forall|c: int, k: int| 0 <= c < NC && starts[c] <= k < starts[c + 1]
                ==> #[trigger] in_cell(ps, order, k, c)
    }

    // the entry at position k of order is a point of cell c
    pub open spec fn in_cell(ps: Seq<(u32, u32)>, order: Seq<usize>, k: int, c: int) -> bool {
        cell_of(ps[order[k] as int]) == c
    }

    // the square of the distance between p and q
    pub open spec fn dist2(p: (u32, u32), q: (u32, u32)) -> int {
        (p.0 - q.0) * (p.0 - q.0) + (p.1 - q.1) * (p.1 - q.1)
    }

    pub struct World {
        pos: Vec<(u32, u32)>,
        starts: Vec<usize>,
        order: Vec<usize>,
        reads: Ghost<int>,  // how many calls have looked at points
    }

    impl World {
        pub closed spec fn ps(&self) -> Seq<(u32, u32)> {
            self.pos@
        }

        pub closed spec fn starts(&self) -> Seq<usize> {
            self.starts@
        }

        pub closed spec fn order(&self) -> Seq<usize> {
            self.order@
        }

        pub closed spec fn cost(&self) -> int {
            self.reads@
        }

        pub open spec fn wf(&self) -> bool {
            is_grid(self.ps(), self.starts(), self.order())
        }

        // the points and the grid are those of w (the counter may differ)
        pub open spec fn same(&self, w: &World) -> bool {
            self.ps() == w.ps() && self.starts() == w.starts() && self.order() == w.order()
        }

        // reading the grid: free
        pub fn start(&self, c: usize) -> (k: usize)
            requires c < self.starts().len(),
            ensures k == self.starts()[c as int],
        {
            self.starts[c]
        }

        pub fn entry(&self, k: usize) -> (j: usize)
            requires k < self.order().len(),
            ensures j == self.order()[k as int],
        {
            self.order[k]
        }

        // looking at points: each call adds 1 to the cost
        pub fn cell_xy(&mut self, i: usize) -> (c: (u32, u32))
            requires i < old(self).ps().len(),
            ensures
                c.0 == cell_x(old(self).ps()[i as int]),
                c.1 == cell_y(old(self).ps()[i as int]),
                final(self).same(old(self)),
                final(self).cost() == old(self).cost() + 1,
        {
            proof { self.reads@ = self.reads@ + 1; }
            (self.pos[i].0 / CELL, self.pos[i].1 / CELL)
        }

        pub fn within(&mut self, i: usize, j: usize, r: u32) -> (b: bool)
            requires
                old(self).wf(),
                i < old(self).ps().len(),
                j < old(self).ps().len(),
                r <= CELL,
            ensures
                b <==> dist2(old(self).ps()[i as int], old(self).ps()[j as int]) <= r * r,
                final(self).same(old(self)),
                final(self).cost() == old(self).cost() + 1,
        {
            proof { self.reads@ = self.reads@ + 1; }
            let (p, q, s) = (self.pos[i], self.pos[j], r as i64);
            let (dx, dy) = (p.0 as i64 - q.0 as i64, p.1 as i64 - q.1 as i64);
            assert(0 <= dx * dx <= 1024 * 1024 && 0 <= dy * dy <= 1024 * 1024 && 0 <= s * s <= 256)
                by (nonlinear_arith)
                requires -1024 <= dx <= 1024, -1024 <= dy <= 1024, 0 <= s <= 16;
            dx * dx + dy * dy <= s * s
        }
    }
}

use world::{CELL, GW, GH, NC, World, cell_x, cell_y, cell_of, dist2, is_grid, in_cell};

// the number of indices in the bucket of the cell in column x, row y; 0 outside the world
spec fn bucket_size(starts: Seq<usize>, x: int, y: int) -> int {
    if 0 <= x < GW && 0 <= y < GH {
        starts[y * GW + x + 1] - starts[y * GW + x]
    } else {
        0
    }
}

// ... in the buckets of that cell and of its left and right neighbours
spec fn row_size(starts: Seq<usize>, x: int, y: int) -> int {
    bucket_size(starts, x - 1, y) + bucket_size(starts, x, y) + bucket_size(starts, x + 1, y)
}

// ... in the 3 x 3 block of buckets around that cell
spec fn block_size(starts: Seq<usize>, x: int, y: int) -> int {
    row_size(starts, x, y - 1) + row_size(starts, x, y) + row_size(starts, x, y + 1)
}

fn neighbors(w: &mut World, i: usize, r: u32) -> (out: Vec<usize>)
    requires
        old(w).wf(),
        i < old(w).ps().len(),
        r <= CELL,
    ensures
        forall|j: usize| #[trigger] out@.contains(j) <==> j < old(w).ps().len() && j != i
            && dist2(old(w).ps()[i as int], old(w).ps()[j as int]) <= r * r,
        out@.no_duplicates(),
        final(w).same(old(w)),
        final(w).cost() <= old(w).cost() + 1 + block_size(
            old(w).starts(),
            cell_x(old(w).ps()[i as int]),
            cell_y(old(w).ps()[i as int]),
        ),
// END SPEC
{
    let ghost p = w.ps()[i as int];
    let (x, y) = w.cell_xy(i);
    let mut out: Vec<usize> = Vec::new();
    if y > 0 {
        scan_row(w, i, r, x, y - 1, &mut out);
    }
    scan_row(w, i, r, x, y, &mut out);
    if y + 1 < GH {
        scan_row(w, i, r, x, y + 1, &mut out);
    }
    proof {
        assert forall|j: usize| #[trigger] out@.contains(j) <==> j < w.ps().len() && j != i
            && dist2(p, w.ps()[j as int]) <= r * r by {
            if j < w.ps().len() && dist2(p, w.ps()[j as int]) <= r * r {
                lemma_near_cells(p, w.ps()[j as int], r as int);
            }
        }
    }
    out
}

// Supports the milestones: the position of j in order (meaningful when order contains j).
spec fn slot(order: Seq<usize>, j: usize) -> int {
    order.index_of(j)
}

// MILESTONE (optional: change or delete)
// Two points at most r <= CELL apart lie in the same cell or in cells that touch.
proof fn lemma_near_cells(p: (u32, u32), q: (u32, u32), r: int)
    requires
        dist2(p, q) <= r * r,
        0 <= r <= CELL,
    ensures
        -1 <= cell_x(q) - cell_x(p) <= 1,
        -1 <= cell_y(q) - cell_y(p) <= 1,
{
    let dx = p.0 - q.0;
    let dy = p.1 - q.1;
    assert(-r <= dx <= r && -r <= dy <= r) by (nonlinear_arith)
        requires dx * dx + dy * dy <= r * r, 0 <= r;
}

// MILESTONE (optional: change or delete)
// starts[0], ..., starts[n] cut the positions from starts[0] to starts[n] into n ranges: k is in one.
proof fn lemma_find_range(starts: Seq<usize>, k: int, n: int) -> (c: int)
    requires
        0 <= n < starts.len(),
        starts[0] <= k < starts[n],
    ensures
        0 <= c < n,
        starts[c] <= k < starts[c + 1],
    decreases n,
{
    if starts[n - 1] <= k { n - 1 } else { lemma_find_range(starts, k, n - 1) }
}

// MILESTONE (optional: change or delete)
// Every j < n stands in the bucket of its own cell.
proof fn lemma_slot(ps: Seq<(u32, u32)>, starts: Seq<usize>, order: Seq<usize>, j: usize)
    requires
        is_grid(ps, starts, order),
        j < ps.len(),
    ensures
        0 <= slot(order, j) < order.len(),
        order[slot(order, j)] == j,
        starts[cell_of(ps[j as int])] <= slot(order, j) < starts[cell_of(ps[j as int]) + 1],
{
    assert(order.contains(j));
    let k = slot(order, j);
    let c = lemma_find_range(starts, k, NC as int);
    assert(in_cell(ps, order, k, c));
}

// MILESTONE (optional: change or delete)
// Add to out the neighbours of i whose cell is in row y. x is the column of i's cell, and out holds only
// points of earlier rows so far.
fn scan_row(w: &mut World, i: usize, r: u32, x: u32, y: u32, out: &mut Vec<usize>)
    requires
        old(w).wf(),
        i < old(w).ps().len(),
        r <= CELL,
        x == cell_x(old(w).ps()[i as int]),
        y < GH,
        old(out)@.no_duplicates(),
        forall|j: usize| #[trigger] old(out)@.contains(j) ==>
            j < old(w).ps().len() && cell_y(old(w).ps()[j as int]) < y,
    ensures
        final(w).same(old(w)),
        final(w).cost() <= old(w).cost() + row_size(old(w).starts(), x as int, y as int),
        final(out)@.no_duplicates(),
        forall|j: usize| #[trigger] final(out)@.contains(j) <==> old(out)@.contains(j) || (
            j < old(w).ps().len() && j != i && cell_y(old(w).ps()[j as int]) == y
            && dist2(old(w).ps()[i as int], old(w).ps()[j as int]) <= r * r),
{
    let xlo = if x > 0 { x - 1 } else { x };
    let xhi = if x + 1 < GW { x + 1 } else { x };
    // WHY: cells with consecutive numbers have adjacent buckets, so one range covers all of them.
    let lo = w.start((y * GW + xlo) as usize);
    let hi = w.start((y * GW + xhi + 1) as usize);
    let ghost p = w.ps()[i as int];
    proof {
        assert forall|j: usize| #[trigger] old(out)@.contains(j) implies slot(w.order(), j) < lo by {
            lemma_slot(w.ps(), w.starts(), w.order(), j);
        }
    }
    scan(w, i, r, lo, hi, out);
    proof {
        assert forall|j: usize| #[trigger] out@.contains(j) <==> old(out)@.contains(j) || (
            j < w.ps().len() && j != i && cell_y(w.ps()[j as int]) == y
            && dist2(p, w.ps()[j as int]) <= r * r) by {
            if j < w.ps().len() && dist2(p, w.ps()[j as int]) <= r * r {
                lemma_near_cells(p, w.ps()[j as int], r as int);
                lemma_slot(w.ps(), w.starts(), w.order(), j);
            }
        }
    }
}

// The same in terms of positions only: add to out the neighbours of i that stand in order[lo..hi].
fn scan(w: &mut World, i: usize, r: u32, lo: usize, hi: usize, out: &mut Vec<usize>)
    requires
        old(w).wf(),
        i < old(w).ps().len(),
        r <= CELL,
        lo <= hi <= old(w).order().len(),
        old(out)@.no_duplicates(),
        forall|j: usize| #[trigger] old(out)@.contains(j) ==> slot(old(w).order(), j) < lo,
    ensures
        final(w).same(old(w)),
        final(w).cost() <= old(w).cost() + (hi - lo),
        final(out)@.no_duplicates(),
        forall|j: usize| #[trigger] final(out)@.contains(j) <==> old(out)@.contains(j) || (
            j < old(w).ps().len() && j != i && lo <= slot(old(w).order(), j) < hi
            && dist2(old(w).ps()[i as int], old(w).ps()[j as int]) <= r * r),
{
    for k in lo..hi
        invariant
            w.wf(),
            w.same(old(w)),
            i < w.ps().len(),
            r <= CELL,
            hi <= w.order().len(),
            w.cost() <= old(w).cost() + (k - lo),
            out@.no_duplicates(),
            forall|j: usize| #[trigger] old(out)@.contains(j) ==> slot(w.order(), j) < lo,
            forall|j: usize| #[trigger] out@.contains(j) <==> old(out)@.contains(j) || (
                j < w.ps().len() && j != i && lo <= slot(w.order(), j) < k
                && dist2(w.ps()[i as int], w.ps()[j as int]) <= r * r),
    {
        broadcast use vstd::seq_lib::group_seq_properties;
        let j = w.entry(k);
        assert(w.order().contains(j));
        assert(!out@.contains(j));
        if j != i && w.within(i, j, r) {
            out.push(j);
        }
        proof {
            assert forall|a: usize| a < w.ps().len() && slot(w.order(), a) == k implies a == j by {
                assert(w.order().contains(a));
            }
        }
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Everything about "which j have been looked at" is easier in positions of order than in cells: the
    list is exact for the positions scanned so far, and slot(order, j) is the position of j (R4). So
    write W1's helper for positions, and use the milestones only to translate between a row of
    cells and a range of positions (R8, W2).
H2. lemma_slot chains R4 (order contains j, so slot is its position), lemma_find_range (some range c
    holds that position) and in_cell (R5: so c is the cell of j).
    scan's exact invariant: in out are the old entries, and the j != i near i with
    lo <= slot(order, j) < k. Old entries have slot < lo, so the entry at k is new. After the pass,
    slot(order, a) == k has to give a == j: order[slot(order, a)] == a, and order[k] == j.
    scan_row: old entries lie in rows < y, so lemma_slot puts them before starts[y * GW + xlo]. A near j in
    row y has a column in xlo..=xhi (lemma_near_cells), so lemma_slot puts it in lo..hi.
    neighbors: a near j lies in row y - 1, y or y + 1 (lemma_near_cells).
H3. lemma_near_cells, with dx = p.0 - q.0 and dy = p.1 - q.1:
        assert(-r <= dx <= r && -r <= dy <= r) by (nonlinear_arith)
            requires dx * dx + dy * dy <= r * r, 0 <= r;
    lemma_find_range: if starts[n - 1] <= k { n - 1 } else { lemma_find_range(starts, k, n - 1) }
    scan's requires about the old list:
        forall|j: usize| #[trigger] old(out)@.contains(j) ==> slot(old(w).order(), j) < lo
    scan's exact invariant (its ensures is the same with hi for k):
        forall|j: usize| #[trigger] out@.contains(j) <==> old(out)@.contains(j) || (
            j < w.ps().len() && j != i && lo <= slot(w.order(), j) < k
            && dist2(w.ps()[i as int], w.ps()[j as int]) <= r * r)
    scan's body, before the push (the first line stands inside the loop):
        broadcast use vstd::seq_lib::group_seq_properties;
        let j = w.entry(k);
        assert(w.order().contains(j));
        assert(!out@.contains(j));
    scan's body, after the push:
        assert forall|a: usize| a < w.ps().len() && slot(w.order(), a) == k implies a == j by {
            assert(w.order().contains(a)); }
    scan_row: lo = w.start((y * GW + xlo) as usize), hi = w.start((y * GW + xhi + 1) as usize).
*/
