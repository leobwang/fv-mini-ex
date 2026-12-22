// H154 | Spatial hash by counting sort: every particle in exactly one bucket | 1.5-2 h | 2-D to flat cell index, histogram + exclusive scan, scatter with a cursor per bucket, prefix lemmas by recursion, block-by-block invariant, broadcast use, no_duplicates + coverage
// GOAL
//   The broad phase of a physics engine is the cheap first pass that lists the pairs of particles
//   that may touch, before any exact test. A uniform grid makes it fast: sort the particles by
//   grid cell, then compare each one only with those in nearby cells. This exercise is that sort.
//   A particle is a point p = (x, y) with u32 coordinates in world units. The world is GW columns
//   by GH rows of square cells of side CELL; in_world(p) says x < GW * CELL and y < GH * CELL.
//   Points outside are excluded by `requires`: nothing is clamped or wrapped. Cells are numbered
//   row by row: cell_of(p) = (y / CELL) * GW + x / CELL, a number below NC = GW * GH. For example
//   (70, 35) has x / 16 == 4 and y / 16 == 2, so its cell is 2 * 64 + 4 == 132.
//   build_grid is the counting sort of a uniform-grid spatial hash. For the points ps (at most
//   2^20 = 0x10_0000 of them) it returns two arrays (starts, order):
//     order    the indices 0 .. ps.len() - 1, grouped by cell;
//     starts   the indices of the points in cell c are order[starts[c]], order[starts[c] + 1], …,
//              up to but not including order[starts[c + 1]]: this block is the bucket of c.
//   The frozen grid_ok pins both exactly. count_below(ps, c) is the number of points whose cell is
//   below c, and starts[c] equals it for 0 <= c <= NC (so starts has NC + 1 entries).
//   members(ps, c) lists the indices of the points in cell c, in increasing order, and the bucket
//   of c equals it. With ps = [(70, 35), (0, 0), (79, 32)] the cells are 132, 0, 132, so
//   order == [1, 0, 2], starts[0] == 0, starts[1] == … == starts[132] == 1, starts[133] == 3.
//   Then prove exactly_one_bucket: whenever grid_ok holds, no index occurs twice in order and
//   every index of a point occurs. So each particle is in exactly one bucket.
//
// GUIDE
//   Entries R1–R11 and W1–W2: one per construct, each an experiment (toggle its step, see the
//   error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The functions below have a SKELETON: the order in which those entries are used (the first one
//   also plans four of the five milestones).
//   To try a checkpoint, copy this file, edit the copy, and run `tools/check-file <copy>`.

use vstd::prelude::*;

verus! {

/* SKELETON · build_grid
  Given, already proved, below exactly_one_bucket: fn cell(p) computes cell_of(p) in exec code;
  lemma_count_mono: count_below(ps, c) grows with c; lemma_count_ends: it is 0 at c = 0, ps.len()
  at c = NC, and never more than ps.len(). Do four milestones first:
  A. lemma_bucket_size: the starts of c and c + 1 are |members(ps, c)| apart. Recursion on
     ps.drop_last(): count_below and members peel off the same point.                        R2
  B. lemma_room: the first i points put at most |members(ps, c)| indices into bucket c, and
     fewer than that when point i itself belongs to c. Recursion until i == ps.len(), with one
     `=~=` assert in each branch.                                                            R3
  C. lemma_members: every entry of members(ps, c) is the index of a point in cell c, entries
     increase, and every point of cell c is listed. A broadcast lemma, the recursive call, and
     the unfolding of members written as an equation.                                        R4
  D. bucket_starts, two loops. Histogram: size[c] == |members of the first i points in c|, plus
     size[c] <= i so that + 1 cannot overflow (R1 in the body, the full-prefix assert after the
     loop). Exclusive scan: push 0, then for c in 0..NC add size[c] to a running total and push
     it. Invariants: total == count_below(ps@, c), and every start pushed so far is right. They
     hold at c == 0 only because count_below(ps@, 0) == 0: call lemma_count_ends before this
     loop. In the body, lemma A moves the total to c + 1, and lemma_count_ends at c + 1 bounds
     it (restate ps.len() <= 0x10_0000 in this loop).                                     R1 W1
  E. build_grid itself.
  1. starts from D. cursor, a clone of starts: cursor[c] is the next free position in the
     bucket of c. order: n zeros.                                                            R5
  2. One loop over the points, for i in 0..n. Invariants by role:
       restated     n == ps.len(); every point is in the world; starts[c] == count_below(ps@, c)
       lengths      of cursor and of order
       cursor       cursor[c] is starts[c] plus the number of members of c among the first i points
       blocks       for every c, the filled part of its bucket, from starts[c] up to cursor[c],
                    equals the members of c among the first i points; trigger cursor[c]       R8
     Before the loop every filled part is empty. That still needs an assert forall: a block is
     only known to be empty once starts[c] <= order.len() is known (lemma_count_ends).    R6 R9
  3. Body: c = cell(ps[i]), at = cursor[c]. Before writing, show at < n: the R1 step, then
     lemma B and lemma A at c, then lemma_count_ends at c + 1. Write order[at] = i, bump
     cursor[c].                                                                           R1 W1
  4. Still in the body: an assert forall over all cells d that states the blocks invariant for
     i + 1. The block of c grew by a push; the block of any other d must not contain `at` (R7).
     First show that d's block ends inside d's own bucket, and that this bucket lies inside
     order (step 3's lemmas again, now about d). Then show that the buckets of d and c do not
     overlap: lemma_count_mono, in two cases; choose its arguments. Nothing else is needed:
     Verus compares the two sequences entry by entry.                                     R7 R9
  5. After the loop: the prefix of length n is all of ps@; for every c, lemma A gives
     cursor[c] == starts[c + 1] (assert it), so the filled part is the whole bucket.      R1 R9
  Checkpoints. Verus stops after a few errors in one function or loop and then says "not all
  errors may have been reported": an error named here can be missing from the list, with a later
  one in its place.
  In build_grid: without the assert forall of step 2, "invariant not satisfied before loop" on
  the blocks invariant. Without any one of step 3's three lemma calls, "precondition not
  satisfied" at order.set, and one or both of "possible arithmetic underflow/overflow" at at + 1
  and "assertion failed" on step 4's assert forall. Without the R1 step, "invariant not
  satisfied at end of loop body" on the cursor invariant, and "assertion failed" on step 4's
  assert forall. Without the whole step 4, "invariant not satisfied at end of loop body" on the
  blocks invariant; without any one of its lemma calls, or with cursor[c] not bumped, "assertion
  failed" on its assert forall. With the trigger moved
  from cursor[c] to members(ps@.take(i as int), c), or with no trigger there at all, "loop
  invariant not satisfied" at the loop's exit, and "assertion failed" on the asserts of steps 4
  and 5. Without step 5's assert forall, "postcondition not satisfied" on grid_ok (✘ on the
  subrange clause).
  In A, B or C without the recursive call: "postcondition not satisfied". In C without the
  broadcast lemma: the same, on the `contains` clause only (✘ on contains(i)). In D without
  size[c] <= i: "possible arithmetic underflow/overflow" on size[c] + 1. Without the
  lemma_count_ends call before the scan loop: "invariant not satisfied before loop" on total
  and on the pushed starts. Without the one in its body: "possible arithmetic
  underflow/overflow" on total + size[c]. Without the lemma A call: that, and "invariant not
  satisfied at end of loop body" on total == count_below(..).
*/
// BEGIN SPEC
const CELL: u32 = 16;  // side of a square cell, in world units
const GW: u32 = 64;    // cells per row
const GH: u32 = 48;    // rows
const NC: usize = (GW * GH) as usize;  // number of cells

spec fn in_world(p: (u32, u32)) -> bool {
    p.0 < GW * CELL && p.1 < GH * CELL
}

spec fn cell_of(p: (u32, u32)) -> int {
    (p.1 / CELL) * GW + p.0 / CELL
}

spec fn count_below(ps: Seq<(u32, u32)>, c: int) -> nat
    decreases ps.len(),
{
    if ps.len() == 0 {
        0
    } else {
        count_below(ps.drop_last(), c) + if cell_of(ps.last()) < c { 1nat } else { 0nat }
    }
}

spec fn members(ps: Seq<(u32, u32)>, c: int) -> Seq<usize>
    decreases ps.len(),
{
    if ps.len() == 0 {
        Seq::empty()
    } else if cell_of(ps.last()) == c {
        members(ps.drop_last(), c).push((ps.len() - 1) as usize)
    } else {
        members(ps.drop_last(), c)
    }
}

spec fn grid_ok(ps: Seq<(u32, u32)>, starts: Seq<usize>, order: Seq<usize>) -> bool {
    &&& ps.len() <= 0x10_0000
    &&& forall|i: int| 0 <= i < ps.len() ==> in_world(#[trigger] ps[i])
    &&& starts.len() == NC + 1
    &&& forall|c: int| 0 <= c <= NC ==> #[trigger] starts[c] == count_below(ps, c)
    &&& order.len() == ps.len()
    &&& forall|c: int| 0 <= c < NC ==>
            order.subrange(starts[c] as int, starts[c + 1] as int) == #[trigger] members(ps, c)
}

fn build_grid(ps: &Vec<(u32, u32)>) -> (g: (Vec<usize>, Vec<usize>))
    requires
        ps.len() <= 0x10_0000,
        forall|i: int| 0 <= i < ps.len() ==> in_world(#[trigger] ps[i]),
    ensures
        grid_ok(ps@, g.0@, g.1@),
// END SPEC
{
    let n = ps.len();
    let starts = bucket_starts(ps);
    let mut cursor = starts.clone();
    let mut order: Vec<usize> = vec![0usize; n];
    assert forall|c: int| 0 <= c < NC implies
        order@.subrange(starts[c] as int, #[trigger] cursor[c] as int) == members(ps@.take(0), c) by {
        lemma_count_ends(ps@, c);
    }
    for i in 0..n
        invariant
            n == ps.len(),
            forall|j: int| 0 <= j < n ==> in_world(#[trigger] ps[j]),
            forall|c: int| 0 <= c <= NC ==> #[trigger] starts[c] == count_below(ps@, c),
            cursor.len() == NC + 1,
            order.len() == n,
            forall|c: int| 0 <= c < NC ==>
                #[trigger] cursor[c] == starts[c] + members(ps@.take(i as int), c).len(),
            // WHY: the trigger is cursor[c]; a trigger that mentions the `for` variable i does not work
            forall|c: int| 0 <= c < NC ==>
                order@.subrange(starts[c] as int, #[trigger] cursor[c] as int) == members(ps@.take(i as int), c),
    {
        let c = cell(ps[i]);
        let at = cursor[c];
        proof {
            assert(ps@.take(i + 1).drop_last() =~= ps@.take(i as int));
            lemma_room(ps@, i as int, c as int);
            lemma_bucket_size(ps@, c as int);
            lemma_count_ends(ps@, c + 1);
        }
        order.set(at, i);
        cursor.set(c, at + 1);
        assert forall|d: int| 0 <= d < NC implies
            order@.subrange(starts[d] as int, #[trigger] cursor[d] as int) == members(ps@.take(i + 1), d) by {
            lemma_room(ps@, i as int, d);
            lemma_bucket_size(ps@, d);
            lemma_count_ends(ps@, d + 1);
            if d < c {
                lemma_count_mono(ps@, d + 1, c as int);
            } else if d > c {
                lemma_count_mono(ps@, c + 1, d);
            }
        }
    }
    assert(ps@.take(n as int) =~= ps@);
    assert forall|c: int| 0 <= c < NC implies
        order@.subrange(starts[c] as int, starts[c + 1] as int) == #[trigger] members(ps@, c) by {
        lemma_bucket_size(ps@, c);
        assert(cursor[c] == starts[c + 1]);
    }
    (starts, order)
}

/* SKELETON · exactly_one_bucket
  F. Milestone lemma_find_bucket: a position j below the start of cell d lies in the bucket of
     some cell c < d; return that c. Walk down from d.                                      R10
  1. lemma_count_ends at NC: every position j < order.len() is below count_below(ps, NC).
  2. No duplicates: an assert forall over two positions j1 != j2. Find the cell c1 of j1 and c2
     of j2 (F), call lemma C at both, and say which entry of members(ps, c1) order[j1] is, and
     the same for j2. If the two entries were equal, their points would have the same cell, so
     c1 == c2, and entries of one bucket increase: a contradiction. The verifier does this last
     part.                                                                               R6 W2
  3. Coverage: an assert forall over i. Its cell is c = cell_of(ps[i as int]). Lemma C says
     members(ps, c) contains i: assert that. Lemma A and lemma_count_ends at c + 1 place the
     bucket of c inside order, and then order contains i too.                           R6 R11
  Checkpoints. Without step 1, "precondition not satisfied" at both lemma_find_bucket calls.
  Without either "which entry" assert, or without either lemma C call in step 2, "assertion
  failed" on step 2's assert forall. Without the `contains` assert, or without lemma A or
  lemma_count_ends in step 3, "assertion failed" on step 3's assert forall; without lemma C
  there, "assertion failed" on the `contains` assert. In F without lemma_count_ends: "could not
  prove termination" at the recursive call, together with "postcondition not satisfied" on both
  clauses (if you test j < count_below(ps, d - 1) first), or "precondition not satisfied" on
  0 <= d (if you test count_below(ps, d - 1) <= j first).
*/
// BEGIN SPEC
proof fn exactly_one_bucket(ps: Seq<(u32, u32)>, starts: Seq<usize>, order: Seq<usize>)
    requires
        grid_ok(ps, starts, order),
    ensures
        order.no_duplicates(),
        forall|i: usize| i < ps.len() ==> #[trigger] order.contains(i),
// END SPEC
{
    lemma_count_ends(ps, NC as int);
    assert forall|j1: int, j2: int| 0 <= j1 < order.len() && 0 <= j2 < order.len() && j1 != j2
        implies order[j1] != order[j2] by {
        let c1 = lemma_find_bucket(ps, j1, NC as int);
        let c2 = lemma_find_bucket(ps, j2, NC as int);
        lemma_members(ps, c1);
        lemma_members(ps, c2);
        assert(order[j1] == members(ps, c1)[j1 - starts[c1]]);
        assert(order[j2] == members(ps, c2)[j2 - starts[c2]]);
    }
    assert forall|i: usize| i < ps.len() implies #[trigger] order.contains(i) by {
        let c = cell_of(ps[i as int]);
        lemma_members(ps, c);
        lemma_count_ends(ps, c + 1);
        lemma_bucket_size(ps, c);
        assert(members(ps, c).contains(i));
    }
}

// ---- given (already proved; change them if you like) ----------------------------------------

// The cell of a point, computed in exec code.
fn cell(p: (u32, u32)) -> (c: usize)
    requires
        in_world(p),
    ensures
        c == cell_of(p),
        c < NC,
{
    ((p.1 / CELL) * GW + p.0 / CELL) as usize
}

// A larger cell number has at least as many points below it.
proof fn lemma_count_mono(ps: Seq<(u32, u32)>, c: int, d: int)
    requires
        c <= d,
    ensures
        count_below(ps, c) <= count_below(ps, d),
    decreases ps.len(),
{
    if ps.len() > 0 {
        lemma_count_mono(ps.drop_last(), c, d);
    }
}

// No point lies below cell 0, all of them lie below cell NC, and no count exceeds ps.len().
proof fn lemma_count_ends(ps: Seq<(u32, u32)>, c: int)
    requires
        forall|i: int| 0 <= i < ps.len() ==> in_world(#[trigger] ps[i]),
    ensures
        count_below(ps, c) <= ps.len(),
        count_below(ps, 0) == 0,
        count_below(ps, NC as int) == ps.len(),
    decreases ps.len(),
{
    if ps.len() > 0 {
        lemma_count_ends(ps.drop_last(), c);
    }
}

// MILESTONE (optional: change or delete)
// Bucket c is exactly as long as the gap between two neighbouring starts.
proof fn lemma_bucket_size(ps: Seq<(u32, u32)>, c: int)
    ensures
        count_below(ps, c + 1) == count_below(ps, c) + members(ps, c).len(),
    decreases ps.len(),
{
    if ps.len() > 0 {
        lemma_bucket_size(ps.drop_last(), c);
    }
}

// MILESTONE (optional: change or delete)
// The first i points fill at most the whole bucket c, and leave room when point i belongs to it.
proof fn lemma_room(ps: Seq<(u32, u32)>, i: int, c: int)
    requires
        0 <= i <= ps.len(),
    ensures
        members(ps.take(i), c).len() <= members(ps, c).len(),
        i < ps.len() && cell_of(ps[i]) == c ==> members(ps.take(i), c).len() < members(ps, c).len(),
    decreases ps.len(),
{
    if i == ps.len() {
        assert(ps.take(i) =~= ps);
    } else {
        assert(ps.take(i) =~= ps.drop_last().take(i));
        lemma_room(ps.drop_last(), i, c);
    }
}

// MILESTONE (optional: change or delete)
// What members(ps, c) holds: only points of cell c, in increasing order, and all of them.
proof fn lemma_members(ps: Seq<(u32, u32)>, c: int)
    requires
        ps.len() <= 0x10_0000,
    ensures
        forall|k: int| 0 <= k < members(ps, c).len() ==>
            #[trigger] members(ps, c)[k] < ps.len() && cell_of(ps[members(ps, c)[k] as int]) == c,
        forall|j: int, k: int| 0 <= j < k < members(ps, c).len() ==> members(ps, c)[j] < members(ps, c)[k],
        forall|i: usize| i < ps.len() && cell_of(ps[i as int]) == c ==> #[trigger] members(ps, c).contains(i),
    decreases ps.len(),
{
    broadcast use vstd::seq_lib::lemma_seq_contains_after_push;

    if ps.len() > 0 {
        lemma_members(ps.drop_last(), c);
        assert(members(ps, c) == members(ps.drop_last(), c)
            || members(ps, c) == members(ps.drop_last(), c).push((ps.len() - 1) as usize));
    }
}

// MILESTONE (optional: change or delete)
// Histogram, then exclusive scan: starts[c] is the number of points in the cells before c.
fn bucket_starts(ps: &Vec<(u32, u32)>) -> (starts: Vec<usize>)
    requires
        ps.len() <= 0x10_0000,
        forall|i: int| 0 <= i < ps.len() ==> in_world(#[trigger] ps[i]),
    ensures
        starts.len() == NC + 1,
        forall|c: int| 0 <= c <= NC ==> #[trigger] starts[c] == count_below(ps@, c),
{
    let mut size: Vec<usize> = vec![0usize; NC];
    for i in 0..ps.len()
        invariant
            forall|j: int| 0 <= j < ps.len() ==> in_world(#[trigger] ps[j]),
            size.len() == NC,
            forall|c: int| 0 <= c < NC ==> #[trigger] size[c] == members(ps@.take(i as int), c).len(),
            forall|c: int| 0 <= c < NC ==> #[trigger] size[c] <= i,
    {
        assert(ps@.take(i + 1).drop_last() =~= ps@.take(i as int));
        let c = cell(ps[i]);
        size.set(c, size[c] + 1);
    }
    assert(ps@.take(ps.len() as int) =~= ps@);
    let mut starts: Vec<usize> = Vec::new();
    let mut total: usize = 0;
    starts.push(0);
    proof { lemma_count_ends(ps@, 0); }
    for c in 0..NC
        invariant
            ps.len() <= 0x10_0000,
            forall|j: int| 0 <= j < ps.len() ==> in_world(#[trigger] ps[j]),
            size.len() == NC,
            forall|d: int| 0 <= d < NC ==> #[trigger] size[d] == members(ps@, d).len(),
            starts.len() == c + 1,
            total == count_below(ps@, c as int),
            forall|d: int| 0 <= d <= c ==> #[trigger] starts[d] == count_below(ps@, d),
    {
        proof {
            lemma_bucket_size(ps@, c as int);
            lemma_count_ends(ps@, c + 1);
        }
        total = total + size[c];
        starts.push(total);
    }
    starts
}

// MILESTONE (optional: change or delete)
// Every position j below the start of cell d lies in the bucket of one cell c < d.
proof fn lemma_find_bucket(ps: Seq<(u32, u32)>, j: int, d: int) -> (c: int)
    requires
        forall|i: int| 0 <= i < ps.len() ==> in_world(#[trigger] ps[i]),
        0 <= d,
        0 <= j < count_below(ps, d),
    ensures
        0 <= c < d,
        count_below(ps, c) <= j < count_below(ps, c + 1) <= ps.len(),
    decreases d,
{
    lemma_count_ends(ps, d);
    if j < count_below(ps, d - 1) {
        lemma_find_bucket(ps, j, d - 1)
    } else {
        d - 1
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Count, scan, scatter. Prove the counting facts about members and count_below first (A, B:
    R2, R3), then bucket_starts (D). In the scatter loop think of all buckets at once: each has a
    filled part, and one write changes one of them (R7). exactly_one_bucket uses only grid_ok:
    go from a position to its bucket (F: R10) and from an index to its cell (R11).
H2. Lemmas A, B: one recursive call on ps.drop_last(), and in B the asserts ps.take(i) =~= ps and
    ps.take(i) =~= ps.drop_last().take(i) (R3). Lemma C: R4 with (ps.len() - 1) as usize pushed.
    F: compare j with count_below(ps, d - 1) and either recurse or return d - 1. Blocks invariant:
    order@.subrange(starts[c] as int, cursor[c] as int) == members(ps@.take(i as int), c), with
    #[trigger] on cursor[c] (R8). For a cell d != c the write at `at` is outside d's block since
    starts[d + 1] <= starts[c] (d < c) or starts[c + 1] <= starts[d] (d > c).
H3. bucket_starts (D), the invariant of the histogram loop, for i in 0..ps.len():
        forall|j: int| 0 <= j < ps.len() ==> in_world(#[trigger] ps[j]), size.len() == NC,
        forall|c: int| 0 <= c < NC ==> #[trigger] size[c] == members(ps@.take(i as int), c).len(),
        forall|c: int| 0 <= c < NC ==> #[trigger] size[c] <= i,
    after it: assert(ps@.take(ps.len() as int) =~= ps@);
    before the scan loop: starts.push(0); proof { lemma_count_ends(ps@, 0); }
    its invariant, for c in 0..NC (first in the body: lemma_bucket_size(ps@, c as int);
    lemma_count_ends(ps@, c + 1);):
        ps.len() <= 0x10_0000, forall|j: int| 0 <= j < ps.len() ==> in_world(#[trigger] ps[j]),
        size.len() == NC, forall|d: int| 0 <= d < NC ==> #[trigger] size[d] == members(ps@, d).len(),
        starts.len() == c + 1, total == count_below(ps@, c as int),
        forall|d: int| 0 <= d <= c ==> #[trigger] starts[d] == count_below(ps@, d),
    build_grid's loop invariant:
        n == ps.len(), forall|j: int| 0 <= j < n ==> in_world(#[trigger] ps[j]),
        forall|c: int| 0 <= c <= NC ==> #[trigger] starts[c] == count_below(ps@, c),
        cursor.len() == NC + 1, order.len() == n,
        forall|c: int| 0 <= c < NC ==>
            #[trigger] cursor[c] == starts[c] + members(ps@.take(i as int), c).len(),
        forall|c: int| 0 <= c < NC ==>
            order@.subrange(starts[c] as int, #[trigger] cursor[c] as int) == members(ps@.take(i as int), c),
    before the write:
        assert(ps@.take(i + 1).drop_last() =~= ps@.take(i as int));
        lemma_room(ps@, i as int, c as int); lemma_bucket_size(ps@, c as int); lemma_count_ends(ps@, c + 1);
    after it: assert forall|d: int| 0 <= d < NC implies
        order@.subrange(starts[d] as int, #[trigger] cursor[d] as int) == members(ps@.take(i + 1), d) by {
            lemma_room(ps@, i as int, d); lemma_bucket_size(ps@, d); lemma_count_ends(ps@, d + 1);
            if d < c { lemma_count_mono(ps@, d + 1, c as int); }
            else if d > c { lemma_count_mono(ps@, c + 1, d); } }
    Lemma C, after the recursive call: assert(members(ps, c) == members(ps.drop_last(), c)
        || members(ps, c) == members(ps.drop_last(), c).push((ps.len() - 1) as usize));
    exactly_one_bucket: assert(order[j1] == members(ps, c1)[j1 - starts[c1]]); and the same for j2;
        for coverage assert(members(ps, c).contains(i));
*/
