// H158 | Abelian sandpile: stabilization conserves grains and terminates | 1.5-2 h | ghost potential as a loop measure, weighted-sum update lemma, nonlinear identity, flat index div/mod, ghost trace, overflow bound from a conserved total [R66]
// GOAL
//   The Abelian sandpile (Bak, Tang and Wiesenfeld), a cellular automaton for avalanches. The table is
//   a square grid of n rows and n columns (2 <= n <= 16), stored row by row: cell k is row k / n,
//   column k % n, and grid[k] is its number of sand grains. A cell with 4 or more grains may TOPPLE:
//   it gives one grain to each of its 4 neighbours (above, below, left, right). A grain given across
//   the edge of the table falls into the sink and is gone.
//     total(g)          all grains on the table
//     topple(g, n, k)   the grid after cell k topples; lost(n, k) of the 4 grains fall into the sink
//     tr                a trace: the cells that toppled, in order
//     apply(g, n, tr)   the grid after the whole trace; fallen(n, tr) = the grains it loses
//     legal(g, n, tr)   every cell of tr had 4 or more grains when its turn came
//     stable(g)         no cell can topple
//   Write stabilize: topple cells until the grid is stable. Return the number of grains in the sink
//   and, as a ghost value (it exists only for the proof), the trace. The contract says that the trace
//   is legal and leads to the final grid, so a function that just empties the table into the sink
//   does not pass. It also says that no grain is made or lost: table + sink == the starting total.
//   Example with n = 2:     4 3   topple     0 4   topple     1 0    sink 4, tr = [0, 1],
//                           0 0   cell 0     1 0   cell 1     1 1    3 + 4 == 7
//   Two things need a real argument. (1) Verus accepts a loop only with a proof that it stops. Here
//   one toppling can make up to 4 other cells unstable, and in the middle of the table the total does
//   not go down. (2) grid[k] + 1 must fit in u32. All that is given is that the starting total is
//   at most 2^31.
//   Left out: that every order of topplings gives the same final grid and the same counts (this is
//   what "Abelian" means), and how many topplings it takes.
//
// GUIDE
//   Entries R1–R8, W1–W2: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used. It also plans the
//   five milestones, which hold the inductions and the arithmetic.
use vstd::prelude::*;
use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_fundamental_div_mod_converse};

verus! {

/* SKELETON · stabilize
  The program is short: find a cell with 4 or more grains, topple it, repeat until there is none. The
  proof needs a number that every toppling lowers. The total does not work (away from the edge it
  stays the same). The potential phi below does: a grain counts more the further it is from the edge,
  so spreading 4 grains to the 4 neighbours loses weight. Work through the milestones in file order.
  A. lemma_laplacian: arithmetic only.
     1. Your own helper about `arch` first, for 0 <= i < n: arch(n, i) is positive, and
        arch(n, i - 1) + arch(n, i + 1) is a little less than 2 * arch(n, i). By how much?      R4
     2. `weight` is a product. Above and below share the factor arch(n, c); left and right share
        arch(n, r). Multiply the helper's equation by the shared factor, once for each pair.     R3
  B. lemma_phi_add: an induction with two cases, j is the last cell or it is not.                R5
     In the last-cell case the added term is a product of a sum: multiply it out.                R3
  C. lemma_topple: four of your own helpers, then the lemma.
     1. lemma_phi_add once more, for `total` (it is the same proof without the weights).         R5
     2. A cell k with 0 <= k < n * n has a row and a column: on(n, k / n, k % n), and
        k == (k / n) * n + k % n.                                                            R1, R3
     3. The way back: r * n + c is in range, and `/ n`, `% n` give r and c again. The exec code in E
        needs more from this helper. The cells above and below are k - n and k + n there, but
        `topple` writes (r - 1) * n + c and (r + 1) * n + c. So state what (r - 1) * n and
        (r + 1) * n are, starting from r * n. Also state when k - n and k + n are in range.  R2, R3
     4. What one arriving grain does: phi, total and the length of give(g, n, r, c). State it for
        -1 <= r <= n and -1 <= c <= n, so that it also covers a grain that falls into the sink.
        What is the weight one step outside the table?                                           R4
     5. The lemma itself: name the four intermediate grids as `topple` does, call step 4 on each
        of them, and use A for the weights.
  D. lemma_cell_le_total: R6 for a sum. Unlike a maximum, a sum can be smaller than its last entry,
     when the other entries sum to less than 0. A small induction of your own excludes that.     R6
  E. topple_at: r = k / n, c = k % n, one `set` for cell k, then one `if` per neighbour: on the table
     `set`, off the table count the grain. Steps C.2 and C.3 give the indices.                   W1
     No assert about the final grid is needed.
  F. stabilize itself.
     1. Your own exec helper: the index of a cell with 4 or more grains, or grid.len(). Say in its
        `ensures` that grid.len() means stable(ints(grid@)).
     2. `loop`, with a ghost copy of the starting grid, a ghost trace and the sink count.    R7, R8
        Invariants: the two bounds from `requires` that the body uses and the length (restated);
        what the ghost copy is; and the contract for "the trace so far", clause by clause, without
        `stable`.                                                                                W2
     3. The measure is phi of the current grid. It has to stay >= 0: that is an induction of its
        own, with step C.2 for the weights. Require g.len() <= n * n there, not ==: the recursive
        call is about a shorter sequence.                                                        R8
     4. Before the toppling: every cell is at most 2^31. That is D for each cell, in an
        `assert forall|j: int| … implies … by { … }`.                                            R6
        The sink count needs that the total on the table is not negative: D for one cell, also
        about the grid before the toppling.                                                      W2
     5. After it: lemma_topple about the grid before, step 3 about the grid after, and the trace
        grows by k.                                                                              R7
  Checkpoints, each with only that step missing. Where two errors are listed, Verus also prints the
  note "not all errors may have been reported".
    A.2, one of the two products: "postcondition not satisfied" on lemma_laplacian.
    C.3 without the two equations in its `ensures`: two errors in topple_at, although the program is
    right: "postcondition not satisfied" on ints(final(grid)@) == topple(…), and "precondition not
    satisfied" at the read grid[k + 1].
    C.5 without one of the four calls of step 4: "postcondition not satisfied" twice, on both clauses of
    lemma_topple. Without A: only on phi(…) < phi(…).
    E without the C.3 call: "possible arithmetic underflow/overflow" twice, on k - n and on k + n,
    with ✘ on `0 <= k - n`. With `k > 0` in place of `c > 0` as the test for a left neighbour:
    "postcondition not satisfied" on both clauses of topple_at.
    F.3 with total(ints(grid@)) as the measure: "decreases not satisfied at end of loop". The same
    message, alone, when phi is the measure and the ">= 0" lemma is not called. With g.len() == n * n
    in the `requires` of that lemma: "precondition not satisfied" at its recursive call.
    F.4 without the `assert forall`: "precondition not satisfied" at the call of topple_at. Without D
    for one cell: "possible arithmetic underflow/overflow" on the sink count.
    F.5 without lemma_topple: "decreases not satisfied at end of loop", and "invariant not satisfied
    at end of loop body" on table + sink == start. (If you call D for the one cell after the toppling,
    about the new grid, you see "possible arithmetic underflow/overflow" on the sink count in place of
    the decreases message.) Without the R7 step: only "invariant not satisfied at end of loop body",
    on two of the three invariants about the trace.
  (Try a checkpoint on a copy of this file: tools/check-file <copy>.)
*/
// BEGIN SPEC
// The grid as mathematical integers.
spec fn ints(v: Seq<u32>) -> Seq<int> {
    Seq::new(v.len(), |i: int| v[i] as int)
}

spec fn total(g: Seq<int>) -> int
    decreases g.len(),
{
    if g.len() == 0 { 0 } else { total(g.drop_last()) + g.last() }
}

// Row r, column c is on the table.
spec fn on(n: int, r: int, c: int) -> bool {
    0 <= r < n && 0 <= c < n
}

// One grain arrives at row r, column c. Off the table it falls into the sink.
spec fn give(g: Seq<int>, n: int, r: int, c: int) -> Seq<int> {
    if on(n, r, c) { g.update(r * n + c, g[r * n + c] + 1) } else { g }
}

spec fn topple(g: Seq<int>, n: int, k: int) -> Seq<int> {
    let (r, c) = (k / n, k % n);
    let g0 = g.update(k, g[k] - 4);
    let g1 = give(g0, n, r - 1, c);
    let g2 = give(g1, n, r + 1, c);
    let g3 = give(g2, n, r, c - 1);
    give(g3, n, r, c + 1)
}

spec fn off(n: int, r: int, c: int) -> int {
    if on(n, r, c) { 0 } else { 1 }
}

spec fn lost(n: int, k: int) -> int {
    let (r, c) = (k / n, k % n);
    off(n, r - 1, c) + off(n, r + 1, c) + off(n, r, c - 1) + off(n, r, c + 1)
}

spec fn apply(g: Seq<int>, n: int, tr: Seq<int>) -> Seq<int>
    decreases tr.len(),
{
    if tr.len() == 0 { g } else { topple(apply(g, n, tr.drop_last()), n, tr.last()) }
}

spec fn legal(g: Seq<int>, n: int, tr: Seq<int>) -> bool
    decreases tr.len(),
{
    tr.len() == 0 || {
        &&& legal(g, n, tr.drop_last())
        &&& 0 <= tr.last() < n * n
        &&& apply(g, n, tr.drop_last())[tr.last()] >= 4
    }
}

spec fn fallen(n: int, tr: Seq<int>) -> int
    decreases tr.len(),
{
    if tr.len() == 0 { 0 } else { fallen(n, tr.drop_last()) + lost(n, tr.last()) }
}

spec fn stable(g: Seq<int>) -> bool {
    forall|k: int| 0 <= k < g.len() ==> g[k] < 4
}

fn stabilize(grid: &mut Vec<u32>, n: usize) -> (res: (u64, Ghost<Seq<int>>))
    requires
        2 <= n <= 16,
        old(grid).len() == n * n,
        total(ints(old(grid)@)) <= 0x8000_0000,
    ensures
        legal(ints(old(grid)@), n as int, res.1@),
        ints(final(grid)@) == apply(ints(old(grid)@), n as int, res.1@),
        stable(ints(final(grid)@)),
        res.0 == fallen(n as int, res.1@),
        total(ints(final(grid)@)) + res.0 == total(ints(old(grid)@)),
// END SPEC
{
    let ghost start = ints(grid@);
    let ghost mut tr: Seq<int> = Seq::empty();
    let mut sink: u64 = 0;
    loop
        invariant
            2 <= n <= 16,
            grid.len() == n * n,
            total(start) <= 0x8000_0000,
            start == ints(old(grid)@),
            legal(start, n as int, tr),
            ints(grid@) == apply(start, n as int, tr),
            sink == fallen(n as int, tr),
            total(ints(grid@)) + sink == total(start),
        decreases phi(ints(grid@), n as int),
    {
        let k = find(grid);
        if k == grid.len() {
            return (sink, Ghost(tr));
        }
        let ghost g = ints(grid@);
        proof {
            assert forall|j: int| 0 <= j < n * n implies grid[j] <= 0x8000_0000 by {
                lemma_cell_le_total(g, j);
            }
            lemma_cell_le_total(g, k as int);
        }
        let d = topple_at(grid, n, k);
        sink = sink + d;
        proof {
            lemma_topple(g, n as int, k as int);
            lemma_phi_nonneg(ints(grid@), n as int);
            assert(tr.push(k as int).drop_last() =~= tr);
            tr = tr.push(k as int);
        }
    }
}

// The potential phi used by the milestones: every grain counts with the weight of its cell. The
// weight is highest in the middle of the table and 0 one step outside it. (You may change these.)
spec fn arch(n: int, i: int) -> int {
    (i + 1) * (n - i)
}

spec fn weight(n: int, r: int, c: int) -> int {
    arch(n, r) * arch(n, c)
}

spec fn phi(g: Seq<int>, n: int) -> int
    decreases g.len(),
{
    if g.len() == 0 {
        0
    } else {
        let k = g.len() - 1;
        phi(g.drop_last(), n) + g.last() * weight(n, k / n, k % n)
    }
}

// The second difference of arch is -2, and arch is positive on the table.
proof fn lemma_arch(n: int, i: int)
    requires 0 <= i < n,
    ensures arch(n, i) > 0, arch(n, i - 1) + arch(n, i + 1) == 2 * arch(n, i) - 2,
{
    assert(arch(n, i) > 0) by (nonlinear_arith) requires 0 <= i < n;
    // WHY: written out, because with arch(..) here the solver now and then needs several seconds.
    assert(i * (n - i + 1) + (i + 2) * (n - i - 1) == 2 * ((i + 1) * (n - i)) - 2) by (nonlinear_arith);
}

// MILESTONE (optional: change or delete)
// The 4 neighbours of a cell weigh less together than 4 times the cell.
proof fn lemma_laplacian(n: int, r: int, c: int)
    requires on(n, r, c),
    ensures
        weight(n, r - 1, c) + weight(n, r + 1, c) + weight(n, r, c - 1) + weight(n, r, c + 1)
            < 4 * weight(n, r, c),
{
    lemma_arch(n, r);
    lemma_arch(n, c);
    let (a, b) = (arch(n, r), arch(n, c));
    let (a1, a2, b1, b2) = (arch(n, r - 1), arch(n, r + 1), arch(n, c - 1), arch(n, c + 1));
    assert(a1 * b + a2 * b == 2 * (a * b) - 2 * b) by (nonlinear_arith) requires a1 + a2 == 2 * a - 2;
    assert(a * b1 + a * b2 == 2 * (a * b) - 2 * a) by (nonlinear_arith) requires b1 + b2 == 2 * b - 2;
}

// MILESTONE (optional: change or delete)
// d more grains in cell j change phi by d times the weight of that cell.
proof fn lemma_phi_add(g: Seq<int>, n: int, j: int, d: int)
    requires 0 <= j < g.len(),
    ensures phi(g.update(j, g[j] + d), n) == phi(g, n) + d * weight(n, j / n, j % n),
    decreases g.len(),
{
    let h = g.update(j, g[j] + d);
    if j == g.len() - 1 {
        assert(h.drop_last() =~= g.drop_last());
        let w = weight(n, j / n, j % n);
        assert((g[j] + d) * w == g[j] * w + d * w) by (nonlinear_arith);
    } else {
        assert(h.drop_last() =~= g.drop_last().update(j, g[j] + d));
        lemma_phi_add(g.drop_last(), n, j, d);
    }
}

// lemma_phi_add with every weight 1.
proof fn lemma_total_add(g: Seq<int>, j: int, d: int)
    requires 0 <= j < g.len(),
    ensures total(g.update(j, g[j] + d)) == total(g) + d,
    decreases g.len(),
{
    let h = g.update(j, g[j] + d);
    if j == g.len() - 1 {
        assert(h.drop_last() =~= g.drop_last());
    } else {
        assert(h.drop_last() =~= g.drop_last().update(j, g[j] + d));
        lemma_total_add(g.drop_last(), j, d);
    }
}

// Cell k has a row and a column.
proof fn lemma_split(n: int, k: int)
    requires 0 < n, 0 <= k < n * n,
    ensures on(n, k / n, k % n), k == (k / n) * n + k % n,
{
    lemma_fundamental_div_mod(k, n);
    let (r, c) = (k / n, k % n);
    assert(0 <= r < n && k == r * n + c) by (nonlinear_arith)
        requires k == n * r + c, 0 <= k < n * n, 0 <= c < n;
}

// The cell in row r, column c, and the ones above and below it.
proof fn lemma_flat(n: int, r: int, c: int)
    requires on(n, r, c),
    ensures
        0 <= r * n + c < n * n,
        (r * n + c) / n == r,
        (r * n + c) % n == c,
        (r - 1) * n == r * n - n,
        (r + 1) * n == r * n + n,
        r > 0 ==> r * n >= n,
        r + 1 < n ==> r * n + c + n < n * n,
{
    lemma_fundamental_div_mod_converse(r * n + c, n, r, c);
    assert((r - 1) * n == r * n - n) by (nonlinear_arith);
    assert((r + 1) * n == r * n + n) by (nonlinear_arith);
    assert(r + 1 < n ==> r * n + c + n < n * n) by (nonlinear_arith) requires 0 <= c < n;
}

// One arriving grain. Off the table its weight is 0, so no case is special.
proof fn lemma_give(g: Seq<int>, n: int, r: int, c: int)
    requires g.len() == n * n, -1 <= r <= n, -1 <= c <= n,
    ensures
        give(g, n, r, c).len() == n * n,
        phi(give(g, n, r, c), n) == phi(g, n) + weight(n, r, c),
        total(give(g, n, r, c)) + off(n, r, c) == total(g) + 1,
{
    if on(n, r, c) {
        lemma_flat(n, r, c);
        lemma_phi_add(g, n, r * n + c, 1);
        lemma_total_add(g, r * n + c, 1);
    } else {
        assert(weight(n, r, c) == 0) by (nonlinear_arith)
            requires r == -1 || r == n || c == -1 || c == n;
    }
}

// MILESTONE (optional: change or delete)
// A toppling lowers phi, and moves lost(n, k) grains from the table to the sink.
proof fn lemma_topple(g: Seq<int>, n: int, k: int)
    requires 0 < n, g.len() == n * n, 0 <= k < n * n,
    ensures
        phi(topple(g, n, k), n) < phi(g, n),
        total(topple(g, n, k)) + lost(n, k) == total(g),
{
    let (r, c) = (k / n, k % n);
    lemma_split(n, k);
    lemma_laplacian(n, r, c);
    let g0 = g.update(k, g[k] - 4);
    let g1 = give(g0, n, r - 1, c);
    let g2 = give(g1, n, r + 1, c);
    let g3 = give(g2, n, r, c - 1);
    lemma_phi_add(g, n, k, -4);
    lemma_total_add(g, k, -4);
    lemma_give(g0, n, r - 1, c);
    lemma_give(g1, n, r + 1, c);
    lemma_give(g2, n, r, c - 1);
    lemma_give(g3, n, r, c + 1);
}

proof fn lemma_total_nonneg(g: Seq<int>)
    requires forall|j: int| 0 <= j < g.len() ==> g[j] >= 0,
    ensures 0 <= total(g),
    decreases g.len(),
{
    if g.len() > 0 {
        lemma_total_nonneg(g.drop_last());
    }
}

// MILESTONE (optional: change or delete)
// No cell holds more grains than the whole table.
proof fn lemma_cell_le_total(g: Seq<int>, k: int)
    requires 0 <= k < g.len(), forall|j: int| 0 <= j < g.len() ==> g[j] >= 0,
    ensures g[k] <= total(g),
    decreases g.len(),
{
    lemma_total_nonneg(g.drop_last());
    if k < g.len() - 1 {
        lemma_cell_le_total(g.drop_last(), k);
    }
}

// MILESTONE (optional: change or delete)
// One toppling on the real grid. Returns the number of grains that fall into the sink.
fn topple_at(grid: &mut Vec<u32>, n: usize, k: usize) -> (d: u64)
    requires
        2 <= n <= 16,
        old(grid).len() == n * n,
        k < n * n,
        old(grid)[k as int] >= 4,
        forall|j: int| 0 <= j < n * n ==> old(grid)[j] <= 0x8000_0000,
    ensures
        ints(final(grid)@) == topple(ints(old(grid)@), n as int, k as int),
        d == lost(n as int, k as int),
{
    let (r, c) = (k / n, k % n);
    proof {
        lemma_split(n as int, k as int);
        lemma_flat(n as int, r as int, c as int);
    }
    let mut d: u64 = 0;
    grid.set(k, grid[k] - 4);
    if r > 0 { grid.set(k - n, grid[k - n] + 1); } else { d = d + 1; }
    if r + 1 < n { grid.set(k + n, grid[k + n] + 1); } else { d = d + 1; }
    if c > 0 { grid.set(k - 1, grid[k - 1] + 1); } else { d = d + 1; }
    if c + 1 < n { grid.set(k + 1, grid[k + 1] + 1); } else { d = d + 1; }
    d
}

// The loop measure is not negative.
proof fn lemma_phi_nonneg(g: Seq<int>, n: int)
    requires 0 < n, g.len() <= n * n, forall|j: int| 0 <= j < g.len() ==> g[j] >= 0,
    ensures 0 <= phi(g, n),
    decreases g.len(),
{
    if g.len() > 0 {
        let k = g.len() - 1;
        lemma_phi_nonneg(g.drop_last(), n);
        lemma_split(n, k);
    }
}

// The first cell that can topple, or grid.len().
fn find(grid: &Vec<u32>) -> (k: usize)
    ensures
        k <= grid.len(),
        k < grid.len() ==> grid[k as int] >= 4,
        k == grid.len() ==> stable(ints(grid@)),
{
    for i in 0..grid.len()
        invariant forall|j: int| 0 <= j < i ==> grid[j] < 4,
    {
        if grid[i] >= 4 {
            return i;
        }
    }
    grid.len()
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Do the milestones in order: arithmetic (R3, R4), then the update of one cell (R5), then one
    toppling as five updates, then the loop (R8). Every fact about `phi` or `total` is an induction on
    the last cell. Do not treat corners and edges of the table separately in the lemmas: a grain that
    falls into the sink lands where the weight is 0.
H2. arch(n, i - 1) + arch(n, i + 1) == 2 * arch(n, i) - 2. So the 4 neighbours weigh
    4 * weight(n, r, c) - 2 * arch(n, r) - 2 * arch(n, c) together.
    One arriving grain: phi grows by weight(n, r, c), on or off the table, and total by 1 - off(n, r, c).
    The loop's invariants, with start = ints(old(grid)@): legal(start, …, tr); ints(grid@) ==
    apply(start, …, tr); sink == fallen(…, tr); total(ints(grid@)) + sink == total(start).
H3. helper for the way back (C.3), for on(n, r, c), next to the range and the `/ n`, `% n` facts:
      ensures (r - 1) * n == r * n - n, (r + 1) * n == r * n + n,
          r > 0 ==> r * n >= n, r + 1 < n ==> r * n + c + n < n * n,
      each equation is one assert by (nonlinear_arith)
    helper for one grain:
      requires g.len() == n * n, -1 <= r <= n, -1 <= c <= n,
      ensures give(g, n, r, c).len() == n * n,
          phi(give(g, n, r, c), n) == phi(g, n) + weight(n, r, c),
          total(give(g, n, r, c)) + off(n, r, c) == total(g) + 1,
      off the table: assert(weight(n, r, c) == 0) by (nonlinear_arith)
          requires r == -1 || r == n || c == -1 || c == n;
    lemma_laplacian, with a = arch(n, r), b = arch(n, c) and a1, a2 the arch of r - 1 and r + 1:
      assert(a1 * b + a2 * b == 2 * (a * b) - 2 * b) by (nonlinear_arith) requires a1 + a2 == 2 * a - 2;
    loop: decreases phi(ints(grid@), n as int),
      before the toppling: assert forall|j: int| 0 <= j < n * n implies grid[j] <= 0x8000_0000 by {
        lemma_cell_le_total(g, j); }
      after it, with g = ints(grid@) from before it:
        lemma_topple(g, n as int, k as int); <phi is not negative>(ints(grid@), n as int);
        assert(tr.push(k as int).drop_last() =~= tr); tr = tr.push(k as int);
*/
