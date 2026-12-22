// H165 | Abelian sandpile: every stabilization topples the same cells equally often | 1-2 h | induction over a trace, closed form of a replay, least action, assert forall, flat index div/mod, Seq equality, lemma used both ways [R66]
// GOAL
//   The Abelian sandpile (Bak, Tang and Wiesenfeld), a cellular automaton for avalanches. The table is
//   a square grid of n rows and n columns, stored row by row: cell k is row k / n, column k % n, and
//   g[k] is its number of sand grains. A cell with 4 or more grains may TOPPLE: it gives one grain to
//   each of its 4 neighbours (above, below, left, right). A grain given across the edge of the table
//   falls into the sink and is gone.
//     topple(g, n, k)   the grid after cell k topples; give(…) is what one arriving grain does
//     tr                a trace: the cells that toppled, in order
//     apply(g, n, tr)   the grid after the whole trace
//     legal(g, n, tr)   every cell of tr is on the table and had 4 or more grains when its turn came
//     stable(g)         no cell can topple
//     count(tr, k)      how many times cell k occurs in tr
//   When several cells can topple, any of them may go first. So there are many ways to stabilize g, that
//   is, to topple legally until the grid is stable. Prove abelian: they all end in the same grid, and in
//   all of them each cell topples the same number of times. (Hence the name: the order does not matter,
//   as in an Abelian group, where a + b == b + a.)
//   Example with n = 2:     4 4   cell 0, then cell 1:   0 5   1 1      cell 1, then cell 0:   5 0   1 1
//                           0 0                          1 0   1 1                             0 1   1 1
//   The proof idea is called least action: a legal trace topples no cell more often than any trace that
//   ends stable. There is no program here, only lemmas about Seq<int>. The numbers in g may be negative
//   and have no upper bound; the proof does not need more.
//   Left out: that some legal trace does end stable. H158 proves it for grids of real grains (no entry
//   below 0), with n from 2 to 16 and at most 2^31 grains in total.
//
// GUIDE
//   Entries R1–R5, W1–W3: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   abelian and each MILESTONE below have a SKELETON: the order in which those entries are used. The
//   parts marked GIVEN are finished: use them, or change them.
use vstd::prelude::*;
use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_fundamental_div_mod_converse};

verus! {

// BEGIN SPEC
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

spec fn stable(g: Seq<int>) -> bool {
    forall|k: int| 0 <= k < g.len() ==> g[k] < 4
}

// How many times cell k occurs in tr.
spec fn count(tr: Seq<int>, k: int) -> nat
    decreases tr.len(),
{
    if tr.len() == 0 {
        0
    } else {
        count(tr.drop_last(), k) + if tr.last() == k { 1nat } else { 0nat }
    }
}
// END SPEC

// GIVEN. Every entry of tr is a cell of the table.
spec fn in_range(n: int, tr: Seq<int>) -> bool {
    forall|i: int| 0 <= i < tr.len() ==> 0 <= #[trigger] tr[i] < n * n
}

// GIVEN. How often the cell in row r, column c toppled; 0 for a place off the table.
spec fn count_at(n: int, tr: Seq<int>, r: int, c: int) -> int {
    if on(n, r, c) { count(tr, r * n + c) as int } else { 0 }
}

// GIVEN. The grains that cell k received: one for every toppling of a neighbour.
spec fn inflow(n: int, tr: Seq<int>, k: int) -> int {
    let (r, c) = (k / n, k % n);
    count_at(n, tr, r - 1, c) + count_at(n, tr, r + 1, c) + count_at(n, tr, r, c - 1)
        + count_at(n, tr, r, c + 1)
}

// GIVEN. A cell k has a row and a column on the table.
proof fn lemma_split(n: int, k: int)
    requires 0 < n, 0 <= k < n * n,
    ensures on(n, k / n, k % n), k == (k / n) * n + k % n,
{
    lemma_fundamental_div_mod(k, n);
    let (r, c) = (k / n, k % n);
    assert(0 <= r < n && k == r * n + c) by (nonlinear_arith)
        requires k == n * r + c, 0 <= k < n * n, 0 <= c < n;
}

// GIVEN. The way back: the flat index of row r, column c.
proof fn lemma_flat(n: int, r: int, c: int)
    requires on(n, r, c),
    ensures 0 <= r * n + c < n * n, (r * n + c) / n == r, (r * n + c) % n == c,
{
    lemma_fundamental_div_mod_converse(r * n + c, n, r, c);
    assert(0 <= r * n + c < n * n) by (nonlinear_arith) requires 0 <= r < n, 0 <= c < n;
}

/* SKELETON · lemma_legal_in_range
  1. Induction on tr: if it is not empty, call the lemma on tr without its last entry.              R1
  2. `legal` speaks about the last entry only, the recursive call about the others. Put the two together
     in an `assert forall` over the index i.                                                    R1, R4
  Checkpoints. Step 1 alone: "postcondition not satisfied". Without the recursive call, or without the
  line that mentions tr.drop_last()[i]: "assertion failed" on the `assert forall`.
  (Try a checkpoint on a copy of this file: tools/check-file <copy>.)
*/
// MILESTONE (optional: change or delete)
// A legal trace lists only cells of the table.
proof fn lemma_legal_in_range(g: Seq<int>, n: int, tr: Seq<int>)
    requires legal(g, n, tr),
    ensures in_range(n, tr),
    decreases tr.len(),
{
    if tr.len() > 0 {
        lemma_legal_in_range(g, n, tr.drop_last());
        assert forall|i: int| 0 <= i < tr.len() implies 0 <= #[trigger] tr[i] < n * n by {
            if i < tr.len() - 1 {
                assert(tr.drop_last()[i] == tr[i]);
            }
        }
    }
}

/* SKELETON · lemma_give
  1. The question is when r * n + c, the entry that `give` changes, is cell k. This is R2, with the two
     GIVEN lemmas in place of the library lemmas: one is about k, the other about (r, c).           R2
  2. (r, c) can be off the table. The lemma that needs it on the table goes under an `if`.
  Checkpoints. Without either lemma: "postcondition not satisfied" on give(g, n, r, c)[k] == …. With both
  but without the `if`: "precondition not satisfied" at the call of lemma_flat.
*/
// MILESTONE (optional: change or delete)
// What one arriving grain does to cell k: 1 more when (r, c) is the place of k, and nothing otherwise.
proof fn lemma_give(g: Seq<int>, n: int, r: int, c: int, k: int)
    requires 0 < n, g.len() == n * n, 0 <= k < n * n,
    ensures
        give(g, n, r, c).len() == n * n,
        give(g, n, r, c)[k] == g[k] + if r == k / n && c == k % n { 1int } else { 0 },
{
    lemma_split(n, k);
    if on(n, r, c) {
        lemma_flat(n, r, c);
    }
}

// The same for the count at one place, when the trace gets one more entry.
proof fn lemma_count_at_step(n: int, tr: Seq<int>, r: int, c: int)
    requires 0 < n, tr.len() > 0, 0 <= tr.last() < n * n,
    ensures
        count_at(n, tr, r, c) == count_at(n, tr.drop_last(), r, c)
            + if r == tr.last() / n && c == tr.last() % n { 1int } else { 0 },
{
    lemma_split(n, tr.last());
    if on(n, r, c) {
        lemma_flat(n, r, c);
    }
}

/* SKELETON · lemma_closed_form
  A toppling changes the grid and the counts. Show that both sides of the equation change in the same way.
  1. First a lemma of your own, the partner of lemma_give: how count_at(n, tr, r, c) differs from
     count_at(n, tr.drop_last(), r, c). State it like lemma_give, for (r, c) on or off the table. It has
     the same proof.                                                                                R2
  2. The induction: if tr is not empty, call the lemma on tr without its last entry u.              R3
  3. Name the grids between the five updates of `topple`: the one after cell u has lost 4 grains, and the
     ones after each arriving grain but the last.                                                   W1
  4. The equation for one arbitrary cell k, in an `assert forall`.                                  R4
     The grid side: lemma_give, once per arriving grain, all at k.                                  W1
     The count side: step 1, once for each neighbour of k (not of u: `inflow` is about k).
     You do not have to ask whether k is u, a neighbour of u, or neither, and you do not need an assert
     about the length.
  Checkpoints. Step 2 alone: "postcondition not satisfied" on the equation. Without any one of the eight
  calls, or with lemma_give at u in place of k: "assertion failed" on the `assert forall`. The same with
  the neighbours of u in place of those of k in the calls of step 1. Without step 2: "assertion failed"
  there and "precondition not satisfied" at the first lemma_give.
*/
// MILESTONE (optional: change or delete)
// The grid after a trace depends only on how often each cell toppled: cell k loses 4 grains for each of
// its own topplings, and gets 1 for each toppling of a neighbour.
proof fn lemma_closed_form(g: Seq<int>, n: int, tr: Seq<int>)
    requires 1 <= n, g.len() == n * n, in_range(n, tr),
    ensures
        apply(g, n, tr).len() == n * n,
        forall|k: int| 0 <= k < n * n ==>
            #[trigger] apply(g, n, tr)[k] == g[k] - 4 * count(tr, k) + inflow(n, tr, k),
    decreases tr.len(),
{
    if tr.len() > 0 {
        let p = tr.drop_last();
        let u = tr.last();
        lemma_closed_form(g, n, p);
        let h = apply(g, n, p);
        let (r, c) = (u / n, u % n);
        let g0 = h.update(u, h[u] - 4);
        let g1 = give(g0, n, r - 1, c);
        let g2 = give(g1, n, r + 1, c);
        let g3 = give(g2, n, r, c - 1);
        assert forall|k: int| 0 <= k < n * n implies
            #[trigger] apply(g, n, tr)[k] == g[k] - 4 * count(tr, k) + inflow(n, tr, k) by {
            lemma_give(g0, n, r - 1, c, k);
            lemma_give(g1, n, r + 1, c, k);
            lemma_give(g2, n, r, c - 1, k);
            lemma_give(g3, n, r, c + 1, k);
            lemma_count_at_step(n, tr, k / n - 1, k % n);
            lemma_count_at_step(n, tr, k / n + 1, k % n);
            lemma_count_at_step(n, tr, k / n, k % n - 1);
            lemma_count_at_step(n, tr, k / n, k % n + 1);
        }
    }
}

/* SKELETON · lemma_least_action
  Only a has to be legal. b may be any trace on the table that ends stable.
  1. Induction on a; b stays as it is. Let v be the last entry of a, and p the trace before it.  R1, W2
  2. The last toppling changes one count, so the claim can fail in one case only. Which?            R5
  3. Refute that case. What you know about v is in grains: `legal` speaks about the grid after p, `stable`
     about the grid after b. Step 1 speaks about counts. One milestone translates; it has a `requires`,
     and another milestone supplies that for p.                                                     R3
     After these calls the verifier finds the contradiction. To see it yourself, write assert(false); at
     the end of the case.
  Checkpoints. Step 1 alone: "postcondition not satisfied". The same without the recursive call, and
  without the translation of p or of b. Without the milestone that supplies the `requires`: "precondition
  not satisfied" at the call for p. If you did write assert(false): without the translation of p or of b
  you see "assertion failed" on it instead; without the recursive call you see both errors.
*/
// MILESTONE (optional: change or delete)
// Least action: a legal trace topples no cell more often than a trace that ends stable.
proof fn lemma_least_action(g: Seq<int>, n: int, a: Seq<int>, b: Seq<int>)
    requires
        1 <= n,
        g.len() == n * n,
        legal(g, n, a),
        in_range(n, b),
        stable(apply(g, n, b)),
    ensures forall|k: int| count(a, k) <= count(b, k),
    decreases a.len(),
{
    if a.len() > 0 {
        let p = a.drop_last();
        let v = a.last();
        lemma_least_action(g, n, p, b);
        // WHY: only the count of v changed, so this is the only bad case. After b, cell v holds at least
        // as much as after p: the same losses, at least the same inflow. But p leaves >= 4, b leaves < 4.
        if count(p, v) == count(b, v) {
            lemma_legal_in_range(g, n, p);
            lemma_closed_form(g, n, p);
            lemma_closed_form(g, n, b);
        }
    }
}

/* SKELETON · abelian
  1. Both traces are on the table: a milestone, once per trace.
  2. The counts: least action in both directions.                                                  W3
  3. The grids: both are written with their counts, and the counts are equal.                       R3
     No assert is needed. The `==` between two Seqs in the `ensures` is proved entry by entry.
  Checkpoints. The empty body: "postcondition not satisfied" on both clauses. The same without one of the
  two calls of step 2. Without one of the calls of step 3: only on apply(g, n, tr1) == apply(g, n, tr2).
  Without one of the calls of step 1: "precondition not satisfied" twice, at one call of step 2 and at one
  of step 3.
*/
// BEGIN SPEC
proof fn abelian(g: Seq<int>, n: int, tr1: Seq<int>, tr2: Seq<int>)
    requires
        1 <= n,
        g.len() == n * n,
        legal(g, n, tr1),
        legal(g, n, tr2),
        stable(apply(g, n, tr1)),
        stable(apply(g, n, tr2)),
    ensures
        apply(g, n, tr1) == apply(g, n, tr2),
        forall|k: int| count(tr1, k) == count(tr2, k),
// END SPEC
{
    lemma_legal_in_range(g, n, tr1);
    lemma_legal_in_range(g, n, tr2);
    lemma_least_action(g, n, tr1, tr2);
    lemma_least_action(g, n, tr2, tr1);
    lemma_closed_form(g, n, tr1);
    lemma_closed_form(g, n, tr2);
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Do the milestones in order. Forget the grids and count topplings: lemma_closed_form says that a grid
    is determined by the counts (R3). For lemma_least_action follow W2: look at the last toppling of a,
    at cell v, with p the trace before it. What if v had already toppled as often in p as in all of b
    (R5)? Compare the grains on v after p and after b.
H2. lemma_give and your own lemma about count_at have the same proof: lemma_split for the cell, and
    lemma_flat for (r, c) when it is on the table (R2). lemma_closed_form: the recursive call, then an
    `assert forall` over k (R4) with eight lemma calls, one per neighbour from each of the two (W1).
    lemma_least_action: apply(g, n, p)[v] >= 4 by `legal` and apply(g, n, b)[v] < 4 by `stable`. The
    closed form of both says that this is impossible when the counts of v are equal. abelian: two calls
    of each milestone except lemma_give (W3, R3).
H3. your own lemma, with 0 < n, tr.len() > 0 and 0 <= tr.last() < n * n:
      ensures count_at(n, tr, r, c) == count_at(n, tr.drop_last(), r, c)
          + if r == tr.last() / n && c == tr.last() % n { 1int } else { 0 },
    lemma_closed_form, with p = tr.drop_last(), u = tr.last(), h = apply(g, n, p), r = u / n, c = u % n,
    and g0 = h.update(u, h[u] - 4), g1 = give(g0, n, r - 1, c), … as in `topple`: in the block for k,
      lemma_give(g0, n, r - 1, c, k);  and so on for g1, g2, g3,
      <your lemma>(n, tr, k / n - 1, k % n);  and so on for the other three neighbours of k.
    lemma_least_action, for a.len() > 0:
      lemma_least_action(g, n, p, b);
      if count(p, v) == count(b, v) { lemma_legal_in_range(g, n, p); <closed form of p and of b> }
*/
