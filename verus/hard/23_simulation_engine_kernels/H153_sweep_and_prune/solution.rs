// H153 | Sweep and prune: exact pairs, with a probe bound from the x-overlaps | 45-90 min | early break justified by sortedness, invariant_except_break, private probe counter behind a mod, ghost ISet of charged pairs, finiteness by induction, lemma_len_subset, no_duplicates, AABB, collision detection [R63]
// GOAL
//   Sweep and prune is the usual broad phase of a physics engine: list the pairs of objects whose
//   bounding boxes overlap, without testing all n^2 / 2 pairs. The n boxes come sorted by their
//   left edge. For each box i, look at the boxes j = i + 1, i + 2, ... and stop at the first one
//   that starts to the right of box i's right edge: every later box starts even further right.
//   (Engines keep the order from frame to frame with an insertion sort. Sorting is not part of
//   this problem: sorted is a precondition.)
//   An Aabb (axis-aligned bounding box) has integer edges min_x, max_x (left, right) and min_y,
//   max_y (bottom, top). wf(b) (well-formed) says min <= max on both axes. overlaps(a, b) says that
//   the boxes overlap on x and on y; x_overlap(a, b) is the x half. Edges belong to the box, so
//   boxes that only touch do overlap.
//   The module world hides the boxes in a struct Boxes. bs@ is their sequence, bs.len() is free,
//   and there are two paid tests, called probes: bs.x_reaches(i, j) (does box j start at or before
//   the right edge of box i?) and bs.y_overlap(i, j). Each adds 1 to bs.cost(), a counter that
//   exists only for the verifier. Outside world no code can read a box or change the counter.
//   xpairs(s) is the set of index pairs (a, c) with a < c whose boxes overlap on x, and xcount(s)
//   is its size. ISet is vstd's type of possibly infinite sets, and its len() means "number of
//   elements" only for a finite set. xpairs(s) is finite, but you have to prove it.
//   sap returns the overlapping pairs as index pairs p = (p.0, p.1):
//     exact           p is in out  <==>  p.0 < p.1 < n and boxes p.0 and p.1 overlap;
//     no duplicates   no pair is listed twice;
//     few probes      at most 2 * xcount + n probes, and the boxes are unchanged. The bound counts
//                     overlaps on x, not the pairs returned: boxes stacked in one column overlap on x
//                     in every pair, so they can cost about n^2 probes and still return no pair.
//   Example, with boxes written [min_x, max_x] x [min_y, max_y]: box 0 = [0, 4] x [0, 4],
//   box 1 = [3, 6] x [3, 6], box 2 = [5, 8] x [0, 2], box 3 = [10, 12] x [0, 5]. On x, 0 overlaps 1
//   and 1 overlaps 2, so xcount = 2. Only (0, 1) overlaps on y too: out is [(0, 1)]. The sweep makes
//   3 + 3 + 1 + 0 = 7 probes, and the bound is 2 * 2 + 4 = 8. For 1000 boxes that are all apart on x
//   the bound is 1000 probes, while testing every pair takes 499500.
//
// GUIDE
//   Entries R1–R9 and worked combinations W1–W2, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use vstd::iset_lib::lemma_len_subset;

verus! {

/* SKELETON · sap
  1. The code. n = bs.len(), an empty out, and two nested loops: `for i in 0..n`, and inside it a
     `while j < n` that starts at j = i + 1. One pass of the inner loop: if box j does not reach box
     i on x, `break`; otherwise test y, push (i, j) if the test holds, and move on to j + 1.     R2
  2. Four facts from `requires` and bs.len() that both loops restate, about the current bs: the
     boxes are still old(bs)@, n is their number, they are sorted, and every box is wf.          R1
  3. Exact and no duplicates, in both loops, as "exact so far": the exact clause of the ensures and
     one more condition that says which pairs are settled.                                     R8 R9
       outer   the rows before i
       inner   the rows before i, and row i before column j
     Also i < j <= n in the inner loop.
  4. The early stop. The inner loop's `ensures` says why the loop ended: either j == n, or box j
     starts to the right of box i. With "sorted" this settles the rest of row i without another
     line of proof.                                                                         R2 R3 W2
  5. ★ The cost. Do not count x-overlapping pairs directly. Keep a ledger: a ghost set of index
     pairs that have paid for probes. Decide which probes a pair can pay for, when it enters the
     ledger, and which probes are left that no pair pays for.                                  R4 W1
     Invariants, in both loops:
       the ledger is finite;
       every pair in it lies in xpairs(bs@), and in the settled part (as in 3);
       the cost so far is bounded by the size of the ledger and the rows done.
     The cost clause changes at the `break`: one probe has been made that no pair pays for. So it
     goes under `invariant_except_break`, and the loop's `ensures` has a weaker one.             R2
  6. After the loops: the ledger is a subset of xpairs, so it has at most xcount elements. That is
     the milestone lemma_paid_bound; call it in a proof block.                                    W1
  7. The milestones. lemma_len_subset(a, b) compares two sizes, but only when b is finite (R7). So
     xpairs(s) must be shown finite, and it is a subset of triangle(n), all pairs of n boxes.
       lemma_column_finite     induction on m: one pair more                                     R5
       lemma_triangle_finite   induction on n: one column more, a union                       R5 R6
       lemma_paid_bound        two calls of lemma_len_subset                                     R7
  ★ = the creative part.
  Checkpoints (try them on a copy, with `tools/check-file <copy>`).
  - Without the inner loop's `ensures` about box j (step 4): "invariant not satisfied at end of loop
    body" on the outer exact invariant. Without "sorted" in the inner loop: the same message on both
    inner clauses that mention overlaps or xpairs, the exact one and the ledger one.
  - With the cost clause of step 5 under `invariant`: "loop invariant not satisfied", at the `break`.
  - Without the ledger insert, or with it only when y overlaps too: "invariant not satisfied at end
    of loop body" on the inner cost clause. Before the x test instead of after it: "loop invariant
    not satisfied" on the clause about xpairs, at the `break`.
  - Without the "settled part" condition on the ledger, in both loops: "invariant not satisfied at end
    of loop body" on the inner cost clause. Without it only in the inner loop: the same, and also on
    the outer ledger clause. Only in the outer loop: "invariant not satisfied before loop" on the
    inner ledger clause.
  - Without `finite()` in the inner loop: "invariant not satisfied at end of loop body" on the inner
    cost clause and on the outer `finite()`.
  - Beside the push, without the `broadcast use`: "invariant not satisfied at end of loop body" on
    the inner exact clause. Without the "not in out yet" assert: the same on the inner no-duplicates
    clause.
  - Without the `break` (j runs to n, and y is tested only when x overlaps): "invariant not satisfied
    at end of loop body" on the inner cost clause.
  - Without step 6: "postcondition not satisfied" on the last ensures.
  - In lemma_paid_bound, without the finiteness of triangle: "precondition not satisfied" on the
    first lemma_len_subset.
*/
// BEGIN SPEC
pub mod world {
    use vstd::prelude::*;

    #[derive(Clone, Copy)]
    pub struct Aabb {
        pub min_x: i32,
        pub min_y: i32,
        pub max_x: i32,
        pub max_y: i32,
    }

    // The boxes and the probe counter. Both fields are private.
    pub struct Boxes {
        b: Vec<Aabb>,
        probes: Ghost<nat>,
    }

    impl Boxes {
        pub closed spec fn view(&self) -> Seq<Aabb> {
            self.b@
        }

        // the number of probes made so far
        pub closed spec fn cost(&self) -> nat {
            self.probes@
        }

        pub fn len(&self) -> (n: usize)
            ensures
                n == self@.len(),
        {
            self.b.len()
        }

        // Does box j start at or before the right edge of box i? Costs 1.
        pub fn x_reaches(&mut self, i: usize, j: usize) -> (r: bool)
            requires
                i < old(self)@.len(),
                j < old(self)@.len(),
            ensures
                final(self)@ == old(self)@,
                final(self).cost() == old(self).cost() + 1,
                r == (old(self)@[j as int].min_x <= old(self)@[i as int].max_x),
        {
            proof {
                self.probes@ = self.probes@ + 1;
            }
            self.b[j].min_x <= self.b[i].max_x
        }

        // Do boxes i and j overlap on the y axis? Costs 1.
        pub fn y_overlap(&mut self, i: usize, j: usize) -> (r: bool)
            requires
                i < old(self)@.len(),
                j < old(self)@.len(),
            ensures
                final(self)@ == old(self)@,
                final(self).cost() == old(self).cost() + 1,
                r == (old(self)@[i as int].min_y <= old(self)@[j as int].max_y
                    && old(self)@[j as int].min_y <= old(self)@[i as int].max_y),
        {
            proof {
                self.probes@ = self.probes@ + 1;
            }
            self.b[i].min_y <= self.b[j].max_y && self.b[j].min_y <= self.b[i].max_y
        }
    }
}

use world::{Aabb, Boxes};

// min <= max on both axes
spec fn wf(b: Aabb) -> bool {
    b.min_x <= b.max_x && b.min_y <= b.max_y
}

// on the x axis, neither box ends before the other starts
spec fn x_overlap(a: Aabb, b: Aabb) -> bool {
    a.min_x <= b.max_x && b.min_x <= a.max_x
}

// on each axis, neither box ends before the other starts
spec fn overlaps(a: Aabb, b: Aabb) -> bool {
    x_overlap(a, b) && a.min_y <= b.max_y && b.min_y <= a.max_y
}

// by left edge
spec fn sorted(s: Seq<Aabb>) -> bool {
    forall|i: int, j: int| 0 <= i < j < s.len() ==> s[i].min_x <= s[j].min_x
}

// the pairs of boxes that overlap on the x axis, smaller index first
spec fn xpairs(s: Seq<Aabb>) -> ISet<(int, int)> {
    ISet::new(|p: (int, int)| 0 <= p.0 < p.1 < s.len() && x_overlap(s[p.0], s[p.1]))
}

spec fn xcount(s: Seq<Aabb>) -> nat {
    xpairs(s).len()
}

fn sap(bs: &mut Boxes) -> (out: Vec<(usize, usize)>)
    requires
        sorted(old(bs)@),
        forall|k: int| 0 <= k < old(bs)@.len() ==> wf(#[trigger] old(bs)@[k]),
    ensures
        final(bs)@ == old(bs)@,
        forall|p: (usize, usize)| #[trigger]
            out@.contains(p) <==> p.0 < p.1 < old(bs)@.len()
                && overlaps(old(bs)@[p.0 as int], old(bs)@[p.1 as int]),
        out@.no_duplicates(),
        final(bs).cost() <= old(bs).cost() + 2 * xcount(old(bs)@) + old(bs)@.len(),
// END SPEC
{
    let n = bs.len();
    let mut out: Vec<(usize, usize)> = Vec::new();
    let ghost mut paid: ISet<(int, int)> = ISet::empty();
    for i in 0..n
        invariant
            bs@ == old(bs)@,
            n == bs@.len(),
            sorted(bs@),
            forall|k: int| 0 <= k < n ==> wf(#[trigger] bs@[k]),
            forall|p: (usize, usize)| #[trigger]
                out@.contains(p) <==> p.0 < i && p.0 < p.1 < n
                    && overlaps(bs@[p.0 as int], bs@[p.1 as int]),
            out@.no_duplicates(),
            paid.finite(),
            forall|p: (int, int)| #[trigger] paid.contains(p) ==> p.0 < i && xpairs(bs@).contains(p),
            bs.cost() <= old(bs).cost() + 2 * paid.len() + i,
    {
        let mut j = i + 1;
        while j < n
            invariant_except_break
                bs.cost() <= old(bs).cost() + 2 * paid.len() + i,
            invariant
                bs@ == old(bs)@,
                n == bs@.len(),
                sorted(bs@),
                forall|k: int| 0 <= k < n ==> wf(#[trigger] bs@[k]),
                i < j <= n,
                forall|p: (usize, usize)| #[trigger]
                    out@.contains(p) <==> (p.0 < i || (p.0 == i && p.1 < j)) && p.0 < p.1 < n
                        && overlaps(bs@[p.0 as int], bs@[p.1 as int]),
                out@.no_duplicates(),
                paid.finite(),
                forall|p: (int, int)| #[trigger]
                    paid.contains(p) ==> (p.0 < i || (p.0 == i && p.1 < j)) && xpairs(bs@).contains(p),
            ensures
                j < n ==> bs@[j as int].min_x > bs@[i as int].max_x,
                bs.cost() <= old(bs).cost() + 2 * paid.len() + i + 1,
            decreases n - j,
        {
            if !bs.x_reaches(i, j) {
                // WHY: this probe pays for no pair. It is the one extra probe of row i.
                break;
            }
            // WHY: (i, j) overlaps on x, so it pays for this probe and for the y probe below.
            proof {
                paid = paid.insert((i as int, j as int));
            }
            if bs.y_overlap(i, j) {
                broadcast use vstd::seq_lib::group_seq_properties;
                assert(!out@.contains((i, j)));
                out.push((i, j));
            }
            j = j + 1;
        }
    }
    proof {
        lemma_paid_bound(bs@, paid);
    }
    out
}

// The pairs (a, c) with a < c < n: every pair a sweep over n boxes could ever look at.
spec fn triangle(n: nat) -> ISet<(int, int)> {
    ISet::new(|p: (int, int)| 0 <= p.0 < p.1 < n)
}

// The pairs (0, c), (1, c), ..., (m - 1, c).
spec fn column(m: nat, c: int) -> ISet<(int, int)> {
    ISet::new(|p: (int, int)| 0 <= p.0 < m && p.1 == c)
}

// MILESTONE (optional: change or delete)
// One column is finite: it grows by one pair at a time.
proof fn lemma_column_finite(m: nat, c: int)
    ensures
        column(m, c).finite(),
    decreases m,
{
    if m == 0 {
        assert(column(m, c) =~= ISet::empty());
    } else {
        lemma_column_finite((m - 1) as nat, c);
        assert(column(m, c) =~= column((m - 1) as nat, c).insert((m - 1, c)));
    }
}

// MILESTONE (optional: change or delete)
// All pairs of n boxes: the pairs of the first n - 1 boxes, and one more column.
proof fn lemma_triangle_finite(n: nat)
    ensures
        triangle(n).finite(),
    decreases n,
{
    if n == 0 {
        assert(triangle(n) =~= ISet::empty());
    } else {
        let c = (n - 1) as nat;
        lemma_triangle_finite(c);
        lemma_column_finite(c, c as int);
        assert(triangle(n) =~= triangle(c).union(column(c, c as int)));
    }
}

// MILESTONE (optional: change or delete)
// A set that holds only x-overlapping pairs has at most xcount(s) elements.
proof fn lemma_paid_bound(s: Seq<Aabb>, paid: ISet<(int, int)>)
    requires
        forall|p: (int, int)| #[trigger] paid.contains(p) ==> xpairs(s).contains(p),
    ensures
        paid.len() <= xcount(s),
{
    lemma_triangle_finite(s.len());
    lemma_len_subset(xpairs(s), triangle(s.len()));
    lemma_len_subset(paid, xpairs(s));
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The result part is one loop inside another with "exact so far" (R8, R9, W2). For the cost, look at
    one pass of the inner loop: a pair that overlaps on x causes at most two probes, x and y, and
    the only other probe of a row is the x test that ends it. So cost <= 2 * (pairs that overlapped
    on x) + (rows). W1 does this bookkeeping for jars.
H2. `let ghost mut paid: ISet<(int, int)> = ISet::empty();`. Insert (i, j) right after the x test has
    succeeded. Outer: every p in paid has p.0 < i and lies in xpairs(bs@), and the cost is at most
    old cost + 2 * paid.len() + i. Inner: the settled part is p.0 < i || (p.0 == i && p.1 < j),
    for paid and for out. The cost clause of the outer loop holds in the inner loop before each pass
    (invariant_except_break), and the inner `ensures` has + i + 1. Beside the push you need the
    two lines of R9. Finiteness: a column grows by insert (R5), a triangle by union with a column (R6).
H3. inner loop:
        invariant_except_break
            bs.cost() <= old(bs).cost() + 2 * paid.len() + i,
        invariant  (the facts of step 2, i < j <= n, the exact clause, out@.no_duplicates(),)
            paid.finite(),
            forall|p: (int, int)| #[trigger] paid.contains(p) ==>
                (p.0 < i || (p.0 == i && p.1 < j)) && xpairs(bs@).contains(p),
        ensures
            j < n ==> bs@[j as int].min_x > bs@[i as int].max_x,
            bs.cost() <= old(bs).cost() + 2 * paid.len() + i + 1,
        decreases n - j,
    lemma_triangle_finite, n > 0, with c = (n - 1) as nat: both finiteness lemmas for c, then
        assert(triangle(n) =~= triangle(c).union(column(c, c as int)));
    lemma_paid_bound: lemma_triangle_finite(s.len());
        lemma_len_subset(xpairs(s), triangle(s.len())); lemma_len_subset(paid, xpairs(s));
*/
