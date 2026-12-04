// H027 | Interval set: insert with coalescing | 1-2 h | ISet<int> view, ISet extensionality, choose, union equation invariant, provenance invariant, functional rebuild under a type invariant, coalescing touching intervals
// GOAL
//   `mod intervals` holds M059's IntervalSet: a private Vec iv of pairs p = (lo, hi) of u64, each
//   the half-open interval [lo, hi), the integers x with lo <= x < hi (the given in_iv(p, x)). Its
//   view, written self@, is cov(iv@): the ISet<int> (a set of integers, possibly infinite) of
//   every x in some interval of the list. The frozen #[verifier::type_invariant] inv is
//   valid(iv@): every lo < hi, and for i < j interval i ends before interval j starts
//   (iv[i].1 < iv[j].0), so the list is sorted, disjoint and never touching. span(a, b) is the
//   ISet of the integers x with a <= x < b. In the comments, s[0..i] is short for
//   s.subrange(0, i), the first i entries of s (not Verus syntax: write s.subrange(0, i)).
//   Implement insert(lo, hi), for lo < hi: return a NEW IntervalSet r whose view is the old view
//   united with span(lo, hi): r@ == self@.union(span(lo, hi)). Intervals that overlap [lo, hi) or
//   touch it (end at lo, or start at hi) must be merged with it into one, since valid forbids
//   touching. Build r's list in a local Vec and construct the struct once, at the end: that literal
//   is where inv is checked. empty() and the client below the module are given and frozen; the
//   client verifies from the contracts alone. The three helpers marked MILESTONE are optional.
//
// GUIDE
//   Entries R1–R6: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   insert has a SKELETON: the order in which those entries and the milestones are used.

use vstd::prelude::*;

verus! {

/* SKELETON · insert
  Given (frozen, nothing to write): in_iv, valid, cov, span, the view, inv = valid(iv@), empty().
  The answer's list is built in a local Vec out by three scans over i, then returned once as
  IntervalSet { iv: out }.
  0. Ask for the invariant of self (E089); name s = self.iv@ (ghost) and n = self.iv.len(); s[0..i]
     below is s.subrange(0, i), the first i entries (in code write s.subrange(0, i as int)). Inside
     a loop body the facts from before the loop are forgotten (loop isolation, M037 R3): restate
     s == self.iv@ and n == s.len() in every loop, and valid(s) in the loops of phases 2 and 3.
  1. Phase 1, milestone copy_before: copy every interval that ends before lo (iv[k].1 < lo) and
     stop at the first that does not. Keep that index as a ghost i0.                      (M059 R2)
  2. Phase 2: merge every interval that starts at or before hi (iv[i].0 <= hi: one that starts AT
     hi touches, and must merge) into a running pair (cur_lo, cur_hi), which starts as (lo, hi)
     and takes the min of the lows and the max of the highs. Invariants:
       i0 <= i <= n, and copy_before's fact about s[i0]: it does not end before lo
       the running equation: cov(out@) united with span(cur_lo, cur_hi) equals cov(s[0..i])
         united with span(lo, hi)                                                          R4
       where the pair came from: cur_lo is lo, or (once i0 < i) s[i0].0; cur_hi is hi, or
         (once i0 < i) s[i - 1].1; and cur_lo <= lo, hi <= cur_hi. The guard i0 < i matters:
         before the first merge i - 1 may be -1 and i0 may be n, both out of range, so the
         unguarded form says nothing                                                R5
     Body: milestone lemma_cov_prefix for the longer prefix (R3); remember the old pair in ghost
     variables; after the updates, assert the new left side, written with the NEW pair
     span(cur_lo, cur_hi), equal to the old left side (old pair) united with span(a, b) for
     s[i] = (a, b): the old left side then appears in it as a term.                       R4
  3. Phase 3: push (cur_lo, cur_hi), after lemma_cov_push for it, then copy the rest. Invariants:
       valid(out@), and every entry of out ends before s[i] starts (when i < n)            R6
       cov(out@) == cov(s[0..i]) united with span(lo, hi)
     Body: lemma_cov_prefix (R3) and lemma_cov_push, then push.                          (W2)
  4. After the loop, s.subrange(0, n) =~= s turns the invariant into the ensures; return the
     literal, where inv is checked once.                                                    R6
  Milestones: lemma_cov_push is W1 (R1 + R2) on the exercise's objects; lemma_cov_prefix is R3.
  Checkpoints (measured on the solution). The stub's literal with an empty Vec: "postcondition
  not satisfied" on `r@ == self@.union(span(lo as int, hi as int))`. Without step 2's regroup
  assert: "invariant not satisfied at end of loop body" on the running equation; asserting the
  goal directly, `cov(out@).union(span(cur_lo as int, cur_hi as int)) =~= cov(s.subrange(0, i +
  1)).union(span(lo as int, hi as int))`, gives "assertion failed" on that assert. Phase 2 with
  `self.iv[i].0 < hi` (an interval touching at hi is not merged): "invariant not satisfied before
  loop" on phase 3's `i < n ==> forall|k: int| 0 <= k < out.len() ==> … out@[k].1 < s[i as int].0`.
  Phase 1 copying an interval that ends AT lo (`<= lo` in copy_before's loop test, its invariant
  and its ensures `forall … self.iv@[k].1 <= lo`; changing the test alone fails copy_before's own
  invariant instead): "invariant not satisfied before loop" on `valid(out@)`. Without step 2's
  invariant on cur_hi: the same error on phase 3's `i < n ==> forall…`; without the one on cur_lo:
  on `valid(out@)`. Without `cur_lo <= lo`: the same, on `valid(out@)` only (the regroup still
  passes); without `hi <= cur_hi`: "assertion failed" on the regroup assert, and that error on
  `valid(out@)`. With the guard i0 < i dropped from cur_hi's: "invariant not satisfied at end
  of loop body" on `cur_hi == hi || cur_hi == s[i - 1].1`, and the rest of insert runs out
  of resources ("Resource limit (rlimit) exceeded" on `pub fn insert`); from cur_lo's:
  "invariant not satisfied before loop" on `valid(out@)`. Without valid(s) in phase 2's loop:
  "invariant not satisfied at end of loop body" on both provenance invariants and "assertion
  failed" on the regroup assert. Without valid(out@) in phase 3: "constructed value may fail to
  meet its declared type invariant" at the literal, ✘ tmp%.iv.view().index(i).0 <
  tmp%.iv.view().index(i).1 and ✘ tmp%.iv.view().index(i).1 < tmp%.iv.view().index(j).0 (tmp% is
  the new value). Without s == self.iv@ in phase 2's loop:
  "precondition not satisfied" on `self.iv[i]`; in phase 3's, that and "invariant not satisfied at
  end of loop body" on `valid(out@)`. Without step 4's =~=: "postcondition not satisfied" on the
  ensures.
*/
// BEGIN SPEC
mod intervals {
    use vstd::prelude::*;

    pub open spec fn in_iv(p: (u64, u64), x: int) -> bool {
        p.0 <= x && x < p.1
    }

    pub open spec fn valid(s: Seq<(u64, u64)>) -> bool {
        &&& forall|i: int| 0 <= i < s.len() ==> #[trigger] s[i].0 < s[i].1
        &&& forall|i: int, j: int| 0 <= i < j < s.len() ==> #[trigger] s[i].1 < #[trigger] s[j].0
    }

    pub open spec fn cov(s: Seq<(u64, u64)>) -> ISet<int> {
        ISet::new(|x: int| exists|i: int| 0 <= i < s.len() && #[trigger] in_iv(s[i], x))
    }

    pub open spec fn span(lo: int, hi: int) -> ISet<int> {
        ISet::new(|x: int| lo <= x && x < hi)
    }

    pub struct IntervalSet {
        iv: Vec<(u64, u64)>,
    }

    impl View for IntervalSet {
        type V = ISet<int>;

        closed spec fn view(&self) -> ISet<int> {
            cov(self.iv@)
        }
    }

    impl IntervalSet {
        #[verifier::type_invariant]
        spec fn inv(self) -> bool {
            valid(self.iv@)
        }

        pub fn empty() -> (r: IntervalSet)
            ensures
                r@ == ISet::<int>::empty(),
        {
            IntervalSet { iv: Vec::new() }
        }

        pub fn insert(&self, lo: u64, hi: u64) -> (r: IntervalSet)
            requires
                lo < hi,
            ensures
                r@ == self@.union(span(lo as int, hi as int)),
// END SPEC
        {
            proof { use_type_invariant(self); }
            let ghost s = self.iv@;
            let n = self.iv.len();
            let (mut out, mut i) = self.copy_before(lo);
            let ghost i0 = i;
            let mut cur_lo = lo;
            let mut cur_hi = hi;
            while i < n && self.iv[i].0 <= hi
                invariant
                    s == self.iv@,
                    n == s.len(),
                    valid(s),
                    i0 <= i <= n,
                    i0 < n ==> lo <= s[i0 as int].1,
                    cur_lo <= lo,
                    hi <= cur_hi,
                    cur_lo == lo || (i0 < i && cur_lo == s[i0 as int].0),
                    cur_hi == hi || (i0 < i && cur_hi == s[i - 1].1),
                    cov(out@).union(span(cur_lo as int, cur_hi as int)) == cov(s.subrange(0, i as int)).union(span(lo as int, hi as int)),
                decreases n - i,
            {
                let (a, b) = self.iv[i];
                let ghost (old_lo, old_hi) = (cur_lo, cur_hi);
                proof { lemma_cov_prefix(s, i as int); }
                if a < cur_lo {
                    cur_lo = a;
                }
                if b > cur_hi {
                    cur_hi = b;
                }
                // WHY: the invariant's equation is used only where its left side appears as a term.
                assert(cov(out@).union(span(cur_lo as int, cur_hi as int)) == cov(out@).union(span(old_lo as int, old_hi as int)).union(span(a as int, b as int)));
                i += 1;
            }
            proof { lemma_cov_push(out@, (cur_lo, cur_hi)); }
            out.push((cur_lo, cur_hi));
            while i < n
                invariant
                    s == self.iv@,
                    n == s.len(),
                    valid(s),
                    i <= n,
                    valid(out@),
                    i < n ==> forall|k: int| 0 <= k < out.len() ==> #[trigger] out@[k].1 < s[i as int].0,
                    cov(out@) == cov(s.subrange(0, i as int)).union(span(lo as int, hi as int)),
                decreases n - i,
            {
                proof {
                    lemma_cov_prefix(s, i as int);
                    lemma_cov_push(out@, s[i as int]);
                }
                out.push(self.iv[i]);
                i += 1;
            }
            assert(s.subrange(0, n as int) =~= s);
            IntervalSet { iv: out }
        }
    }

    impl IntervalSet {
        // MILESTONE (optional: change or delete)
        // Phase 1: copy the intervals that end before lo; r.1 is the first index that does not.
        fn copy_before(&self, lo: u64) -> (r: (Vec<(u64, u64)>, usize))
            ensures
                r.1 <= self.iv.len(),
                r.0@ == self.iv@.subrange(0, r.1 as int),
                forall|k: int| 0 <= k < r.1 ==> #[trigger] self.iv@[k].1 < lo,
                r.1 < self.iv.len() ==> lo <= self.iv@[r.1 as int].1,
        {
            let mut out: Vec<(u64, u64)> = Vec::new();
            let mut i: usize = 0;
            while i < self.iv.len() && self.iv[i].1 < lo
                invariant
                    i <= self.iv.len(),
                    out@ == self.iv@.subrange(0, i as int),
                    forall|k: int| 0 <= k < i ==> #[trigger] self.iv@[k].1 < lo,
                decreases self.iv.len() - i,
            {
                out.push(self.iv[i]);
                i += 1;
            }
            (out, i)
        }
    }

    // MILESTONE (optional: change or delete)
    // Pushing an interval p adds exactly the integers of p to the coverage (W1 in the guide).
    pub proof fn lemma_cov_push(s: Seq<(u64, u64)>, p: (u64, u64))
        ensures
            cov(s.push(p)) == cov(s).union(span(p.0 as int, p.1 as int)),
    {
        let q = s.push(p);
        assert forall|x: int| #[trigger] cov(q).contains(x) == cov(s).union(span(p.0 as int, p.1 as int)).contains(x) by {
            if cov(s).contains(x) {
                let i = choose|i: int| 0 <= i < s.len() && #[trigger] in_iv(s[i], x);
                assert(in_iv(q[i], x));
            }
            if in_iv(p, x) {
                assert(in_iv(q[s.len() as int], x));
            }
        }
    }

    // MILESTONE (optional: change or delete)
    // The same for a prefix of s one entry longer (R3 in the guide).
    pub proof fn lemma_cov_prefix(s: Seq<(u64, u64)>, i: int)
        requires
            0 <= i < s.len(),
        ensures
            cov(s.subrange(0, i + 1)) == cov(s.subrange(0, i)).union(span(s[i].0 as int, s[i].1 as int)),
    {
        assert(s.subrange(0, i + 1) =~= s.subrange(0, i).push(s[i]));
        lemma_cov_push(s.subrange(0, i), s[i]);
    }
}

// Given: a client outside the module. It cannot see iv or inv, and the view's body is hidden;
// it verifies from the ensures of empty and insert alone.
// BEGIN SPEC
use intervals::IntervalSet;

fn client() {
    let set = IntervalSet::empty();
    let set = set.insert(1, 3);
    let set = set.insert(5, 8);
    let set = set.insert(3, 5);
    assert(set@.contains(4));
    assert(set@.contains(7));
    assert(!set@.contains(8));
    assert(!set@.contains(0));
}
// END SPEC

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Start with the milestones. copy_before is a copy loop whose invariant is "out is the prefix
    s[0..i]" (s.subrange(0, i)) plus "every interval so far ends before lo". lemma_cov_push is
    W1 with in_iv for serves and span for ends (R1, R2); lemma_cov_prefix is R3 around it. Then
    insert's phases 2 and 3 (R4, R5, R6), merging with `<= hi` so that touching intervals merge.
H2. Phase 2 keeps the running equation cov(out@) ∪ span(cur_lo, cur_hi) == cov(s[0..i]) ∪
    span(lo, hi) (R4) and says where the pair came from (R5): cur_lo is lo, or (once i0 < i)
    s[i0].0; cur_hi is hi, or (once i0 < i) s[i - 1].1. Phase 3 keeps valid(out@), "every entry
    of out ends before s[i] starts" (R6), and cov(out@) == cov(s[0..i]) ∪ span(lo, hi). Restate
    s == self.iv@, n == s.len() and valid(s) in the loops.
H3. Phase 2 provenance invariants, with the guard:
      cur_lo == lo || (i0 < i && cur_lo == s[i0 as int].0),
      cur_hi == hi || (i0 < i && cur_hi == s[i - 1].1),
    Phase 2 body: `let (a, b) = self.iv[i];` (the interval being merged), then
    `let ghost (old_lo, old_hi) = (cur_lo, cur_hi);`, lemma_cov_prefix(s, i as int), the two
    updates (cur_lo = a if a < cur_lo; cur_hi = b if b > cur_hi), then
      assert(cov(out@).union(span(cur_lo as int, cur_hi as int))
             == cov(out@).union(span(old_lo as int, old_hi as int))
                         .union(span(a as int, b as int)));
    phase 3 invariant: i < n ==> forall|k: int| 0 <= k < out.len() ==> #[trigger] out@[k].1 < s[i as int].0;
    after the loops: assert(s.subrange(0, n as int) =~= s);
*/
