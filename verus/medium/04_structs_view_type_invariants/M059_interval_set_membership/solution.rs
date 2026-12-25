// M059 | Interval set: membership and validation | 20 min | ISet<int> view, named membership predicate, exists witness, use_type_invariant, runtime validation before construction
// GOAL
//   `mod intervals` holds an IntervalSet: a private Vec iv of pairs p = (lo, hi) of u64, each the
//   half-open interval [lo, hi), the integers x with lo <= x < hi (the given in_iv(p, x)). For an
//   IntervalSet s, its view s@ is cov(s.iv@): the ISet<int> (a set of integers, possibly infinite)
//   of every x that lies in some interval of the list. The frozen #[verifier::type_invariant] inv
//   is valid(iv@): every interval is non-empty (lo < hi), and for i < j interval i ends before
//   interval j starts (iv[i].1 < iv[j].0), so the list is sorted, disjoint and never touching.
//   Implement contains(x), with r == self@.contains(x); lowest(), the least element of the set,
//   or None when the set is empty; and from_vec(v), which checks v at run time and returns Some(s)
//   with s@ == cov(v@), or None, but None only when !valid(v@). The client below the module is
//   given and frozen; it verifies from the contracts alone.
//   The check does not reject every Some for an invalid v: Some(s) passes whenever s@ == cov(v@), for
//   example the empty set for the list [(3, 3)]. The plain solution returns None there.
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes);
//   W1 combines R3 and R1 on another question.
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each method below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · contains
  Given (frozen, nothing to write): in_iv, valid, cov, the view, and inv = valid(iv@).
  1. A scan: i from 0 while i < self.iv.len(); at the first interval that holds x (test
     lo <= x && x < hi on self.iv[i]) return true; after the loop return false.           (R2)
  2. Invariant: no interval among the first i holds x:
       forall|k: int| 0 <= k < i ==> !in_iv(self.iv@[k], x as int)                         R2
     After the loop it rules out every k, which is the `false` case: self@.contains(x) is
     an `exists` over in_iv. in_iv is the readable spelling; since it is an open spec fn,
     the unfolded bounds !(lo <= x && x < hi) verify just as well.
  3. Before `return true`, name the witness: assert in_iv of interval i and x. The view's
     `exists` is used only at an in_iv term, and the `if` tests the bounds, not in_iv.       R1
  contains needs no use_type_invariant: a plain scan is right for any list.
  Checkpoints (measured on the solution). Without step 3: "postcondition not satisfied" at
  the `return true`, on `r == self@.contains(x as int)`, ✘ old(self).view().contains(old(x)).
  Without step 2's invariant: the same error at the final `false`, ✘ old(self).view()
  .contains(old(x)) and ✘ r.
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

        pub fn contains(&self, x: u64) -> (r: bool)
            ensures
                r == self@.contains(x as int),
// END SPEC
        {
            let mut i: usize = 0;
            while i < self.iv.len()
                invariant
                    i <= self.iv.len(),
                    forall|k: int| 0 <= k < i ==> !in_iv(#[trigger] self.iv@[k], x as int),
                decreases self.iv.len() - i,
            {
                if self.iv[i].0 <= x && x < self.iv[i].1 {
                    assert(in_iv(self.iv@[i as int], x as int));
                    return true;
                }
                i += 1;
            }
            false
        }

        /* SKELETON · lowest
          1. Ask for the invariant of self: valid(self.iv@) becomes known, with both of its
             foralls.                                                                       R3
          2. An empty list covers nothing: return None.
          3. Otherwise the answer is the first interval's lo, m = self.iv[0].0. Name the witness
             as in contains: in_iv of interval 0 and m. It holds because lo < hi (step 1).
             Steps 1 and 3 together are W1's pattern, with one witness instead of two.   R1, W1
             m is also the least element: every interval j > 0 starts after interval 0 ends,
             and step 1 already gives that, with nothing to add.                           (R3)
          Checkpoints (measured on the solution). Without step 1: "assertion failed" on the
          witness, ✘ m < self.iv.view().index(0).1, plus "postcondition not satisfied" on the
          match. Without the witness: "postcondition not satisfied", ✘
          old(self).view().contains(m).
        */
// BEGIN SPEC
        pub fn lowest(&self) -> (r: Option<u64>)
            ensures
                match r {
                    Some(m) => self@.contains(m as int) && forall|y: int| #[trigger] self@.contains(y) ==> m <= y,
                    None => forall|y: int| !#[trigger] self@.contains(y),
                },
// END SPEC
        {
            proof { use_type_invariant(self); }
            if self.iv.len() == 0 {
                None
            } else {
                let m = self.iv[0].0;
                assert(in_iv(self.iv@[0], m as int));
                Some(m)
            }
        }

        /* SKELETON · from_vec
          1. Check v at run time with a scan i over v. Return None at the first entry with
             lo >= hi, or (for i > 0) whose previous interval does not end before it starts,
             v[i - 1].1 >= v[i].0: one `if` with `||`. That return proves !valid(v@) by itself:
             the entry that failed the check is the counterexample.                         R4
          2. Invariants: what valid says, restricted to the first i entries: every v[k] with
             k < i is non-empty, and every pair k < l < i is ordered, v[k].1 < v[l].0. Pairwise,
             as valid states it, not only neighbours.                                       R4
          3. The check compares only neighbours, so a new pair (k, i) with k < i - 1 must come
             from the chain v[k].1 < v[i - 1].0 < v[i - 1].1 < v[i].0. The pairwise invariant
             at (k, i - 1) is used only where the term v@[i - 1].0 appears: mention it in
             an assert of a fact already known, guarded by i > 0.                           R5
          4. After the loop the invariants at i == v.len() are valid(v@): return
             Some(IntervalSet { iv: v }). Inside the module the view's body is known, so
             s@ == cov(v@) needs nothing more.                                             (R4)
          Checkpoints (measured on the solution). Without step 3: "invariant not satisfied at
          end of loop body" on the pairwise invariant. With no loop at all, only
          Some(IntervalSet { iv: v }): "constructed value may fail to meet its declared type
          invariant", ✘ on both conjuncts of valid (tmp% is the new value). With the pairwise
          invariant weakened to neighbours (v[k - 1].1 < v[k].0): the same error at the literal
          after the loop, ✘ on the pairwise conjunct only.
        */
// BEGIN SPEC
        pub fn from_vec(v: Vec<(u64, u64)>) -> (r: Option<IntervalSet>)
            ensures
                match r {
                    Some(s) => s@ == cov(v@),
                    None => !valid(v@),
                },
// END SPEC
        {
            let mut i: usize = 0;
            while i < v.len()
                invariant
                    i <= v.len(),
                    forall|k: int| 0 <= k < i ==> #[trigger] v@[k].0 < v@[k].1,
                    forall|k: int, l: int| 0 <= k < l < i ==> #[trigger] v@[k].1 < #[trigger] v@[l].0,
                decreases v.len() - i,
            {
                if v[i].0 >= v[i].1 || (i > 0 && v[i - 1].1 >= v[i].0) {
                    return None;
                }
                // WHY: the pairwise invariant at (k, i - 1) fires only on the term v@[i - 1].0.
                assert(i > 0 ==> v@[i - 1].0 < v@[i - 1].1);
                i += 1;
            }
            Some(IntervalSet { iv: v })
        }
    }
}

// Given: a client outside the module. It cannot see iv or inv, and the view's body is hidden;
// it verifies from the ensures of from_vec and contains alone.
// BEGIN SPEC
use intervals::{IntervalSet, in_iv};

fn client() {
    let mut v: Vec<(u64, u64)> = Vec::new();
    v.push((1, 3));
    v.push((5, 8));
    let ghost g = v@;
    match IntervalSet::from_vec(v) {
        Some(s) => {
            let b = s.contains(6);
            assert(in_iv(g[1], 6));
            assert(b);
            let c = s.contains(4);
            assert(!c);
        },
        None => {
            assert(false);
        },
    }
}
// END SPEC

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. contains is R2's scan with R1's witness at the `return true`, both written with in_iv.
    lowest is the first interval's lo, once the invariant is known (R3, then R1 as in W1).
    from_vec is a validation scan whose invariants are valid's two foralls on the first i
    entries (R4).
H2. contains: invariant "no k < i has in_iv(self.iv@[k], x)" (R2), and an in_iv assert before
    `return true` (R1). lowest: use_type_invariant(self), then the same kind of in_iv assert for
    interval 0. from_vec: return None on lo >= hi or (i > 0 and) v[i - 1].1 >= v[i].0; keep both
    foralls of valid for k, l < i; and mention v@[i - 1].0 so the pairwise one reaches the new
    entry (R5).
H3. contains: invariant forall|k: int| 0 <= k < i ==> !in_iv(self.iv@[k], x as int);
        before return true: assert(in_iv(self.iv@[i as int], x as int));
    from_vec: invariant forall|k: int| 0 <= k < i ==> v@[k].0 < v@[k].1,
        forall|k: int, l: int| 0 <= k < l < i ==> v@[k].1 < v@[l].0;
        in the body, after the check: assert(i > 0 ==> v@[i - 1].0 < v@[i - 1].1);
*/
