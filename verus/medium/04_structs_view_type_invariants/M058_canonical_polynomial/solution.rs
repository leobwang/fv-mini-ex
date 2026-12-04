// M058 | Canonical polynomial | 15-20 min | #[verifier::type_invariant], canonical form, use_type_invariant on two values, witness for inequality, Vec::pop, trimming loop
// GOAL
//   `mod poly` holds a Poly with one private field c: Vec<i64>, the coefficients of the polynomial
//   c[0] + c[1]·x + c[2]·x² + …, lowest degree first. p.coeff(k) is the coefficient of x^k: c[k]
//   for k < c.len(), and 0 past the end. The frozen #[verifier::type_invariant] inv keeps every Poly
//   canonical: c has no trailing zero (c is empty, or its last entry is not 0), so each polynomial
//   has exactly one representation. Implement from_vec(v), the Poly whose coeff(k) is v[k] (0 past
//   v's end), and same(&self, o), true exactly when the two have the same coeff(k) for every k:
//   with the canonical form, comparing representations decides it. No polynomial arithmetic. The
//   view, inv, coeff and the client below the module are given and frozen; the client verifies
//   from the contracts alone.
//
// GUIDE
//   Entries R1–R5, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes; R3 has no step, only probes to uncomment).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · from_vec
  1. Take v over in a local, `let mut w = v;`. Spec code (invariants) may still name v.       R1
  2. A trimming loop: while w is non-empty and its last entry is 0, pop it. Test the length
     first in the `&&`, so that w.len() - 1 and the index w[w.len() - 1] are safe.         R1, R2
  3. Invariants (the loop never changes v), with decreases w.len(). R2 has the first two. The
     third is new: from_vec's ensures speaks about v's slots past w's end, and R2's does not
     (R2's probe on the popped slots fails), so state what holds of every popped slot.
       w is no longer than v                     w.len() <= v.len()                            R2
       what is left agrees with v                forall|k: int| 0 <= k < w.len() ==> …          R2
       every entry popped was 0                  forall|k: int| w.len() <= k < v.len() ==> …   (R2)
  4. After the loop, build the Poly once, from w. The negated loop condition is inv for w;
     inside the module coeff's body is known, so the invariants give the ensures: v[k] below
     w.len(), 0 from w.len() on (popped zeros, then past v's end).                             R3
  Checkpoints (measured on the solution). The stub's Poly { c: Vec::new() } is a valid Poly,
  but "postcondition not satisfied" on the ensures. Without the loop, Poly { c: v }: "constructed value
  may fail to meet its declared type invariant". With the `&&` reversed (index first): "possible
  arithmetic underflow/overflow" on w.len() - 1, ✘ `0 <= tmp% - 1`. Without the "popped was 0"
  invariant, or without `w.len() <= v.len()`: "postcondition not satisfied" on the ensures.
  Without the "agrees with v" invariant: "invariant not satisfied at end of loop body" on the
  "popped was 0" line, and "postcondition not satisfied".
*/
// BEGIN SPEC
mod poly {
    use vstd::prelude::*;

    pub struct Poly {
        c: Vec<i64>,
    }

    impl View for Poly {
        type V = Seq<i64>;

        closed spec fn view(&self) -> Seq<i64> {
            self.c@
        }
    }

    impl Poly {
        // Canonical form: no trailing zero.
        #[verifier::type_invariant]
        spec fn inv(self) -> bool {
            self.c.len() > 0 ==> self.c@.last() != 0
        }

        // The coefficient of x^k: c[k], and 0 past the end.
        pub closed spec fn coeff(self, k: nat) -> int {
            if k < self@.len() {
                self@[k as int] as int
            } else {
                0
            }
        }

        pub fn from_vec(v: Vec<i64>) -> (p: Poly)
            ensures
                forall|k: nat| #[trigger] p.coeff(k) == (if k < v.len() { v[k as int] as int } else { 0 }),
// END SPEC
        {
            let mut w = v;
            while w.len() > 0 && w[w.len() - 1] == 0
                invariant
                    w.len() <= v.len(),
                    forall|k: int| 0 <= k < w.len() ==> w[k] == v[k],
                    forall|k: int| w.len() <= k < v.len() ==> v[k] == 0,
                decreases w.len(),
            {
                w.pop();
            }
            Poly { c: w }
        }

        /* SKELETON · same
          1. Ask for the invariant of both values: self, and the second Poly o.               R4
          2. Different lengths: return false. The goal is then `!forall|k| …`, which needs a
             witness k. The canonical form supplies one: at the last index of the longer
             Poly, its coeff is not 0 (its inv), while the shorter one's is 0 (past its end).
             Assert the two coeffs differ there, once for each order of the lengths.          R4, R5
          3. Same length: a loop over i comparing c[i] with o.c[i]. Its invariants: both
             lengths equal to the loop bound (restated: loop isolation hides the earlier `if`),
             and the entries below i equal. On a mismatch, return false with the witness i.
             (W1's `i <= len` is optional here: the loop condition gives i < n for the reads,
             and its negation i >= n after the loop.)                                    R5, W1
          4. After the loop return true: the entries agree below the length, and both coeffs are
             0 from there on, which the verifier sees without help.
          Another route verifies too: vstd's == on two Vecs, `let r = self.c == o.c;`, in place of
          step 3's loop. A false r still needs step 1 and step 2's witnesses, and for equal lengths
          a differing index picked with `choose`, which this guide does not cover.
          Checkpoints (measured on the solution). The stub's false: "postcondition not
          satisfied" on `r == (forall …)`. Without use_type_invariant(o): "assertion
          failed" on the witness assert of the branch where o is the longer one; without
          use_type_invariant(self), on the other branch's. Without the witness assert of step 2
          or of step 3: "postcondition not satisfied" on `r == (forall …)`, ✘ `r`. Without the
          restated length of o (or of self): "precondition not satisfied" on the read c[i] of
          that Poly, and "assertion failed" on the loop's witness assert.
        */
// BEGIN SPEC
        pub fn same(&self, o: &Poly) -> (r: bool)
            ensures
                r == (forall|k: nat| self.coeff(k) == o.coeff(k)),
// END SPEC
        {
            proof {
                use_type_invariant(self);
                use_type_invariant(o);
            }
            let n = self.c.len();
            let m = o.c.len();
            if n != m {
                // WHY: the canonical form gives the witness: the longer one's last entry is not 0.
                proof {
                    if n > m {
                        assert(self.coeff((n - 1) as nat) != o.coeff((n - 1) as nat));
                    } else {
                        assert(self.coeff((m - 1) as nat) != o.coeff((m - 1) as nat));
                    }
                }
                return false;
            }
            let mut i = 0;
            while i < n
                invariant
                    n == self.c.len(),
                    n == o.c.len(),
                    forall|k: int| 0 <= k < i ==> self.c[k] == o.c[k],
                decreases n - i,
            {
                if self.c[i] != o.c[i] {
                    proof {
                        assert(self.coeff(i as nat) != o.coeff(i as nat));
                    }
                    return false;
                }
                i += 1;
            }
            true
        }
    }
}

// Given: a client outside the module. It cannot see c, the view's body, coeff's body or inv; it
// verifies from the ensures of from_vec and same alone.
// BEGIN SPEC
use poly::Poly;

fn client() {
    let p = Poly::from_vec(vec![3, 0, 5, 0, 0]);
    let q = Poly::from_vec(vec![3, 0, 5]);
    let s = Poly::from_vec(vec![3, 1]);
    assert(p.coeff(2) == 5 && p.coeff(4) == 0);
    let r1 = p.same(&q);
    assert(r1);
    let r2 = p.same(&s);
    assert(!r2);
}
// END SPEC

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. from_vec: build the Poly only once its invariant holds, after trimming the trailing zeros off a
    local Vec (R1, R2, R3). same: a `false` result needs a witness k where the coeffs differ (R5),
    and when the lengths differ only the two invariants can supply it (R4).
H2. from_vec: R2's loop with 0 for the space, R2's two invariants plus one for the popped slots
    of v (each was 0), then Poly { c: w }. same: ask for both
    invariants; if the lengths differ, the witness is the longer one's last index (its last entry
    is not 0, and the shorter one has 0 there); otherwise W1's loop over both c's, with the
    equal lengths restated in the invariant, and the mismatching i as the witness.
H3. from_vec invariants: w.len() <= v.len(), forall|k: int| 0 <= k < w.len() ==> w[k] == v[k],
        forall|k: int| w.len() <= k < v.len() ==> v[k] == 0.
    same, lengths n = self.c.len() > m = o.c.len():
        proof { assert(self.coeff((n - 1) as nat) != o.coeff((n - 1) as nat)); }
    same, loop: invariant n == self.c.len(), n == o.c.len(),
        forall|k: int| 0 <= k < i ==> self.c[k] == o.c[k]; on a mismatch
        proof { assert(self.coeff(i as nat) != o.coeff(i as nat)); } return false;
*/
