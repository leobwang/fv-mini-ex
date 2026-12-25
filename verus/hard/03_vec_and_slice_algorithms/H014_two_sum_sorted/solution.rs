// H014 | Two-sum on a sorted Vec | 30-60 min | two pointers, multi-trigger, pair-exclusion invariant, overflow
// GOAL
//   Given a sorted Vec and a target t, return indices i < j with v[i] + v[j] == t, or None if no
//   such pair exists. Use the two-pointer scan (lo from the left, hi from the right), O(n) for
//   n = v.len().
//
// GUIDE
//   Entries R1–R7: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · two_sum
  1. An empty v has no pair: return None first, so that `v.len() - 1` cannot underflow.        R1
  2. Two pointers lo = 0 and hi = v.len() - 1, one loop `while lo < hi`, and `decreases hi - lo`:
     every pass moves exactly one pointer inward.                                             R2
  3. Invariants. Inside the loop the `requires` are not known (loop isolation, see
     ANNOTATION_EFFECTS.md), so restate what you need:
       sorted(v@)                          restated from `requires`
       lo <= hi < v.len()                  both pointers are valid indices                    R2
       no_pair_outside(v@, t, lo, hi)      the WINDOW: every pair i < j that does not lie      W1
                                           inside [lo, hi] misses t (the first milestone)
     When the loop stops, lo == hi: no pair fits inside the window, so the window invariant is
     the None arm of the ensures.
  4. In the body read a = v[lo] and b = v[hi], and compare a + b with t without computing it
     (R3): b > t first (too big: hi moves), then a == t - b (found: return Some((lo, hi)), R4),
     then a < t - b (too small: lo moves), else hi moves.
  5. The reason each move keeps the window is a milestone lemma: lemma_drop_lo (v[lo] is too
     small for every partner in (lo, hi], all <= v[hi]) and lemma_drop_hi (the mirror image).
     Each is an `assert forall` over the pairs OUTSIDE the new window (the pairs that
     no_pair_outside(.., lo + 1, hi), resp. (.., lo, hi - 1), covers) (R6), whose one new case
     uses sorted on a pair of terms (R5). Call the matching lemma before each move, in a proof
     block (R7).
  Checkpoints. Without step 1: "possible arithmetic underflow/overflow" on `v.len() - 1`.
  Without `decreases`: "loop must have a decreases clause". Without the b > t branch: "possible
  arithmetic underflow/overflow" on `t - b`. Without lo <= hi < v.len(): "precondition not
  satisfied" on v[lo], on v[hi] and on a lemma call. Without the window invariant:
  "postcondition not satisfied" at the final None, and "precondition not satisfied" on the lemma
  calls. Without the restated sorted(v@): "precondition not satisfied" on the lemma calls (with no
  calls: "invariant not satisfied at end of loop body" on the window invariant). Without the lemma
  calls, or with empty milestone bodies: the file still verifies. Verus finds each instance of
  sorted and of the window by itself, since the terms it needs (v[lo], v[hi]) are in the context
  (R5); the calls and the proofs record the argument, and the verifier checks it.
*/
// BEGIN SPEC
spec fn sorted(s: Seq<u64>) -> bool {
    forall|i: int, j: int| 0 <= i < j < s.len() ==> s[i] <= s[j]
}

fn two_sum(v: &Vec<u64>, t: u64) -> (r: Option<(usize, usize)>)
    requires sorted(v@),
    ensures
        match r {
            Some((i, j)) => i < j < v.len() && v[i as int] + v[j as int] == t,
            None => forall|i: int, j: int| 0 <= i < j < v.len() ==> v[i] + v[j] != t,
        },
// END SPEC
{
    if v.len() == 0 {
        return None;
    }
    let mut lo: usize = 0;
    let mut hi: usize = v.len() - 1;
    while lo < hi
        invariant
            sorted(v@), lo <= hi < v.len(),
            no_pair_outside(v@, t, lo as int, hi as int),
        decreases hi - lo,
    {
        let a = v[lo];
        let b = v[hi];
        if b > t {
            proof { lemma_drop_hi(v@, t, lo as int, hi as int); }
            hi = hi - 1;
        } else if a == t - b {
            return Some((lo, hi));
        } else if a < t - b {
            proof { lemma_drop_lo(v@, t, lo as int, hi as int); }
            lo = lo + 1;
        } else {
            proof { lemma_drop_hi(v@, t, lo as int, hi as int); }
            hi = hi - 1;
        }
    }
    None
}

// MILESTONE (optional: change or delete; lemma_drop_lo and lemma_drop_hi use no_pair_outside)
// Loop invariant: every pair that leaves the window [lo, hi] has been ruled out.
spec fn no_pair_outside(s: Seq<u64>, t: u64, lo: int, hi: int) -> bool {
    forall|i: int, j: int| 0 <= i < j < s.len() && (i < lo || j > hi) ==>
        #[trigger] s[i] + #[trigger] s[j] != t
}

// MILESTONE (optional: change or delete)
proof fn lemma_drop_lo(s: Seq<u64>, t: u64, lo: int, hi: int)
    requires sorted(s), 0 <= lo < hi < s.len(), no_pair_outside(s, t, lo, hi), s[lo] + s[hi] < t,
    ensures no_pair_outside(s, t, lo + 1, hi),
{
    assert forall|i: int, j: int| 0 <= i < j < s.len() && (i < lo + 1 || j > hi)
        implies #[trigger] s[i] + #[trigger] s[j] != t by {
        if i == lo && j <= hi {
            assert(s[j] <= s[hi]);
        }
    }
}

// MILESTONE (optional: change or delete)
proof fn lemma_drop_hi(s: Seq<u64>, t: u64, lo: int, hi: int)
    requires sorted(s), 0 <= lo < hi < s.len(), no_pair_outside(s, t, lo, hi), s[lo] + s[hi] > t,
    ensures no_pair_outside(s, t, lo, hi - 1),
{
    assert forall|i: int, j: int| 0 <= i < j < s.len() && (i < lo || j > hi - 1)
        implies #[trigger] s[i] + #[trigger] s[j] != t by {
        if j == hi && i >= lo {
            assert(s[lo] <= s[i]);
        }
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. If v[lo] + v[hi] < t, then v[lo] is too small to pair with anything in (lo, hi] (all <= v[hi]),
    so lo can move right. If the sum is > t, v[hi] is too big for anything in [lo, hi). The loop
    has W1's shape: two pointers (R2), a window invariant, an early return (R4).
H2. Invariant: sorted(v@) restated, lo <= hi < v.len() (R2), no_pair_outside(v@, t, lo, hi). When
    lo == hi the window holds no pair, so no_pair_outside is exactly the None arm. Handle
    v.len() == 0 before the loop (R1). Compare a with t - b only after ruling out b > t (R3). In a
    milestone (sequence s), the one new case is i == lo && j <= hi in lemma_drop_lo (or
    j == hi && i >= lo in lemma_drop_hi): an assert about s[j] <= s[hi] (or s[lo] <= s[i]) inside
    an assert forall (R5, R6).
H3. lemma_drop_lo: assert forall|i: int, j: int| 0 <= i < j < s.len() && (i < lo + 1 || j > hi)
      implies #[trigger] s[i] + #[trigger] s[j] != t by { if i == lo && j <= hi { assert(s[j] <= s[hi]); } }
    Loop body: let a = v[lo]; let b = v[hi]; if b > t { hi -= 1 } else if a == t - b { return Some((lo, hi)) }
    else if a < t - b { lo += 1 } else { hi -= 1 }   (each move after the matching lemma call, R7).
*/
