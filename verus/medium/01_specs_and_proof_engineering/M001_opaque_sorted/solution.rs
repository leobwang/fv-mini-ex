// M001 | Opaque sortedness | 5-10 min | #[verifier::opaque], reveal
// GOAL
//   `sorted` is opaque: Verus sees it as a name whose body is hidden until you reveal it.
//   Prove the three contracts, revealing the definition exactly where it is needed.
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each fn below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · min_of_sorted
  1. Return the element that sortedness makes the smallest. No loop is needed.
  2. The `requires` sorted(v@) says nothing until its body is known: reveal sorted. In exec    R1
     code, write the reveal as a proof block, above the line that needs it.                    R2
  3. With the body known, every pair the postcondition's forall needs is an instance of
     sorted's pairs: nothing more to add.
  Checkpoints. Without the R2 step: "postcondition not satisfied" on the ensures forall.
*/
// BEGIN SPEC
#[verifier::opaque]
spec fn sorted(s: Seq<i64>) -> bool {
    forall|i: int, j: int| 0 <= i < j < s.len() ==> s[i] <= s[j]
}

fn min_of_sorted(v: &Vec<i64>) -> (r: i64)
    requires v.len() > 0, sorted(v@),
    ensures forall|i: int| 0 <= i < v.len() ==> r <= v[i],
// END SPEC
{
    proof { reveal(sorted); }
    v[0]
}

/* SKELETON · lemma_sorted_subrange
  1. The `requires` and the `ensures` both use sorted, on different sequences (s and           R3
     s.subrange(lo, hi)), so the goal is not matched by name: reveal sorted in this proof fn.  R1
  2. After the reveal the goal is a forall over the subrange; the verifier relates the
     subrange's index k to s[lo + k] by itself.
  Checkpoints. Without the reveal: "postcondition not satisfied" on sorted(s.subrange(lo, hi)).
*/
// BEGIN SPEC
proof fn lemma_sorted_subrange(s: Seq<i64>, lo: int, hi: int)
    requires sorted(s), 0 <= lo <= hi <= s.len(),
    ensures sorted(s.subrange(lo, hi)),
// END SPEC
{
    reveal(sorted);
}

/* SKELETON · push_sorted
  1. Append x to v.                                                                            R4
  2. The goal sorted(final(v)@) is about a new sequence (R3): reveal sorted in a proof block    R2
     (or scoped, after the push: assert(sorted(v@)) by { ... }).                               R5
     The order of 1 and 2 does not matter: the reveal is about the definition, not about v.
  3. The new pairs (k, last) follow from sortedness of the old v and `v[v.len() - 1] <= x`.
  Checkpoints. Without the reveal: "postcondition not satisfied" on sorted(final(v)@), with
  ✘ sorted((mut_ref_future(old(v))).view()). Without the push: "postcondition not satisfied" on
  final(v)@ == old(v)@.push(x).
*/
// BEGIN SPEC
fn push_sorted(v: &mut Vec<i64>, x: i64)
    requires sorted(v@), v.len() == 0 || v[v.len() - 1] <= x,
    ensures final(v)@ == old(v)@.push(x), sorted(final(v)@),
// END SPEC
{
    v.push(x);
    proof { reveal(sorted); }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Each of the three proofs is "obvious" once Verus can see what `sorted` means (R1). None of
    them needs a loop or a helper lemma.
H2. Proof code reveals with reveal(sorted) (R1); exec code wraps it in a proof block, above the
    line that needs it (R2). A goal about a different sequence than the one in `requires` needs
    the reveal too (R3). push_sorted first appends x (R4).
H3. min_of_sorted: proof { reveal(sorted); } then return v[0].
    lemma_sorted_subrange: reveal(sorted);
    push_sorted: v.push(x); proof { reveal(sorted); }
*/
