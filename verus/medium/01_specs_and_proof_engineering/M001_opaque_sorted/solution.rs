// M001 | Opaque sortedness | 10-15 min | #[verifier::opaque], reveal, assert-by, loop invariant
// GOAL
//   `sorted` is opaque: Verus sees it as a name whose body is hidden until you reveal it.
//   Prove the first three contracts, then implement check_sorted (a loop deciding sorted(v@)),
//   revealing the definition exactly where it is needed. min_of_sorted returns the smallest
//   element: r is in v (v@.contains(r)) and no element is below it. forall and exists are banned in
//   your code, so the loop's invariant cannot restate sortedness by hand: it uses the opaque sorted.
// BANNED: rlimit, forall, exists
//
// GUIDE
//   Entries R1–R8: one per construct, each an experiment (toggle its step, see the error it fixes).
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
    ensures
        v@.contains(r),
        forall|i: int| 0 <= i < v.len() ==> r <= v[i],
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

/* SKELETON · check_sorted
  1. One while loop, i from 0 to v.len() (decreases v.len() - i). Its invariants: the bound    R6
     i <= v.len(), and "the prefix of length i is sorted", sorted(v@.subrange(0, i as int))
     (forall and exists are BANNED, so this opaque invariant is the only way to say it).
     The loop body sees only the invariants and the loop condition: a reveal above the loop
     does not reach inside it. The opaque invariant is carried from pass to pass by name.
  2. Before the loop: the invariant for the empty prefix is an opaque goal (R3). Prove it      R5
     with a scoped reveal.
  3. In the body, when i > 0, compare the adjacent pair v[i - 1], v[i]. Out of order: prove     R5
     !sorted(v@) with a scoped reveal (the pair (i - 1, i) breaks it), and return false.
  4. In order: prove the invariant for the prefix of length i + 1 with a scoped reveal. Its      R5
     new pairs (k, i) go through v[i - 1]: the revealed invariant is a forall over the OLD       R7
     prefix, so inside the `by` block name that prefix's element at i - 1.
     Steps 3 and 4 may instead share one `proof { reveal(sorted); }` at the top of the body
     (R2): it verifies too. The scoped form keeps the body out of the rest of the loop.
  5. After the loop the prefix is all of v. Prove the two sequences equal, so that sorted on    R8
     the prefix is sorted(v@) by name (R3), and return true.
  Checkpoints. Without step 2: "invariant not satisfied before loop" on the sorted invariant.
  Without the R7 line in step 4: "assertion failed" on the step-4 assert. Without step 3's
  scoped reveal: "postcondition not satisfied" on b == sorted(v@) at `return false`. Without
  step 5: "postcondition not satisfied" on b == sorted(v@) at the final `true`.
*/
// BEGIN SPEC
fn check_sorted(v: &Vec<i64>) -> (b: bool)
    ensures b == sorted(v@),
// END SPEC
{
    let mut i: usize = 0;
    assert(sorted(v@.subrange(0, 0))) by { reveal(sorted); }
    while i < v.len()
        invariant
            i <= v.len(),
            sorted(v@.subrange(0, i as int)),
        decreases v.len() - i,
    {
        if i > 0 && v[i - 1] > v[i] {
            assert(!sorted(v@)) by { reveal(sorted); }
            return false;
        }
        assert(sorted(v@.subrange(0, i + 1))) by {
            reveal(sorted);
            // WHY: the new pairs (k, i) chain through the old prefix's last element.
            if i > 0 {
                assert(v@.subrange(0, i as int)[i - 1] == v@[i - 1]);
            }
        }
        i = i + 1;
    }
    assert(v@.subrange(0, v.len() as int) =~= v@);
    true
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The first three proofs are "obvious" once Verus can see what `sorted` means (R1); none of
    them needs a loop or a helper lemma. check_sorted is a loop whose invariant is itself
    opaque: it is carried by name, and revealed only where a new fact must be proved (R6).
H2. Proof code reveals with reveal(sorted) (R1); exec code wraps it in a proof block, above the
    line that needs it (R2). A goal about a different sequence than the one in `requires` needs
    the reveal too (R3). push_sorted first appends x (R4). In check_sorted (no forall, no
    exists: the invariant is sorted on the prefix) each reveal is a scoped
    `assert(..) by { reveal(sorted); }` (R5): one for the empty prefix, one for a false return,
    one for each longer prefix (with R7 inside), and an =~= after the loop (R8). One
    proof-block reveal at the top of the loop body can replace the two inside it.
H3. min_of_sorted: proof { reveal(sorted); } then return v[0].
    lemma_sorted_subrange: reveal(sorted);
    push_sorted: v.push(x); proof { reveal(sorted); }
    check_sorted: invariant i <= v.len(), sorted(v@.subrange(0, i as int)). In the by block
    of the step for the prefix of length i + 1, after reveal(sorted), the R7 line is
      if i > 0 { assert(v@.subrange(0, i as int)[i - 1] == v@[i - 1]); }
*/
