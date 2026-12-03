// M045 | Merge two sorted Vecs | 15-20 min | sorted, to_multiset, subrange, broadcast use [R15]
// GOAL
//   Merge two sorted Vecs into one sorted Vec holding exactly the same elements
//   (multiset of the output = multiset of a + multiset of b).
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

broadcast use vstd::seq_lib::group_to_multiset_ensures;

/* SKELETON · merge
  0. At file level, above the spec and outside every fn, write
       broadcast use vstd::seq_lib::group_to_multiset_ensures;
     so every function, loop bodies included, knows what `push` does to a multiset.         R1
  1. A new Vec r and two cursors i, j: usize (start 0), and one loop that runs until both
     inputs are used up: while i < a.len() || j < b.len(), decreases the work left.         R3
  2. Invariants. Inside the loop the `requires` are not known, so restate what you need (R4):
       i <= a.len(), j <= b.len()                    the cursor bounds
       sorted(a@), sorted(b@)                        restated from `requires`                R4
       sorted(r@)                                    the first postcondition, so far
       r@.to_multiset() == (multiset of a's consumed prefix a@.subrange(0, i as int))
                           .add(multiset of b's consumed prefix)                         R1 R2
       every element of r is <= each remaining head: forall|k: int| 0 <= k < r.len() ==> …  R5
         (guard each head with i < a.len() / j < b.len(); this keeps r sorted after a push)
  3. In the body: take x = a[i] when b is used up, or when a is not and a[i] <= b[j];
     otherwise x = b[j]. Before advancing that cursor, show its longer prefix is the shorter
     one with x pushed (R2); then push x and advance the cursor.
  4. After the loop both prefixes are whole: assert(s.subrange(0, s.len() as int) =~= s) for
     s = a@ and s = b@ (as in W1); the invariants then give the postconditions.
  Checkpoints. Without the R1 line: "invariant not satisfied before loop" and "invariant not
  satisfied at end of loop body" on the multiset invariant. Without the R2 step in either
  branch: "invariant not satisfied at end of loop body" on the multiset invariant. Without
  decreases: "loop must have a decreases clause". Without the restated sorted(a@) (or sorted(b@)):
  "invariant not satisfied at end of loop body" on the heads invariant; without the heads
  invariant: the same error on sorted(r@). Without either whole-prefix assert after the loop:
  "postcondition not satisfied" on the multiset postcondition.
*/
// BEGIN SPEC
spec fn sorted(s: Seq<u64>) -> bool {
    forall|i: int, j: int| 0 <= i < j < s.len() ==> s[i] <= s[j]
}

fn merge(a: &Vec<u64>, b: &Vec<u64>) -> (r: Vec<u64>)
    requires sorted(a@), sorted(b@),
    ensures
        sorted(r@),
        r@.to_multiset() == a@.to_multiset().add(b@.to_multiset()),
// END SPEC
{
    let mut r: Vec<u64> = Vec::new();
    let mut i: usize = 0;
    let mut j: usize = 0;
    while i < a.len() || j < b.len()
        invariant
            i <= a.len(),
            j <= b.len(),
            sorted(a@),
            sorted(b@),
            sorted(r@),
            r@.to_multiset() == a@.subrange(0, i as int).to_multiset().add(
                b@.subrange(0, j as int).to_multiset()),
            forall|k: int| 0 <= k < r.len() ==> (i < a.len() ==> r[k] <= a[i as int]) && (j
                < b.len() ==> r[k] <= b[j as int]),
        decreases a.len() + b.len() - i - j,
    {
        if j >= b.len() || (i < a.len() && a[i] <= b[j]) {
            let x = a[i];
            assert(a@.subrange(0, i + 1) =~= a@.subrange(0, i as int).push(x));
            r.push(x);
            i += 1;
        } else {
            let x = b[j];
            assert(b@.subrange(0, j + 1) =~= b@.subrange(0, j as int).push(x));
            r.push(x);
            j += 1;
        }
    }
    assert(a@.subrange(0, a.len() as int) =~= a@);
    assert(b@.subrange(0, b.len() as int) =~= b@);
    r
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Two cursors i, j and one loop (R3); push the smaller head; stop when both inputs are used up.
    R5 keeps the output sorted; R1 + R2 track its multiset (W1 does the same for a split).
H2. Invariant: the cursor bounds; sorted(a@), sorted(b@) restated (R4); sorted(r@); the output's
    multiset is the sum of the multisets of the two consumed prefixes (R1, R2); and every output
    element is <= both remaining heads (R5), which is what keeps r sorted after the next push.
    In each branch, the R2 =~= on the prefix that grows; after the loop, the W1 whole-prefix =~=.
H3. r@.to_multiset() == a@.subrange(0, i as int).to_multiset().add(b@.subrange(0, j as int).to_multiset()),
    forall|k: int| 0 <= k < r.len() ==> (i < a.len() ==> r[k] <= a[i as int]) && (j < b.len() ==> r[k] <= b[j as int]),
    In the branch pushing x = a[i], before i += 1:
      assert(a@.subrange(0, i + 1) =~= a@.subrange(0, i as int).push(x));
*/
