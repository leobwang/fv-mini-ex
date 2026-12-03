// H017 | Insertion sort | 45-75 min | in-place sort, swap, to_multiset, nested loops, milestones [R14]
// GOAL
//   Sort a Vec<u64> in place by insertion sort. The result must be sorted AND a permutation of
//   the input (same multiset of elements).
//
// GUIDE
//   Entries R1–R7: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · insertion_sort
  The work is in the two milestones below; the function itself is a short outer loop (step 3).
  1. Milestone lemma_swap_multiset: exchanging s[i] and s[j] (two updates) keeps the multiset.
     Its body is one line that makes vstd's to_multiset facts known, including the one for
     update (R1).
  2. Milestone insert_step: v[0..i] is sorted; move v[i] left by exchanging it with its left
     neighbour while that neighbour is larger. j is the moving element's position, starting at i.
       loop:  `while j > 0 && v[j - 1] > v[j]`, with `decreases j`                            R4
       body:  read v[j - 1] and v[j] into temporaries; call lemma_swap_multiset on v@ as it is
              now, in a proof block, BEFORE the sets (R3); two sets (R2); then j -= 1.
       invariants (inside the loop the requires are not known, so restate what you need):
         v.len() == n, j <= i < n         bounds for the guard's v[j - 1] and v[j]            R4
         v@'s multiset equals old(v)@'s   kept by the lemma call                              R3
         the tail after i equals old(v)'s:  forall|k: int| i < k < n ==> …                    R6
         v[0..=i] is sorted except at position j: every pair a <= b in it that avoids j is
           in order (two bound variables a, b, with the pairs touching j left out)            R5
         the moving element v[j] is smaller than every element after it, up to position i
       After the loop j == 0 or v[j - 1] <= v[j]; with the last two invariants that is
       sorted_prefix(v@, i + 1).
  3. insertion_sort: n = v.len(), then `for i in 0..n` (start at 0, not 1) calling
     insert_step(v, i). Here the verifier knows only insert_step's ensures (R7). Invariants: the
     length, sorted_prefix(v@, i as int) (R5), and the multiset equal to old(v)@'s (R6). After the
     loop, sorted_prefix(v@, n) is sorted(v@).
  Checkpoints. lemma_swap_multiset without its line: "postcondition not satisfied". insert_step
  without the lemma call: "invariant not satisfied at end of loop body" on the multiset invariant;
  without `v.len() == n` or `j <= i < n`: "precondition not satisfied" on v[j - 1] and v[j] in the
  guard; without `decreases j`: "loop must have a decreases clause"; without the tail invariant, or
  without either ordering invariant: "postcondition not satisfied" on the matching ensures.
  insertion_sort without `v.len() == n` or the sorted_prefix invariant: "precondition not
  satisfied" at the insert_step call and "postcondition not satisfied" on `sorted(final(v)@)`;
  without the multiset invariant: "postcondition not satisfied" on the multiset ensures.
*/
// BEGIN SPEC
spec fn sorted(s: Seq<u64>) -> bool {
    forall|i: int, j: int| 0 <= i <= j < s.len() ==> s[i] <= s[j]
}

fn insertion_sort(v: &mut Vec<u64>)
    ensures
        sorted(final(v)@),
        final(v)@.to_multiset() == old(v)@.to_multiset(),
// END SPEC
{
    let n = v.len();
    for i in 0..n
        invariant
            v.len() == n,
            sorted_prefix(v@, i as int),
            v@.to_multiset() == old(v)@.to_multiset(),
    {
        insert_step(v, i);
    }
}

/// The first n elements of s are sorted.
spec fn sorted_prefix(s: Seq<u64>, n: int) -> bool {
    forall|a: int, b: int| 0 <= a <= b < n ==> s[a] <= s[b]
}

// MILESTONE (optional: change or delete)
proof fn lemma_swap_multiset(s: Seq<u64>, i: int, j: int)
    requires
        0 <= i < s.len(),
        0 <= j < s.len(),
    ensures
        s.update(i, s[j]).update(j, s[i]).to_multiset() == s.to_multiset(),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
}

// MILESTONE (optional: change or delete)
// Insert v[i] into the sorted prefix v[0..i] by swapping it leftwards.
fn insert_step(v: &mut Vec<u64>, i: usize)
    requires
        i < v.len(),
        sorted_prefix(v@, i as int),
    ensures
        final(v).len() == old(v).len(),
        sorted_prefix(final(v)@, i + 1),
        final(v)@.to_multiset() == old(v)@.to_multiset(),
        forall|k: int| i < k < final(v).len() ==> final(v)[k] == old(v)[k],
{
    let n = v.len();
    let mut j = i;
    while j > 0 && v[j - 1] > v[j]
        invariant
            v.len() == n,
            j <= i < n,
            v@.to_multiset() == old(v)@.to_multiset(),
            forall|k: int| i < k < n ==> v[k] == old(v)[k],
            forall|a: int, b: int| 0 <= a <= b <= i && a != j && b != j ==> v[a] <= v[b],
            forall|k: int| j < k <= i ==> v[j as int] < v[k],
        decreases j,
    {
        let x = v[j - 1];
        let y = v[j];
        proof { lemma_swap_multiset(v@, j - 1, j as int); }
        v.set(j - 1, y);
        v.set(j, x);
        j -= 1;
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Two milestones do the work: an exchange keeps the multiset (R1), and one insertion step
    extends the sorted prefix by one (R2–R6). The main function is then a loop `for i in 0..n`
    calling insert_step, with invariants built from its ensures (R7).
H2. lemma_swap_multiset: R1's line, nothing else. insert_step: j is the current position of the
    element being inserted; the guard `j > 0 && v[j - 1] > v[j]` needs the bounds invariant (R4).
    Invariant shape: everything in v[0..=i] except position j is sorted (two bound variables, R5),
    and v[j] is smaller than everything in v[j+1..=i]. The multiset (lemma call before the two
    sets, R3 + R2) and the untouched tail v[i+1..] (old(v) in the invariant, R6) are carried along.
H3. Inner-loop invariant:
      forall|a: int, b: int| 0 <= a <= b <= i && a != j && b != j ==> v[a] <= v[b],
      forall|k: int| j < k <= i ==> v[j as int] < v[k],
    lemma_swap_multiset's body is just `broadcast use vstd::seq_lib::group_to_multiset_ensures;`.
    Outer invariant: v.len() == n, sorted_prefix(v@, i as int), v@.to_multiset() == old(v)@.to_multiset().
*/
