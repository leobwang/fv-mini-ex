// H018 | Merge sort | 1-2 h | recursion, decreases, subrange, to_multiset, merge, milestones [R20]
// GOAL
//   Return a sorted copy of v by top-down merge sort. The result must be sorted AND have the same
//   multiset of elements as v.
//
// GUIDE
//   Entries R1–R6: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · merge_sort
  Work bottom-up through the milestones below the spec; merge_sort itself is the last step.
  1. lemma_split_multiset: show that s.subrange(lo, hi) IS s.subrange(lo, mid) followed by
     s.subrange(mid, hi) (`=~=` on a concatenation `+`), then call R1 on the two halves: the
     multiset of a concatenation is the `add` of the two multisets (W1 does this for a rotation). R1
  2. merge: a new Vec r, two cursors i, j: usize from 0, and one loop
     `while i < a.len() || j < b.len()` with `decreases` = the work left.                       R4
     Each pass pushes the smaller head (from a when b is used up or a's head is <= b's) and
     advances that cursor. Before the loop: `proof { broadcast use … }` for the multiset facts.  R2
  3. merge's invariants. Inside the loop facts from before it are forgotten, so restate them:
       i <= a.len(), j <= b.len()            the cursors stay in range                          R4
       sorted(a@), sorted(b@)                restated from `requires`
       sorted(r@)                            the output so far is in order
       r's multiset is that of the two prefixes consumed so far, a[0..i) and b[0..j)
         (shape `r@.to_multiset() == P.to_multiset().add(Q.to_multiset())`, as in W2)           W2
       r's last element is <= each head still to come (guarded by r.len() > 0, and by
         i < a.len() for a's head, j < b.len() for b's head)                                     R5
  4. merge's body: `broadcast use` again, since the loop body does not see the one before the
     loop (R2); before each push, assert that the prefix that grows is the old prefix with the
     head pushed (R3).
  5. After merge's loop each prefix is the whole Vec: `assert(a@.subrange(0, a.len() as int) =~= a@);`
     and the same for b.
  6. sort_range: `decreases hi - lo` (R6). Base cases hi - lo == 0 (Vec::new()) and hi - lo == 1
     (push v[lo]): r IS the range, so one `=~=` between v@.subrange(lo as int, hi as int) and a Seq
     built from Seq::<u64>::empty() makes the multisets equal, no multiset lemma needed.
     Otherwise mid = lo + (hi - lo) / 2 (R6), sort both halves recursively, call
     lemma_split_multiset in a proof block, and return merge of the two sorted halves.
  7. merge_sort: sort_range(v, 0, v.len()), then `assert(v@.subrange(0, v.len() as int) =~= v@);`.
  Checkpoints. Without the R1 call or the `=~=` in lemma_split_multiset: "postcondition not
  satisfied" there. Without the broadcast use before merge's loop: "invariant not satisfied before
  loop" on the multiset invariant. Without the broadcast use in the loop body, or without either
  R3 assert: "invariant not satisfied at end of loop body" on the multiset invariant. Without the
  last-element invariant: the same on sorted(r@); without the restated sorted(a@), sorted(b@): the
  same on the last-element invariant. Without either `=~=` after merge's loop: "postcondition not
  satisfied" on the multiset ensures. Without merge's `decreases`: "loop must have a decreases
  clause"; without sort_range's: "recursive function must have a decreases clause". With
  mid = (lo + hi) / 2: "possible arithmetic underflow/overflow". Without the `=~=` in either
  base case, or without the lemma_split_multiset call: "postcondition not satisfied" on
  sort_range's multiset ensures. Without the last `=~=` in merge_sort: "postcondition not
  satisfied" on `r@.to_multiset() == v@.to_multiset()`.
*/
// BEGIN SPEC
spec fn sorted(s: Seq<u64>) -> bool {
    forall|i: int, j: int| 0 <= i <= j < s.len() ==> s[i] <= s[j]
}

fn merge_sort(v: &Vec<u64>) -> (r: Vec<u64>)
    ensures
        sorted(r@),
        r@.to_multiset() == v@.to_multiset(),
// END SPEC
{
    let r = sort_range(v, 0, v.len());
    assert(v@.subrange(0, v.len() as int) =~= v@);
    r
}

// MILESTONE (optional: change or delete)
fn merge(a: &Vec<u64>, b: &Vec<u64>) -> (r: Vec<u64>)
    requires
        sorted(a@),
        sorted(b@),
    ensures
        sorted(r@),
        r@.to_multiset() == a@.to_multiset().add(b@.to_multiset()),
{
    let mut r: Vec<u64> = Vec::new();
    let mut i: usize = 0;
    let mut j: usize = 0;
    proof {
        broadcast use vstd::seq_lib::group_to_multiset_ensures;
    }
    while i < a.len() || j < b.len()
        invariant
            i <= a.len(),
            j <= b.len(),
            sorted(a@),
            sorted(b@),
            sorted(r@),
            r@.to_multiset() == a@.subrange(0, i as int).to_multiset().add(
                b@.subrange(0, j as int).to_multiset(),
            ),
            r.len() > 0 ==> (i < a.len() ==> r@.last() <= a[i as int]) && (j < b.len()
                ==> r@.last() <= b[j as int]),
        decreases a.len() + b.len() - i - j,
    {
        broadcast use vstd::seq_lib::group_to_multiset_ensures;
        if j == b.len() || (i < a.len() && a[i] <= b[j]) {
            assert(a@.subrange(0, i + 1) =~= a@.subrange(0, i as int).push(a[i as int]));
            r.push(a[i]);
            i += 1;
        } else {
            assert(b@.subrange(0, j + 1) =~= b@.subrange(0, j as int).push(b[j as int]));
            r.push(b[j]);
            j += 1;
        }
    }
    assert(a@.subrange(0, a.len() as int) =~= a@);
    assert(b@.subrange(0, b.len() as int) =~= b@);
    r
}

// MILESTONE (optional: change or delete)
// Sort the slice v[lo..hi] into a fresh Vec.
fn sort_range(v: &Vec<u64>, lo: usize, hi: usize) -> (r: Vec<u64>)
    requires
        lo <= hi <= v.len(),
    ensures
        sorted(r@),
        r@.to_multiset() == v@.subrange(lo as int, hi as int).to_multiset(),
    decreases hi - lo,
{
    if hi - lo == 0 {
        proof {
            assert(v@.subrange(lo as int, hi as int) =~= Seq::<u64>::empty());
        }
        Vec::new()
    } else if hi - lo == 1 {
        let mut r = Vec::new();
        r.push(v[lo]);
        proof {
            assert(v@.subrange(lo as int, hi as int) =~= Seq::<u64>::empty().push(v[lo as int]));
        }
        r
    } else {
        let mid = lo + (hi - lo) / 2;
        let left = sort_range(v, lo, mid);
        let right = sort_range(v, mid, hi);
        proof { lemma_split_multiset(v@, lo as int, mid as int, hi as int); }
        merge(&left, &right)
    }
}

// MILESTONE (optional: change or delete)
proof fn lemma_split_multiset(s: Seq<u64>, lo: int, mid: int, hi: int)
    requires
        0 <= lo <= mid <= hi <= s.len(),
    ensures
        s.subrange(lo, hi).to_multiset()
            == s.subrange(lo, mid).to_multiset().add(s.subrange(mid, hi).to_multiset()),
{
    assert(s.subrange(lo, hi) =~= s.subrange(lo, mid) + s.subrange(mid, hi));
    vstd::seq_lib::lemma_multiset_commutative(s.subrange(lo, mid), s.subrange(mid, hi));
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Do the milestones bottom-up: lemma_split_multiset (R1, like W1), merge (R2–R5, like W2),
    sort_range (R6), then merge_sort is sort_range(v, 0, v.len()) plus one =~= fact about
    v@.subrange(0, len).
H2. merge: two cursors i, j, `while i < a.len() || j < b.len()` with decreases on the work left
    (R4); push the smaller head. Invariant: r is sorted, r's multiset is a[0..i) + b[0..j) (W2's
    invariant), and r's last element is <= both remaining heads (R5). broadcast use before the loop
    AND in its body (R2); before each push, R3's =~= on the prefix that grows. sort_range:
    decreases hi - lo (R6); base cases hi - lo <= 1 with one =~= on the range; else recurse on
    both halves, merge, lemma_split_multiset.
H3. merge invariant (plus i <= a.len(), j <= b.len(), sorted(a@), sorted(b@), sorted(r@)):
      r@.to_multiset() == a@.subrange(0, i as int).to_multiset().add(b@.subrange(0, j as int).to_multiset()),
      r.len() > 0 ==> (i < a.len() ==> r@.last() <= a[i as int]) && (j < b.len() ==> r@.last() <= b[j as int]),
    Before each push (and before the cursor moves), assert
    `a@.subrange(0, i + 1) =~= a@.subrange(0, i).push(a[i])` (with casts).
    lemma_split_multiset: assert(s.subrange(lo, hi) =~= s.subrange(lo, mid) + s.subrange(mid, hi))
    then call lemma_multiset_commutative on the two halves.
*/
