// H019 | Quicksort on a slice | 45-75 min | &mut slice recursion, split_at_mut, Lomuto partition, hand-written swap, ghost snapshots, multiset bound transfer, milestones [R21]
// GOAL
//   Sort the slice s in place by quicksort: partition around the last entry (Lomuto), then sort
//   the two sides recursively through s.split_at_mut. old(s)@ and final(s)@ are s's contents on
//   entry and on return. sorted(t) says every entry of t is <= every later entry. t.to_multiset()
//   is the bag of t's elements (order ignored, copies counted), so equal multisets mean the same
//   elements rearranged. The result must be sorted AND keep the multiset. In the milestones,
//   t + u is t followed by u, and m.add(n) is the bag with the copies of both. The recursion
//   measure `decreases old(s).len()` is part of the frozen signature. Any correct in-place sort
//   meets the spec; the milestones follow quicksort. `s.swap(i, j)` is not supported by Verus at
//   this pin.
//
// GUIDE
//   Entries R1–R6: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.
//   Checkpoint experiments edit this file in place. To try one on a copy instead, run
//   `tools/guide_sync.py --verify FILE` (tools/check-file rejects a copy as "not a problem file").

use vstd::prelude::*;

verus! {

/* SKELETON · quicksort
  Work bottom-up through the milestones below the spec; quicksort itself is the last step.
  1. Read the contract. The ensures speak about old(s) (s on entry) and final(s) (s on
     return); in the body `s` is the current value. `decreases old(s).len()` means every
     recursive call must get a slice shorter than s was on entry.                              R6
  2. lemma_multiset_concat3: vstd's concatenation lemma gives its fact for exactly the two
     pieces it is called on. Call it once per `+`: on (a + m, b), then on (a, m).              R3
  3. lemma_bound_by_multiset: `broadcast use` the multiset group, then prove the forall with
     `assert forall|k: int| … implies … by { … }`. Inside, one assert that mentions the count
     of b[k] in b's multiset makes the verifier find b[k] in a, where a's bound holds.         R5
  4. partition (Lomuto): pivot = the last entry; a write index w: usize from 0, and one loop
     `for r in 0..s.len() - 1`. When s[r] <= pivot, swap s[w] and s[r] by hand
     (`let t = s[w]; s[w] = s[r]; s[r] = t;`) and move w on. The loop body starts with the
     `broadcast use` line, so the verifier knows each swap keeps the multiset.                 R1
     Invariants (inside the loop only these and the `for` range are known; facts from before
     the loop about s or any other local are lost: if you cache `let n = s.len();`, add
     `n == s.len()` here):
       s.len() == old(s).len()                   the length                                    W1
       w <= r                                    the write index trails the read index         W1
       [0, w) holds entries <= pivot, and [w, r) entries > pivot (two foralls)                 W1
       s@.to_multiset() == old(s)@.to_multiset() each swap keeps the bag                       R1
       the creative one: the loop never touches the last cell, and the swap after the loop
         needs pivot there. Say that it still holds pivot.
     After the loop one more swap moves the pivot from the last cell to w. It needs its own
     `broadcast use` line: the one in the loop body does not reach past the loop. Return w.   R1
     (One `broadcast use` at module level, right after `verus! {`, reaches every fn body and
     loop and replaces both lines; this exercise keeps them local to show where they reach.)
  5. quicksort: partition needs s.len() > 0, so return early on an empty slice. No other base
     case is needed: the pivot cell is cut out, so both pieces are shorter than s even when
     s.len() == 1. Otherwise p = partition(s) and a snapshot `let ghost t = s@;`. Split twice:
     (left, rest) = s.split_at_mut(p), then (mid, right) = rest.split_at_mut(1), so mid holds
     the pivot. Snapshot left@ and right@ (`let ghost`), then sort left and right
     recursively: both are shorter than s.                                                     R2 R6
  6. A `proof { }` block. Bound transfer (step 3): left@ holds entries in [0, x] and right@
     entries in [x + 1, u64::MAX], where x = t[p as int] is the pivot, because the snapshots
     did and the multisets agree. sorted(final(s)@) then needs no lemma: the verifier compares
     the three pieces by itself. Multiset: assert that t is left0 + mid@ + right0 and that s@
     is left@ + mid@ + right@ (two `==` asserts), and call step 2's lemma on each side.      R4 W2
  Checkpoints. Without the `broadcast use` in partition's loop body: "invariant not satisfied
  at end of loop body" on the multiset invariant; without the one after the loop:
  "postcondition not satisfied" on partition's multiset ensures. Without the pivot-cell
  invariant: "postcondition not satisfied" on partition's last two ensures. Without `w <= r`:
  "invariant not satisfied at end of loop body" on the pivot-cell invariant and "precondition
  not met: index in bounds for this access" on both `let t = s[w];`. Without
  `s.len() == old(s).len()`: the same invariant error, "index in bounds" on `s[r]` and on the
  last `let t = s[w];`, and "possible arithmetic underflow/overflow" on `s.len() - 1` after
  the loop. Without the early return: "precondition not satisfied" on `partition(s)`. Without
  either bound transfer: "postcondition not satisfied" on `sorted(final(s)@)`. Without either
  `==` assert or either lemma_multiset_concat3 call: "postcondition not satisfied" on the
  multiset ensures. In lemma_bound_by_multiset, without the count assert: "assertion failed"
  on the `assert forall`. In lemma_multiset_concat3, without either call: "postcondition not
  satisfied". "recommendation not met" notes may appear next to these errors and are not
  extra errors.
*/
// BEGIN SPEC
spec fn sorted(s: Seq<u64>) -> bool {
    forall|i: int, j: int| 0 <= i < j < s.len() ==> s[i] <= s[j]
}

fn quicksort(s: &mut [u64])
    ensures
        final(s).len() == old(s).len(),
        sorted(final(s)@),
        final(s)@.to_multiset() == old(s)@.to_multiset(),
    decreases old(s).len(),
// END SPEC
{
    // WHY: partition requires s.len() > 0. Length 1 needs no case of its own: partition
    // cuts out the pivot cell, so both pieces are shorter than s (R6).
    if s.len() == 0 {
        return;
    }
    let p = partition(s);
    let ghost t = s@;
    let (left, rest) = s.split_at_mut(p);
    let (mid, right) = rest.split_at_mut(1);
    let ghost left0 = left@;
    let ghost right0 = right@;
    quicksort(left);
    quicksort(right);
    proof {
        let x = t[p as int];
        // WHY: the recursive calls say nothing about bounds; only the multisets connect the
        // sorted halves to the partitioned ones.
        lemma_bound_by_multiset(left0, left@, 0, x as int);
        lemma_bound_by_multiset(right0, right@, x + 1, u64::MAX as int);
        // WHY: both equalities are needed inside to_multiset(..), where the verifier never
        // compares sequences by itself; asserted directly, they are proved element by element.
        assert(t == left0 + mid@ + right0);
        lemma_multiset_concat3(left0, mid@, right0);
        lemma_multiset_concat3(left@, mid@, right@);
        assert(s@ == left@ + mid@ + right@);
    }
}

// MILESTONE (optional: change or delete)
// Lomuto partition around the last entry: the pivot ends at p, smaller-or-equal entries
// before it, larger ones after it.
fn partition(s: &mut [u64]) -> (p: usize)
    requires
        s.len() > 0,
    ensures
        final(s).len() == old(s).len(),
        p < final(s).len(),
        final(s)@.to_multiset() == old(s)@.to_multiset(),
        forall|k: int| 0 <= k < p ==> final(s)[k] <= final(s)[p as int],
        forall|k: int| p < k < final(s).len() ==> final(s)[p as int] < final(s)[k],
{
    let pivot = s[s.len() - 1];
    let mut w: usize = 0;
    for r in 0..s.len() - 1
        invariant
            s.len() == old(s).len(),
            w <= r,
            // WHY: the loop never touches the last cell; the final swap needs pivot there.
            s[s.len() - 1] == pivot,
            forall|k: int| 0 <= k < w ==> s[k] <= pivot,
            forall|k: int| w <= k < r ==> s[k] > pivot,
            s@.to_multiset() == old(s)@.to_multiset(),
    {
        // WHY: a `broadcast use` before the loop does not reach the loop body.
        broadcast use vstd::seq_lib::group_to_multiset_ensures;
        if s[r] <= pivot {
            let t = s[w];
            s[w] = s[r];
            s[r] = t;
            w = w + 1;
        }
    }
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    let last = s.len() - 1;
    let t = s[w];
    s[w] = s[last];
    s[last] = t;
    w
}

// MILESTONE (optional: change or delete)
// Rearranging keeps every bound: if b is a rearrangement of a, b's entries lie where a's do.
proof fn lemma_bound_by_multiset(a: Seq<u64>, b: Seq<u64>, lo: int, hi: int)
    requires
        a.to_multiset() == b.to_multiset(),
        forall|k: int| 0 <= k < a.len() ==> lo <= a[k] && a[k] <= hi,
    ensures
        forall|k: int| 0 <= k < b.len() ==> lo <= b[k] && b[k] <= hi,
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    assert forall|k: int| 0 <= k < b.len() implies lo <= b[k] && b[k] <= hi by {
        // WHY: this term triggers vstd's `contains <==> count > 0`; from there the verifier
        // goes b -> b's multiset == a's multiset -> a.contains(b[k]) -> a's bound.
        assert(b.to_multiset().count(b[k]) > 0);
    }
}

// MILESTONE (optional: change or delete)
// The multiset of three pieces glued together.
proof fn lemma_multiset_concat3(a: Seq<u64>, m: Seq<u64>, b: Seq<u64>)
    ensures
        (a + m + b).to_multiset() == a.to_multiset().add(m.to_multiset()).add(b.to_multiset()),
{
    // WHY: each call gives the fact for exactly its two arguments, one call per `+`.
    vstd::seq_lib::lemma_multiset_commutative(a + m, b);
    vstd::seq_lib::lemma_multiset_commutative(a, m);
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Bottom-up: lemma_multiset_concat3 (R3, two calls), lemma_bound_by_multiset (R5),
    partition (W1's loop plus a pivot), then quicksort (W2's shape, with three pieces instead
    of two and a recursive call instead of a helper).
H2. partition: invariant = the length, w <= r, [0, w) <= pivot, [w, r) > pivot, the last cell
    still holds pivot, and the multiset; `broadcast use` in the loop body and again after the
    loop (R1). quicksort: return when s.len() == 0; split at p, then split the rest at 1 (R2);
    snapshot t, left@, right@ with `let ghost`; recurse on left and right (R6). In a proof
    block: two bound transfers, two `==` asserts (R4) and two lemma_multiset_concat3 calls.
H3. partition invariant:
        s.len() == old(s).len(), w <= r, s[s.len() - 1] == pivot,
        forall|k: int| 0 <= k < w ==> s[k] <= pivot,
        forall|k: int| w <= k < r ==> s[k] > pivot,
        s@.to_multiset() == old(s)@.to_multiset(),
    lemma_bound_by_multiset: inside `assert forall … by { }`,
        assert(b.to_multiset().count(b[k]) > 0);
    quicksort, after the two recursive calls, with x = t[p as int]:
        lemma_bound_by_multiset(left0, left@, 0, x as int);
        lemma_bound_by_multiset(right0, right@, x + 1, u64::MAX as int);
        assert(t == left0 + mid@ + right0);  then the two lemma_multiset_concat3 calls;
        assert(s@ == left@ + mid@ + right@);
*/
