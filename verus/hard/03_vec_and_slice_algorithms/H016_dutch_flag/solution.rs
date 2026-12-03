// H016 | Dutch national flag | 40-70 min | 3-way partition, swap, to_multiset, region invariants [R19]
// GOAL
//   Rearrange v in place around a pivot p (Dijkstra's Dutch national flag): first all elements
//   < p, then all == p, then all > p. Return the two region boundaries. One pass, swaps only.
//
// GUIDE
//   Entries R1–R6: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · dutch_flag
  1. The two milestones below first (they are the swap that dutch_flag calls).
     lemma_swap_multiset: one line that makes the library's to_multiset facts known (R3).
     swap: read both entries, then two v.set calls (R1). Before the sets, call the lemma on v@
     in a proof block (R4): it talks about v@ as it is at the call. swap's ensures are all that
     dutch_flag will know after a call (R2).
  2. n = v.len() and three indices lo = 0, mid = 0, hi = n; one loop `while mid < hi` with
     `decreases hi - mid` (R6). The regions: [0, lo) holds < p, [lo, mid) holds == p,
     [mid, hi) is not looked at yet, [hi, n) holds > p.
  3. Invariants. The loop changes v, so everything it needs about v is restated:
       v.len() == n                       the length, for v[mid] and swap's requires          R5
       lo <= mid <= hi <= n               the indices stay ordered and in bounds              R6
       the multiset of v is unchanged     shape `v@.to_multiset() == old(v)@.to_multiset()`    W2
       one invariant per finished region  shape `forall|i: int| a <= i < b ==> v[i] … p`      W1
         (three: the front, the middle and the back region; [mid, hi) has none)
  4. Body: x = v[mid], then three cases. x < p: swap(lo, mid), advance lo and mid. x == p:
     advance mid. x > p: hi -= 1 (the guard gives hi > 0, R6), then swap(mid, hi) and do NOT
     advance mid: the element that lands at mid has not been looked at.
  5. Return (lo, hi) (R6). After the loop mid == hi, and the invariants are the postconditions.
  Checkpoints. Without the broadcast use in lemma_swap_multiset: "postcondition not satisfied"
  on the lemma's ensures. Without the lemma call in swap, or with the call after the sets:
  "postcondition not satisfied" on swap's multiset ensures. Without `v.len() == n`:
  "precondition not satisfied" on v[mid] and on the swap call, and "postcondition not
  satisfied" on the length and the `r.0 <= r.1` ensures. Without the index invariant: the same,
  minus the length postcondition. Without the multiset invariant: "postcondition not
  satisfied" on the multiset ensures. Without one region invariant: "postcondition not
  satisfied" on that region's ensures only. Without swap's view ensures (its first ensures):
  "invariant not satisfied at end of loop body" on `v.len() == n` and on the front region.
  Where Verus adds "not all errors may have been reported" (the last three cases), more errors
  are hidden by the error limit: with --multiple-errors 20, the missing view ensures also breaks
  the middle and back regions.
*/
// BEGIN SPEC
fn dutch_flag(v: &mut Vec<i64>, p: i64) -> (r: (usize, usize))
    ensures
        final(v).len() == old(v).len(),
        final(v)@.to_multiset() == old(v)@.to_multiset(),
        r.0 <= r.1 <= final(v).len(),
        forall|i: int| 0 <= i < r.0 ==> final(v)[i] < p,
        forall|i: int| r.0 <= i < r.1 ==> final(v)[i] == p,
        forall|i: int| r.1 <= i < final(v).len() ==> final(v)[i] > p,
// END SPEC
{
    let n = v.len();
    let mut lo: usize = 0;
    let mut mid: usize = 0;
    let mut hi: usize = n;
    while mid < hi
        invariant
            v.len() == n,
            lo <= mid <= hi <= n,
            v@.to_multiset() == old(v)@.to_multiset(),
            forall|i: int| 0 <= i < lo ==> v[i] < p,
            forall|i: int| lo <= i < mid ==> v[i] == p,
            forall|i: int| hi <= i < n ==> v[i] > p,
        decreases hi - mid,
    {
        let x = v[mid];
        if x < p {
            swap(v, lo, mid);
            lo += 1;
            mid += 1;
        } else if x == p {
            mid += 1;
        } else {
            hi -= 1;
            swap(v, mid, hi);
        }
    }
    (lo, hi)
}

// MILESTONE (optional: change or delete)
proof fn lemma_swap_multiset(s: Seq<i64>, i: int, j: int)
    requires
        0 <= i < s.len(),
        0 <= j < s.len(),
    ensures
        s.update(i, s[j]).update(j, s[i]).to_multiset() == s.to_multiset(),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
}

// MILESTONE (optional: change or delete)
fn swap(v: &mut Vec<i64>, i: usize, j: usize)
    requires
        i < v.len(),
        j < v.len(),
    ensures
        final(v)@ == old(v)@.update(i as int, old(v)[j as int]).update(j as int, old(v)[i as int]),
        final(v)@.to_multiset() == old(v)@.to_multiset(),
{
    proof { lemma_swap_multiset(v@, i as int, j as int); }
    let a = v[i];
    let b = v[j];
    v.set(i, b);
    v.set(j, a);
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Keep three indices lo <= mid <= hi (R6) and look at v[mid] in each pass: smaller than p goes
    to the front region, equal stays, larger goes to the back region. Each pass shrinks the
    unknown region [mid, hi). The milestones come first: R3 proves the lemma, R1 + R4 build swap.
H2. If v[mid] < p, swap(lo, mid) and advance both; if == p, advance mid; if > p, hi -= 1 and
    swap(mid, hi) without advancing mid (the new v[mid] is still unknown). Invariant: the length
    (R5), the index order (R6), the unchanged multiset (W2's shape; each swap call keeps it), and
    one forall per finished region (W1's shape). In swap the lemma call comes before the sets (R4).
H3. Loop invariant:
      v.len() == n, lo <= mid <= hi <= n, v@.to_multiset() == old(v)@.to_multiset(),
      forall|i: int| 0 <= i < lo ==> v[i] < p,
      forall|i: int| lo <= i < mid ==> v[i] == p,
      forall|i: int| hi <= i < n ==> v[i] > p,
    swap: `proof { lemma_swap_multiset(v@, i as int, j as int); }` BEFORE the two v.set calls
    (the lemma talks about the view before the swap).
*/
