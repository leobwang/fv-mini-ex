// M029 | Partition evens first | 10-15 min | in-place swaps, multiset invariant
// GOAL
//   Rearrange a in place so all even elements come before all odd ones; return the boundary.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · PartitionEvens
  1. k := 0 and one scan: for i := 0 to a.Length. The array has three zones: evens in [0, k),
     odds in [k, i), unexplored [i, a.Length). Both ends of the odd zone move.                R3
  2. Four invariants:
       the boundaries are in order:            0 <= k <= i                                    R3
       the even zone holds evens:              forall p :: 0 <= p < k ==> …                   R3
       the odd zone holds odds:                forall p :: k <= p < i ==> …                   R3
       the array is still a permutation:       multiset(a[..]) == multiset(old(a[..]))        R2
     (the zone invariants are the postconditions with a.Length replaced by i)
  3. In the body: if a[i] is even, swap it with a[k] (the first odd element, or a[i] itself
     when k == i) in ONE parallel assignment, then k := k + 1. If a[i] is odd, do nothing: the
     odd zone grows with i. Odd is a[i] % 2 != 0, also for negative a[i] (R3's note on %).    R1
  4. After the loop, the invariants at i = a.Length are the postconditions. The multiset
     invariant needs no extra step: the verifier sees that a swap keeps the multiset.         R2
  Checkpoints. Without the multiset invariant: one error, "a postcondition could not be proved
  on this return path", on the multiset postcondition. Without the swap: "this invariant could
  not be proved to be maintained by the loop" on both zone invariants. A sequential swap
  (a[k] := a[i]; a[i] := a[k];): the same error on the odd-zone invariant only. Without
  0 <= k <= i: the postcondition 0 <= k <= a.Length fails, the even-zone invariant is not
  maintained, and two "index out of range" errors (a[p] in that invariant, a[k] in the swap).
*/

// BEGIN SPEC
method PartitionEvens(a: array<int>) returns (k: int)
  modifies a
  ensures 0 <= k <= a.Length
  ensures forall i :: 0 <= i < k ==> a[i] % 2 == 0
  ensures forall i :: k <= i < a.Length ==> a[i] % 2 != 0
  ensures multiset(a[..]) == multiset(old(a[..]))
// END SPEC
{
  k := 0;
  for i := 0 to a.Length
    invariant 0 <= k <= i
    invariant forall p :: 0 <= p < k ==> a[p] % 2 == 0
    invariant forall p :: k <= p < i ==> a[p] % 2 != 0
    invariant multiset(a[..]) == multiset(old(a[..]))
  {
    if a[i] % 2 == 0 {
      a[k], a[i] := a[i], a[k];
      k := k + 1;
    }
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Scan with i and keep two zones: evens in [0, k), odds in [k, i). The odd zone's two ends
    both move (R3).
H2. Invariants: the boundary order, one forall per zone (R3), and the multiset (R2). When a[i] is
    even, swap it with a[k] in one parallel assignment (R1) and grow k; the swap keeps the
    multiset by itself.
H3. invariant 0 <= k <= i  invariant forall p :: 0 <= p < k ==> a[p] % 2 == 0
    invariant forall p :: k <= p < i ==> a[p] % 2 != 0  invariant multiset(a[..]) == multiset(old(a[..]))
    (swap: a[k], a[i] := a[i], a[k];)
*/
