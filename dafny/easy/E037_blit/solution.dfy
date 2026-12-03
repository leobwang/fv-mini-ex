// E037 | Blit | 3 min | array slices, old, aliasing
// GOAL
//   Copy src into dst starting at position at, leaving the rest of dst unchanged.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · Blit
  1. One loop over the indices of src: for i := 0 to src.Length. In the body, copy src[i] to its
     place in dst, at + i. The spec's src != dst says writing dst never changes src.         R3
  2. Three pointwise invariants, one per zone of dst:
       before at, unchanged:       forall k :: 0 <= k < at ==> dst[k] == old(dst[k])         R2
       the copied part, src[..i] shifted by at:
                                   forall k :: 0 <= k < i ==> dst[…] == src[k]               R1
       from the end of the copied part on, unchanged:
                                   forall k :: … <= k < dst.Length ==> dst[k] == old(dst[k]) R2
     (the same three zones as W1, with the loop running over src instead of the range)
  3. After the loop (i = src.Length), each slice postcondition follows element by element
     from the invariant about its zone.                                                     R1
  Checkpoints. Without any one of the three invariants: one error, "a postcondition could not be
  proved on this return path" at the loop, on the postcondition about that zone (the first
  ensures for the zone before at, the second for the copied part, the third for the rest).
*/

// BEGIN SPEC
method Blit(src: array<int>, dst: array<int>, at: nat)
  requires src != dst
  requires at + src.Length <= dst.Length
  modifies dst
  ensures dst[..at] == old(dst[..at])
  ensures dst[at..at + src.Length] == src[..]
  ensures dst[at + src.Length..] == old(dst[at + src.Length..])
// END SPEC
{
  for i := 0 to src.Length
    invariant forall k :: 0 <= k < at ==> dst[k] == old(dst[k])
    invariant forall k :: 0 <= k < i ==> dst[at + k] == src[k]
    invariant forall k :: at + i <= k < dst.Length ==> dst[k] == old(dst[k])
  {
    dst[at + i] := src[i];
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. One loop over the indices of src. dst splits into three zones: before at, the copied part, and
    the rest, as in W1.
H2. Three pointwise invariants (R1): the zones before and after the copied part keep their old
    values (R2), and the copied part holds src shifted by at. The slice postconditions then follow
    element by element; src != dst (R3) says the writes to dst leave src alone.
H3. invariant forall k :: 0 <= k < i ==> dst[at + k] == src[k]
    invariant forall k :: at + i <= k < dst.Length ==> dst[k] == old(dst[k])   (plus the prefix)
*/
