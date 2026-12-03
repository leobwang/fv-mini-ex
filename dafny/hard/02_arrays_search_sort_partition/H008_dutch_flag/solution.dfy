// H008 | Dutch national flag | 30-60 min | three-way partition, multiset, milestones [R19]
// GOAL
//   Rearrange the colors in ONE pass so all Reds come first, then Whites, then Blues; return
//   r (end of the Reds) and w (end of the Whites). The result must be a permutation of the
//   input.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · DutchFlag
  1. Three boundaries r, w, b split the array into four zones: Red [0, r), White [r, w),
     unknown [w, b), Blue [b, a.Length). Start with everything unknown (r = w = 0, b = a.Length)
     and loop while w < b: each pass classifies a[w], the first unknown element.              R4
  2. Invariants, one per role:
       the boundaries are ordered and inside the array:  0 <= r <= … <= a.Length              R4
       one forall per finished zone (three; the unknown zone has none):
                                                         forall i :: lo <= i < hi ==> a[i] == …  R4
       the array is still a permutation of the input:    multiset(a[..]) == …                  R3
     The milestone Zones packages the first four in one predicate over a[..];
     `invariant Zones(a[..], r, w, b)` can replace them.
  3. In the body, case on a[w] (match, or if / else if / else): each case knows its color.     R1
     Each case puts a[w] into its zone with at most one swap, a parallel assignment, and moves
     boundaries so that the unknown zone shrinks by one. For each color, work out which
     boundaries move and whether the element that lands at w is classified yet (H2).        R2
     (Or call the milestone Swap; its body is one parallel assignment.)                        R2
  4. decreases b - w: every case shrinks the unknown zone. Dafny guesses this measure from the
     guard w < b, so the line is optional.
  5. After the loop w == b (ordered boundaries + negated guard), so the unknown zone is empty
     and the zone invariants are the zone postconditions.                                     R4
  Checkpoints. Without the boundary invariant: "a postcondition could not be proved on this
  return path" on `ensures 0 <= r <= w <= a.Length`, plus "index out of range" on each zone
  invariant and on `match a[w]`. Without the multiset invariant: the postcondition error on
  `ensures multiset(…)`. Without one zone invariant: the postcondition error on that zone's
  `ensures`. Advancing w in the Blue case (`w := w + 1;` after the swap): "this invariant could
  not be proved to be maintained by the loop" on the boundary invariant and on the White
  invariant. Not advancing w in the Red case: "decreases expression might not decrease" at
  `while w < b`; with `decreases b - w` also deleted, "cannot prove termination; try supplying
  a decreases clause for the loop" there instead. Without `decreases b - w`: still verifies.
  The Zones invariant in place of the four, or Swap calls in place of the parallel
  assignments: verifies.
*/

// BEGIN SPEC
datatype Color = Red | White | Blue

method DutchFlag(a: array<Color>) returns (r: int, w: int)
  modifies a
  ensures 0 <= r <= w <= a.Length
  ensures forall i :: 0 <= i < r ==> a[i] == Red
  ensures forall i :: r <= i < w ==> a[i] == White
  ensures forall i :: w <= i < a.Length ==> a[i] == Blue
  ensures multiset(a[..]) == multiset(old(a[..]))
// END SPEC
{
  r, w := 0, 0;
  var b := a.Length;
  while w < b
    invariant 0 <= r <= w <= b <= a.Length
    invariant forall i :: 0 <= i < r ==> a[i] == Red
    invariant forall i :: r <= i < w ==> a[i] == White
    invariant forall i :: b <= i < a.Length ==> a[i] == Blue
    invariant multiset(a[..]) == multiset(old(a[..]))
    decreases b - w
  {
    match a[w]
    case Red =>
      a[r], a[w] := a[w], a[r];
      r, w := r + 1, w + 1;
    case White =>
      w := w + 1;
    case Blue =>
      b := b - 1;
      a[w], a[b] := a[b], a[w];
  }
}

// MILESTONE (optional: change or delete)
// The loop invariant, packaged as a predicate over the zones.
ghost predicate Zones(s: seq<Color>, r: int, w: int, b: int)
{
  0 <= r <= w <= b <= |s| &&
  (forall i :: 0 <= i < r ==> s[i] == Red) &&
  (forall i :: r <= i < w ==> s[i] == White) &&
  (forall i :: b <= i < |s| ==> s[i] == Blue)
}

// MILESTONE (optional: change or delete)
method Swap(a: array<Color>, i: int, j: int)
  requires 0 <= i < a.Length && 0 <= j < a.Length
  modifies a
  ensures a[i] == old(a[j]) && a[j] == old(a[i])
  ensures forall k :: 0 <= k < a.Length && k != i && k != j ==> a[k] == old(a[k])
  ensures multiset(a[..]) == multiset(old(a[..]))
{
  a[i], a[j] := a[j], a[i];
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Keep three boundaries r <= w <= b and look at a[w], the first unknown element (R4 for the
    zones and their invariants, R1 for the case split on its color).
H2. Red: swap it to position r (R2) and advance both r and w. White: advance w. Blue: shrink b
    and swap a[w] with a[b] (do not advance w: the element that arrived is still unknown). The
    multiset invariant (R3) survives each swap by itself.
H3. invariant 0 <= r <= w <= b <= a.Length, plus one forall per colored zone (the Blue one is
    forall i :: b <= i < a.Length ==> a[i] == Blue), plus
    multiset(a[..]) == multiset(old(a[..])); decreases b - w
*/
