// M019 | Reverse in place | 10-15 min | two indices, old, swap [R07]
// GOAL
//   Reverse the array in place: swap a[i] with its mirror a[n - 1 - i], where n = a.Length,
//   moving inward.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · Reverse
  1. n := a.Length and a left index i from 0; the right index is its mirror n - 1 - i.
     Loop while i < n / 2, with the bound invariant 0 <= i <= n / 2.                         R3
  2. Body: swap a[i] and a[n - 1 - i] in one simultaneous assignment, then i := i + 1.        R1
  3. Three zones, in two invariants that compare the array now with old(a):                   R2
       the outer zones are done: for k < i, BOTH a[k] and its mirror a[n - 1 - k] already hold
         their final (mirrored) values:      forall k :: 0 <= k < i ==> … && …
       the middle is untouched:              forall k :: i <= k < n - i ==> …
         (each a[k] there still equals its value at the start)
     The untouched zone is what tells the body that a[i] and a[n - 1 - i] still hold their
     old values, as in W2.
  4. After the loop i == n / 2 (R3): the outer zones cover everything except, for odd n, the
     middle element a[n / 2], which is its own mirror and stays put.
  Checkpoints. Without the bound invariant: four "index out of range" errors, all on the
  done-zone invariant. Without the untouched-zone invariant: "this invariant could not be proved
  to be maintained by the loop" (twice) on the done-zone invariant, and "a postcondition could
  not be proved on this return path". Without the done-zone invariant, or with only its a[k]
  half: just the postcondition error.
*/

// BEGIN SPEC
method Reverse(a: array<int>)
  modifies a
  ensures forall i :: 0 <= i < a.Length ==> a[i] == old(a[a.Length - 1 - i])
// END SPEC
{
  var n := a.Length;
  var i := 0;
  while i < n / 2
    invariant 0 <= i <= n / 2
    invariant forall k :: 0 <= k < i ==> a[k] == old(a[n - 1 - k]) && a[n - 1 - k] == old(a[k])
    invariant forall k :: i <= k < n - i ==> a[k] == old(a[k])
  {
    a[i], a[n - 1 - i] := a[n - 1 - i], a[i];
    i := i + 1;
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Swap a[i] with its mirror a[n-1-i] (R1) for i < n / 2 (R3). The middle element (odd n) stays.
H2. Invariants (R2): the outer zones are done, i.e. for k < i both a[k] and a[n-1-k] hold the
    mirrored old values; the middle [i, n-i) is untouched, as in W2.
H3. invariant forall k :: 0 <= k < i ==> a[k] == old(a[n - 1 - k]) && a[n - 1 - k] == old(a[k])
    invariant forall k :: i <= k < n - i ==> a[k] == old(a[k])
*/
