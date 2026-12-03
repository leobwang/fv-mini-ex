// E011 | Increment all | 2-3 min | modifies, old
// GOAL
//   Add 1 to every element of the array, in place.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · IncrementAll
  1. One loop over i from 0 to a.Length. With a while loop, keep the bound 0 <= i <= a.Length
     as an invariant (a for loop knows it by itself). The method may write a: it has
     modifies a.                                                                             R1
  2. Two invariants, one per zone of the array:
       done:      the first i elements are their old value plus one:
                  forall j :: 0 <= j < i ==> a[j] == …old(a[j])…                             R2
                  (the postcondition, with the bound a.Length replaced by i)
       untouched: the elements from i on still hold their old values:
                  forall j :: i <= j < a.Length ==> a[j] == …                                R3
  3. In the body: increment a[i], then move i on (a while loop only; a for loop does it by
     itself). The untouched zone is what tells the verifier that a[i] is still old(a[i])
     when you read it.                                                                       R3, W1
  4. After the loop i == a.Length, so the done zone is the whole array: the postcondition.    R2
  Checkpoints. Without the untouched invariant: one error, "this invariant could not be proved
  to be maintained by the loop", on the done invariant. Without the done invariant: "a
  postcondition could not be proved on this return path" at the loop, on the ensures. Without
  the bound invariant of the while loop: two "index out of range" errors, on a[j] and old(a[j])
  in the done invariant.
*/

// BEGIN SPEC
method IncrementAll(a: array<int>)
  modifies a
  ensures forall i :: 0 <= i < a.Length ==> a[i] == old(a[i]) + 1
// END SPEC
{
  var i := 0;
  while i < a.Length
    invariant 0 <= i <= a.Length
    invariant forall j :: 0 <= j < i ==> a[j] == old(a[j]) + 1
    // WHY: without this, the verifier forgets what a[i] was before you increment it.
    invariant forall j :: i <= j < a.Length ==> a[j] == old(a[j])
  {
    a[i] := a[i] + 1;
    i := i + 1;
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. One loop (W1's shape). What do you know about the elements before i? After i? (R2, R3)
H2. Two quantified invariants: the done zone uses old (R2), and the untouched zone says those
    elements still equal their old values (R3); without it the body cannot read a[i].
H3. invariant forall j :: 0 <= j < i ==> a[j] == old(a[j]) + 1
    invariant forall j :: i <= j < a.Length ==> a[j] == old(a[j])
*/
