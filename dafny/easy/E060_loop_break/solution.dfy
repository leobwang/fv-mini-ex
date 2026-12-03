// E060 | First negative with break | 2-3 min | while, break, loop exit
// GOAL
//   FirstNeg(s) returns the index i of the first negative element of s, or |s| if s has none:
//   every element before i is >= 0, and if i < |s| then s[i] < 0. Write it as a while loop over
//   i that leaves with break as soon as s[i] is negative.
//
// GUIDE
//   Entry R1 (the one new construct) and W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · FirstNeg
  1. Start at i := 0 and loop while i < |s|. Inside the body the guard is known, so s[i] is
     in range.                                                                               W1
  2. Two invariants:
       i stays in range:          i <= |s|                                                   W1
       nothing negative so far:   forall k :: 0 <= k < i ==> …                               W1
         (the third postcondition, read at the current i)
  3. In the body: if s[i] is negative, leave the loop with break, BEFORE moving i on;
     otherwise i := i + 1.                                                                   R1
  4. After the loop there are two exits: the guard is false (i == |s|, so the second
     postcondition holds with nothing to check), or the loop broke (s[i] < 0).               R1
  Checkpoints. No break (the body only i := i + 1): one error, "this invariant could not be
  proved to be maintained by the loop", on the nothing-negative invariant. Without
  i <= |s|: "a postcondition could not be proved on this return path" on ensures i <= |s|,
  plus "index out of range" at s[k] in the other invariant. Without the nothing-negative
  invariant: that postcondition error on the forall ensures. i := i + 1 before the break test:
  three errors (that postcondition error on the forall ensures, the invariant error, and
  "index out of range" at s[i]).
*/

// BEGIN SPEC
method FirstNeg(s: seq<int>) returns (i: nat)
  ensures i <= |s|
  ensures i < |s| ==> s[i] < 0
  ensures forall k :: 0 <= k < i ==> s[k] >= 0
// END SPEC
{
  i := 0;
  while i < |s|
    invariant i <= |s|
    invariant forall k :: 0 <= k < i ==> s[k] >= 0
  {
    if s[i] < 0 { break; }
    i := i + 1;
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Scan s from the left; the loop ends either at the end of s or at the first negative
    element. A break gives the loop its second exit (R1).
H2. while i < |s| with two invariants: the range of i, and "no negative element before i"
    (W1). In the body, test s[i] first and break; only then step i.
H3. invariant forall k :: 0 <= k < i ==> s[k] >= 0      body: if s[i] < 0 { break; } …
*/
