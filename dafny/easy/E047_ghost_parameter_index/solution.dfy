// E047 | Ghost parameter as a promise | 2-3 min | ghost parameter, while, invariant, decreases
// GOAL
//   f: nat -> int has no length, so nothing compiled bounds a search in it. The caller promises,
//   through the ghost parameter w, that f(w) == x. Implement FindIndex with a while loop: return the
//   FIRST index i with f(i) == x. w is erased at run time, so the loop body may not read it, but its
//   invariant and decreases clause may. The frozen TestFindIndex calls it with the promise w = 2.
//
// GUIDE
//   Entries R1 (the construct) and W1–W2 (it in use): experiments (toggle a step, see its error).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · FindIndex
  1. Compiled code only: start at i := 0 and step i := i + 1 while f(i) != x. No w here.
  2. Invariant "no earlier index holds x": forall k :: 0 <= k < i ==> f(k) != x. After the loop,
     it and the negated guard f(i) == x are the two ensures.
  3. Termination comes from the promise: decreases w - i, with the bound i <= w as an
     invariant. (Step 2's invariant already implies i <= w: at k = w it would contradict
     f(w) == x. Stating it does no harm.)                                                     R1
  TestFindIndex (frozen) is the caller's side, as in W2: it passes 2 for w and proves f(2) == 9.
  Checkpoints. Without the decreases clause: "cannot prove termination; try supplying a decreases
  clause for the loop", at the while. Without step 2's invariant: "a postcondition could not be
  proved on this return path", on the ensures with forall. Without both invariants: that error,
  and "decreases expression must be bounded below by 0 at end of loop iteration" on w - i.
*/

// BEGIN SPEC
method FindIndex(f: nat -> int, x: int, ghost w: nat) returns (i: nat)
  requires f(w) == x
  ensures f(i) == x
  ensures forall k :: 0 <= k < i ==> f(k) != x
// END SPEC
{
  i := 0;
  while f(i) != x
    invariant i <= w
    invariant forall k :: 0 <= k < i ==> f(k) != x
    decreases w - i
  {
    i := i + 1;
  }
}

// BEGIN SPEC
method TestFindIndex()
{
  var i := FindIndex(n => 2 * n + 5, 9, 2);
  assert i == 2;
}
// END SPEC

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The guard f(i) != x gives Dafny no termination measure; the only bound is the promise w
    (R1: the deadline in R1_wait).
H2. Two invariants, "no earlier index holds x" and "i has not passed w", and a decreases clause
    on the distance to w (R1; ANNOTATION_EFFECTS.md, Loops).
H3. invariant i <= w   invariant forall k :: 0 <= k < i ==> f(k) != x   decreases w - i
*/
