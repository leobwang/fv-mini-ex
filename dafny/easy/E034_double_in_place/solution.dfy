// E034 | Double in place | 1-3 min | aggregate forall statement
// GOAL
//   Implement both methods with a single forall statement each (no loops, no invariants).
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The two methods below each have a SKELETON: the order in which those entries are used.

/* SKELETON · DoubleAll
  1. One forall statement over every index of a: the range 0 <= i < a.Length.                 R1
  2. Its body is one assignment a[i] := … . The right-hand side reads a[i] before any update,
     so there it is old(a[i]).                                                                 R1, R2
  3. Nothing else: no loop and no invariant; the ensures follows from the statement.          R1
  Checkpoints. Empty body: one error, "a postcondition could not be proved on this return
  path", on the ensures. The range 0 <= i <= a.Length: two "index out of range" errors, on
  both a[i] of the assignment. A for loop with the same body and no invariant: the
  postcondition error again (a loop forgets what it changed; R1 needs no invariant).
*/

// BEGIN SPEC
method DoubleAll(a: array<int>)
  modifies a
  ensures forall i :: 0 <= i < a.Length ==> a[i] == 2 * old(a[i])
// END SPEC
{
  forall i | 0 <= i < a.Length { a[i] := 2 * a[i]; }
}

/* SKELETON · ShiftLeft
  1. One forall statement whose range is every index EXCEPT the last: the last index has no
     right neighbour, and the second ensures says it keeps its value.                         R3
  2. Its body: a[i] := its right neighbour. All reads happen before all writes, so the
     neighbour is still its old value; nothing is "smeared" along the array.                  R2, W1
  3. The last element is outside the range, so the verifier knows it is unchanged.            R3
  Checkpoints. Empty body: one error, "a postcondition could not be proved on this return
  path", on the forall ensures. The range 0 <= i < a.Length (last index included): "index out
  of range" on a[i + 1], and the postcondition error on
  ensures a[a.Length - 1] == old(a[a.Length - 1]).
*/

// BEGIN SPEC
method ShiftLeft(a: array<int>)
  requires a.Length > 0
  modifies a
  ensures forall i :: 0 <= i < a.Length - 1 ==> a[i] == old(a[i + 1])
  ensures a[a.Length - 1] == old(a[a.Length - 1])
// END SPEC
{
  forall i | 0 <= i < a.Length - 1 { a[i] := a[i + 1]; }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Each method is one forall statement (R1); for each, ask which indices it should write (R3).
H2. DoubleAll writes every index, ShiftLeft every index but the last (R3). Right-hand sides read
    the array as it was before the statement (R2), so a[i] := a[i + 1] does not "smear" values;
    W1 reads a neighbour the same way.
H3. forall i | 0 <= i < a.Length { a[i] := 2 * a[i]; }  and  forall i | 0 <= i < a.Length - 1 { ... }
*/
