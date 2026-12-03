// E012 | Rotate left | 1-2 min | seq, slices, concatenation
// GOAL
//   Move the first element of a non-empty sequence to the end.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The function below has a SKELETON: the order in which those entries are used.

/* SKELETON · RotateLeft
  1. The body is ONE expression (as in E003): the rest of s, followed by its first element.
  2. The rest of s is a suffix slice: everything from index 1 on. It and s[0] are legal because
     the requires gives |s| > 0 (index 0 in range; slice start 1 <= |s|).                      R1, R2
  3. s[0] is an int; to put it after a sequence, make it a one-element sequence first, then
     concatenate with +. Order matters: the slice first, the element second.                  R3, W1
  4. Nothing else: all three ensures follow from what the verifier knows about slices and +
     (length (|s| - 1) + 1; index i < |s| - 1 lands in the slice at i + 1; the last index lands
     in the one-element sequence).                                                             R2, R3
  Checkpoints. Body only the slice (step 3 left out): one error, "a postcondition could not be
  proved on this return path", with the related location |RotateLeft(s)| == |s|. Body s plus the
  one-element sequence (no slice, step 2 left out): the same error. The two parts in the other
  order: that error twice, on the forall ensures and on the last-element ensures. The element
  without brackets: a type error, "type of right argument to + (int) must agree with the result
  type (seq<int>)".
*/

// BEGIN SPEC
function RotateLeft(s: seq<int>): seq<int>
  requires |s| > 0
  ensures |RotateLeft(s)| == |s|
  ensures forall i :: 0 <= i < |s| - 1 ==> RotateLeft(s)[i] == s[i + 1]
  ensures RotateLeft(s)[|s| - 1] == s[0]
// END SPEC
{
  s[1..] + [s[0]]
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Split s into its head s[0] and its tail, then put them back together the other way round
    (R2, R3).
H2. The tail is a suffix slice (R2); the head becomes a one-element sequence so that + can join
    two sequences (R3). W1 has the same shape with the parts in other places.
H3. s[1..] + [s[0]]
*/
