// E043 | Recursive maximum | 2-3 min | function ensures by recursion, let expression
// GOAL
//   Define SeqMax recursively. Its own ensures, applied to the recursive call, prove it.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The function below has a SKELETON: the order in which those entries are used.

/* SKELETON · SeqMax
  1. The body is one expression. Base case: a one-element sequence; its maximum is its only
     element. Then the else branch knows |s| >= 2, so a call on s[1..] meets the requires.    R2
  2. Otherwise name the maximum of the tail with a let: var m := SeqMax(s[1..]); then the
     rest of the body may use m twice.                                                         R3
  3. SeqMax's own ensures at s[1..] are known for m: every element of the tail is <= m, and
     m in s[1..], so m in s too.                                                              R1, R4
  4. Return the larger of s[0] and m. Both ensures follow: s[0] and every tail element are
     <= the result, and the result is s[0] or m, each in s.                                  R1, R4
  Checkpoints. Without the base case (only the let and the comparison): one error, "function
  precondition could not be proved", at the call SeqMax(s[1..]), pointing to requires |s| > 0.
  Returning m alone (no comparison), or s[0] alone: one error, "a postcondition could not be
  proved on this return path", on the forall ensures. Without the let, calling SeqMax(s[1..])
  twice in the comparison also verifies: the let only saves writing the call again.
*/

// BEGIN SPEC
function SeqMax(s: seq<int>): int
  requires |s| > 0
  ensures forall i :: 0 <= i < |s| ==> s[i] <= SeqMax(s)
  ensures SeqMax(s) in s
// END SPEC
{
  if |s| == 1 then s[0]
  else
    var m := SeqMax(s[1..]);
    if s[0] >= m then s[0] else m
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Compare the head s[0] with the maximum of the tail s[1..]. The base case is the one-element
    sequence, as in R2 and W1.
H2. Name the tail's maximum with a let (R3). Its ensures at s[1..] are known (R1): it is >= every
    tail element and it is in s[1..], hence in s (R4). Return whichever of s[0] and it is larger.
H3. if |s| == 1 then s[0] else var m := SeqMax(s[1..]); …   (then the larger of s[0] and m)
*/
