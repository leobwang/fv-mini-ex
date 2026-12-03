// M079 | Palindrome check | 5-10 min | two pointers, string [R17]
// GOAL
//   Decide whether s reads the same forwards and backwards, comparing from both ends.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · IsPalindrome
  1. Two pointers: i at the front (start 0), j at the back (start |s| - 1, which is -1 for "").  R1
  2. One loop `while i < j`: it stops when the pointers meet or cross, so it scans only the
     outer half of s.                                                                          R1, R4
  3. Two invariants:
       j mirrors i, and i stays in range:        0 <= i <= |s| && j == …                       R1, R2
         (without the bound i <= |s|, the indexes k and |s| - 1 - k below may leave s)
       the outer pairs passed so far match:      forall k :: 0 <= k < i ==> s[k] == …           R3
  4. In the body: if s[i] and s[j] differ, return false at once (R3); otherwise move both
     pointers inward in one assignment, `i, j := i + 1, j - 1;`.                               R1, R3
  5. After the loop, return true. No step is needed there: every index not yet passed has its
     mirror below i or is its own mirror (the middle character), so the checked half covers the
     whole string.                                                                             R4
  Checkpoints. Without the bound i <= |s|: two "index out of range" errors on the invariant of
  the passed pairs. Without the mirror clause j == …: four errors (that invariant "could not be
  proved to be maintained by the loop", "index out of range" twice on the comparison, and the
  postcondition on `return true`). Without the passed-pairs invariant: one error, the
  postcondition on `return true`. Without the early return: that invariant is not maintained.
*/

// BEGIN SPEC
method IsPalindrome(s: string) returns (b: bool)
  ensures b <==> forall i :: 0 <= i < |s| ==> s[i] == s[|s| - 1 - i]
// END SPEC
{
  var i, j := 0, |s| - 1;
  while i < j
    invariant 0 <= i <= |s| && j == |s| - 1 - i
    invariant forall k :: 0 <= k < i ==> s[k] == s[|s| - 1 - k]
  {
    if s[i] != s[j] { return false; }
    i, j := i + 1, j - 1;
  }
  return true;
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Compare s[i] with its mirror s[j] and move both inward (R1); stop with false at the first
    pair that differs (R3). W1 does this on two sequences; here it is one string, and the loop
    can stop halfway (R4).
H2. Invariants: j is i's mirror and i stays within 0 .. |s| (R1, R2); the outer pairs passed so
    far match (R3). After the loop, return true: the passed half already covers every index (R4).
H3. invariant 0 <= i <= |s| && j == |s| - 1 - i
    invariant forall k :: 0 <= k < i ==> s[k] == s[|s| - 1 - k]
*/
