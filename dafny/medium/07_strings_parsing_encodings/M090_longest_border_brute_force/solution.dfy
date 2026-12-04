// M090 | Borders of a string | 12-18 min | string, border, slice of a slice, sequence extensionality, downward search
// GOAL
//   A border of a string t is a string that is both a prefix and a suffix of t. IsBorder(t, k)
//   says t has one of length k: k <= |t| and t[..k] == t[|t| - k..] (the first k characters
//   equal the last k). Every t has the border of length 0 (two empty slices) and the one of
//   length |t| (t itself); a proper border is shorter than t. Example: "abab" has borders of
//   length 0, 2 ("ab") and 4.
//   Prove Extend: for 0 < k <= i < |s|, the first i + 1 characters s[..i + 1] have a border of
//   length k exactly when the first i characters s[..i] have one of length k - 1 and the
//   character after that shorter border matches the new last one, s[k - 1] == s[i]. (This is
//   how the KMP string-search algorithm grows borders one character at a time.)
//   Then write LongestBorder: the longest proper border of a non-empty s, found by trying the
//   lengths |s| - 1, |s| - 2, ... downward and stopping at the first one that is a border.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma and the method below each have a SKELETON: the order in which those entries are used.

/* SKELETON · Extend
  1. Dafny unfolds both IsBorder terms by itself. Each becomes an equation between two slices
     of a slice: of s[..i + 1] on the left of <==>, of s[..i] on the right. The suffix sides
     need nothing from you.                                                                  R1
  2. The prefix sides do: write each prefix of a prefix as one prefix of s. One assert per
     side.                                                                                   R1
  3. Now the left equation is about k characters and the right one about k - 1. Steps 1-2
     already prove right to left (<==). Left to right (==>) needs one more assert that writes
     one of the k-character slices as its first k - 1 characters.                            R2
  Checkpoints. An empty body, or any one of the three asserts missing: "a postcondition could
  not be proved on this return path", related location ensures IsBorder(s[..i + 1], k) <==> …,
  marked at the <==> (Dafny does not say which direction failed; with only step 3 missing it
  is ==>). Restating that ensures as an assert first does not help here: "assertion might not
  hold" on it.
*/

// BEGIN SPEC
predicate IsBorder(t: string, k: nat) { k <= |t| && t[..k] == t[|t| - k..] }

lemma Extend(s: string, i: nat, k: nat)
  requires 0 < k <= i < |s|
  ensures IsBorder(s[..i + 1], k) <==> IsBorder(s[..i], k - 1) && s[k - 1] == s[i]
// END SPEC
{
  assert s[..i + 1][..k] == s[..k];
  assert s[..i][..k - 1] == s[..k - 1];
  assert s[..k][..k - 1] == s[..k - 1];
}

/* SKELETON · LongestBorder
  1. Try the proper lengths from the longest one downward and stop at the first border: R3's
     search, turned around. IsBorder is a compiled predicate, so the guard may call it.      R3
  2. One invariant, the "nothing longer works" fact: R3's invariant, moved to the candidates
     this loop has already passed. No bound invariant: k is a nat, and Dafny infers the upper
     bound of a counter that only goes down when the bound test comes first in the guard.    R3
  3. After the loop, either k is a border, or k == 0, and 0 is always a border: two empty
     slices, which Dafny compares with no step.                                              R1
  Checkpoints. Without the invariant: "a postcondition could not be proved on this return
  path", related location ensures forall j :: k < j < |s| ==> !IsBorder(s, j). Starting at
  k := |s| instead: the same error on ensures k < |s| && IsBorder(s, k), marked at the < of
  k < |s| (Dafny splits an ensures at its top-level && and marks the half that failed). The
  guard without k > 0: "cannot prove termination; try supplying a decreases clause for the
  loop".
*/

// BEGIN SPEC
method LongestBorder(s: string) returns (k: nat)
  requires |s| > 0
  ensures k < |s| && IsBorder(s, k)
  ensures forall j :: k < j < |s| ==> !IsBorder(s, j)
// END SPEC
{
  k := |s| - 1;
  while k > 0 && !IsBorder(s, k)
    invariant forall j :: k < j < |s| ==> !IsBorder(s, j)
  {
    k := k - 1;
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Extend is pure slice algebra: unfold, then rewrite every prefix of a prefix as a prefix
    of s (R1), and drop one last character so the k- and (k - 1)-character equations meet (R2).
    LongestBorder is R3's search run downward, with the "nothing longer works" invariant.
H2. Extend: three asserts of the form x[..m][..n] == x[..n], one for s[..i + 1], one for
    s[..i], one for s[..k]. LongestBorder: while k > 0 && !IsBorder(s, k), one invariant over
    the lengths strictly between k and |s|, body k := k - 1.
H3. Extend:  assert s[..i + 1][..k] == s[..k];
             assert s[..i][..k - 1] == s[..k - 1];
             (then H2's third assert, for s[..k])
    LongestBorder:  k := |s| - 1;
                    while k > 0 && !IsBorder(s, k)
                      invariant forall j :: k < j < |s| ==> !IsBorder(s, j)
*/
