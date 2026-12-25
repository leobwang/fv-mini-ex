// M021 | Filter into a fresh array | 15-20 min | two passes, new array, prefix lemma
// GOAL
//   Copy the positive elements of a, in order, into a new array of exactly the right size:
//   first count them, then allocate and fill. Pos is a ghost function (spec only): the method's
//   code cannot call it, so the code builds b itself and Pos appears only in what it proves.
//   The spec cannot check the route (building the result as a sequence first and copying it
//   into b also passes): the two passes, the exact allocation and the lemma are the exercise.
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · FilterPositives
  1. Pass 1, counting: n := 0 and one loop for i := 0 to a.Length. Invariant: n is the number
     of positives in the part already scanned, n == |Pos(a[..i])|. First in the body, the step
     that lets Pos(a[..i + 1]) unfold one element; then add 1 to n when a[i] > 0.              R2
     After the loop, one more extensionality step turns a[..a.Length] into a[..], as at the
     end of W2.                                                                               W2
  2. Allocate b := new int[n]. Its length is fixed from now on, and is exactly the count.      R1
  3. A helper lemma (outside the spec): a prefix has no more positives than the whole,
       |Pos(s[..i])| <= |Pos(s)|   for 0 <= i <= |s|,
     by induction on |s|, dropping the LAST element of s while i stays fixed. Case i < |s|: an
     extensionality step shows that s[..|s| - 1][..i] is s[..i], then call the lemma on
     s[..|s| - 1]. A `decreases |s|` is optional: Dafny finds that s gets shorter by itself. Case
     i == |s|: one more extensionality step, s[..i] is s. W1 is the same
     plan for another statement (there the induction is on i).                            R4, R2
  4. Pass 2, filling: j := 0 and a second loop for i := 0 to a.Length. Two invariants:
       a bound, so that the slice b[..j] makes sense:   j <= n
       the part written so far is the answer so far:    b[..j] == …   (an array slice equal to
         a sequence; its length then gives j == |Pos(a[..i])| by itself)                      R3
     In the body: the R2 step, then the lemma at a[..] and i + 1 (it gives j < n when a[i] is
     positive), then, when a[i] > 0, write b[j] := a[i] and add 1 to j.               R2, R5, W2
  5. After the loop, b[..j] is all of b, and the second invariant is the postcondition (the
     step after pass 1 already turned a[..a.Length] into a[..]).
  Checkpoints. Without the R2 step of pass 1: "this invariant could not be proved to be
  maintained by the loop", on the count invariant. Without the lemma call in pass 2: one error,
  "index out of range", at b[j] := a[i]. Without the bound j <= n: two errors, "upper bound below
  lower bound or above length of array" on the invariant with b[..j], and "index out of range" at
  b[j] := a[i]. Without the step after pass 1: "a postcondition could not be proved on this
  return path" and "index out of range" at the write. In the lemma, without the extensionality
  step of case i < |s|: "a postcondition could not be proved on this return path", on the
  lemma's ensures. Without the recursive call it still verifies (Dafny inducts on s by itself);
  with {:induction false} on the lemma it fails on the lemma's ensures, as R4 shows.
*/

// BEGIN SPEC
ghost function Pos(s: seq<int>): seq<int>
{
  if |s| == 0 then []
  else Pos(s[..|s| - 1]) + (if s[|s| - 1] > 0 then [s[|s| - 1]] else [])
}

method FilterPositives(a: array<int>) returns (b: array<int>)
  ensures fresh(b) && b[..] == Pos(a[..])
// END SPEC
{
  var n := 0;
  for i := 0 to a.Length
    invariant n == |Pos(a[..i])|
  {
    assert a[..i + 1][..i] == a[..i];
    if a[i] > 0 { n := n + 1; }
  }
  assert a[..a.Length] == a[..];
  b := new int[n];
  var j := 0;
  for i := 0 to a.Length
    invariant j <= n
    invariant b[..j] == Pos(a[..i])
  {
    assert a[..i + 1][..i] == a[..i];
    PrefixCount(a[..], i + 1);
    if a[i] > 0 {
      b[j] := a[i];
      j := j + 1;
    }
  }
}

lemma PrefixCount(s: seq<int>, i: int)
  requires 0 <= i <= |s|
  ensures |Pos(s[..i])| <= |Pos(s)|
  decreases |s|
{
  if i < |s| {
    assert s[..|s| - 1][..i] == s[..i];
    PrefixCount(s[..|s| - 1], i);
  } else {
    assert s[..i] == s;
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Count first (the R2 step, as in pass 1 of the SKELETON), allocate exactly n (R1), then fill.
    Writing b[j] needs j < b.Length, and a lemma call supplies that (R5).
H2. Prove |Pos(s[..i])| <= |Pos(s)| by induction on |s|, dropping the last element of s (R4, with
    the R2 step as in W1). In pass 2 keep a bound j <= n and the slice invariant of R3, and call
    the lemma before the write, as W2 calls W1.
H3. lemma PrefixCount(s: seq<int>, i: int) requires 0 <= i <= |s| ensures |Pos(s[..i])| <= |Pos(s)|
    (step: assert s[..|s| - 1][..i] == s[..i]; PrefixCount(s[..|s| - 1], i);)
    Pass 2: invariant j <= n  invariant b[..j] == Pos(a[..i])  (body: PrefixCount(a[..], i + 1);)
*/
