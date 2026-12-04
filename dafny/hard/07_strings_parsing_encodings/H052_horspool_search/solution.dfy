// H052 | Horspool string search | 30-60 min | string search, bad-character shift, ghost predicate, map<char, int> table, frozen code with invariant slots, lemma hook, induction on an index, skip soundness, milestones
// GOAL
//   Prove Horspool's string search correct: Horspool(p, t) returns the first position where
//   the pattern p occurs in the text t, or -1 if p occurs nowhere. MatchAt(p, t, i) says the
//   window of t at i matches: 0 <= i, i + |p| <= |t| and t[i..i + |p|] == p.
//   LastBefore(p, c, k) is the largest j < k with p[j] == c, or -1 if c is not in p[..k].
//   Shift(p, c) = |p| - 1 - LastBefore(p, c, |p| - 1) is the bad-character shift: how far the
//   window may move when its last character is c, so that the last earlier c in p (the last
//   position of p not counted) lines up under it; if p has no such c, the window jumps |p|.
//   Named subset: Horspool's rule on the window's last character only (no good-suffix rule), the
//   window compared by slice equality. Chars compare by code.
//   The method's statements are frozen (spec regions inside its body): a naive search over every
//   i would meet the spec otherwise. You fill the two invariant slots (between a while line and
//   its {) and the two milestones after the method. The frozen code calls Skip(p, t, i, sh), so
//   Skip may be restated but not renamed or deleted.
//   LastBeforeOk and Skip carry {:induction false}: Dafny's automatic induction would prove
//   LastBeforeOk with an empty body, so here the induction hypothesis is a call you write.
//   Review rule (./check cannot enforce it): every lemma you add carries {:induction false} too,
//   and no other {:induction ...} attribute appears.
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
ghost predicate MatchAt(p: string, t: string, i: int)
{
  0 <= i && i + |p| <= |t| && t[i..i + |p|] == p
}

ghost function LastBefore(p: string, c: char, k: int): int
  requires 0 <= k <= |p|
  decreases k
{
  if k == 0 then -1 else if p[k - 1] == c then k - 1 else LastBefore(p, c, k - 1)
}

ghost function Shift(p: string, c: char): int
  requires |p| > 0
{
  |p| - 1 - LastBefore(p, c, |p| - 1)
}
// END SPEC

/* SKELETON · Horspool
  The code is frozen: a table loop (tbl[p[j]] := |p| - 1 - j for each j < |p| - 1, so a later
  write for the same character wins), then a search loop that returns i if the window at i
  matches, and otherwise calls Skip and moves i on by the table's shift sh. Do the milestones
  first, then the two slots.
  1. LastBeforeOk (milestone 1): what LastBefore means, as bounds and "no c strictly between
     LastBefore(p, c, k) and k". An induction on k that follows LastBefore's own recursion:
     when k > 0, the call on k - 1 is the induction hypothesis.                              R1
  2. Skip (milestone 2): skip soundness. Its body is one call, LastBeforeOk at the window's last
     character and |p| - 1. A matching window at k, with i < k < i + sh, would put that
     character at position i + |p| - 1 - k of p, strictly between LastBefore and |p| - 1; the
     verifier finds that contradiction by itself.                                           R3
  3. The table-loop slot: three invariants.
       j stays in range (the next two apply LastBefore at j)                                 R2
       every key of tbl holds the shift for the part of p scanned so far (LastBefore at j)   R2
       a character that is not a key does not occur in that part                            R2
     The body needs no step: LastBefore at j + 1 unfolds one level by itself.
  4. The search-loop slot: one invariant, "no window before i matches". Skip's two ensures give
     what this loop needs: sh >= 1 (the loop terminates) and the range fact (the invariant
     survives i := i + sh). No bound on i is needed: Dafny infers 0 <= i from the loop's
     measure. No fact about tbl either: this loop assigns neither tbl nor j, so what the
     table-loop invariants say at j == |p| - 1 is still known, and it gives Skip's
     requires sh == Shift(…).                                                            R4, R5
  Checkpoints. In LastBeforeOk, without the call: four "a postcondition could not be proved on
  this return path", one per ensures and two on the first (-1 <= … and … < k). The call without its if k > 0: "a
  precondition for this call could not be proved". In Skip, without the call: the same
  postcondition error twice, on ensures 1 <= sh and on the range ensures. Skip without ensures
  1 <= sh: "cannot prove termination; try supplying a decreases clause for the loop", at the
  search loop's while line. Without the range invariant of the table loop: "function
  precondition could not be proved" on each of the other two (related location: LastBefore's
  requires 0 <= k <= |p|), plus the Skip error below. Without either of the other two: "a
  precondition for this call could not be proved" at the Skip call only, related location
  requires sh == Shift(…). The table loop's own invariants still verify: the miss shows up
  where the table is read. Without the search-loop invariant: two "a postcondition could not
  be proved on this return path", at return i (on the forall half of the r != -1 ensures) and
  at return -1.
*/

// BEGIN SPEC
method Horspool(p: string, t: string) returns (r: int)
  requires |p| > 0
  ensures r == -1 ==> forall k :: 0 <= k ==> !MatchAt(p, t, k)
  ensures r != -1 ==> MatchAt(p, t, r) && forall k :: 0 <= k < r ==> !MatchAt(p, t, k)
{
  var tbl: map<char, int> := map[];
  var j := 0;
  while j < |p| - 1
  // END SPEC
    invariant 0 <= j <= |p| - 1
    invariant forall d :: d in tbl ==> tbl[d] == |p| - 1 - LastBefore(p, d, j)
    invariant forall d :: d !in tbl ==> LastBefore(p, d, j) == -1
  // BEGIN SPEC
  {
    tbl := tbl[p[j] := |p| - 1 - j];
    j := j + 1;
  }
  var i := 0;
  while i <= |t| - |p|
  // END SPEC
    invariant forall k :: 0 <= k < i ==> !MatchAt(p, t, k)
  // BEGIN SPEC
  {
    if t[i..i + |p|] == p {
      return i;
    }
    var c := t[i + |p| - 1];
    var sh := if c in tbl then tbl[c] else |p|;
    Skip(p, t, i, sh);
    i := i + sh;
  }
  return -1;
}
// END SPEC

// MILESTONE (optional: change or delete)
// LastBefore(p, c, k) is the last place of c in p[..k]: in range, holding c when it is not -1,
// and no c after it below k.
lemma {:induction false} LastBeforeOk(p: string, c: char, k: int)
  requires 0 <= k <= |p|
  ensures -1 <= LastBefore(p, c, k) < k
  ensures LastBefore(p, c, k) >= 0 ==> p[LastBefore(p, c, k)] == c
  ensures forall j :: LastBefore(p, c, k) < j < k ==> p[j] != c
{
  if k > 0 {
    LastBeforeOk(p, c, k - 1);
  }
}

// MILESTONE (optional: change or delete; the frozen code calls it, so keep the name and arity)
// Skip soundness: if the window at i does not match and sh is the bad-character shift of its
// last character, then sh >= 1 and no window at i, i + 1, ..., i + sh - 1 matches.
lemma {:induction false} Skip(p: string, t: string, i: int, sh: int)
  requires |p| > 0 && 0 <= i && i + |p| <= |t| && !MatchAt(p, t, i)
  requires sh == Shift(p, t[i + |p| - 1])
  ensures 1 <= sh
  ensures forall k :: i <= k < i + sh ==> !MatchAt(p, t, k)
{
  LastBeforeOk(p, t[i + |p| - 1], |p| - 1);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Three small proofs around frozen code. LastBeforeOk is R1 turned around: LastBefore
    recurses down on k, so the lemma calls itself on k - 1. Skip is R3: one call to
    LastBeforeOk. The table loop is R2 (a key and a non-key invariant, both "so far", at j);
    the search loop is R4, and R5 explains why it needs nothing about the table.
H2. LastBeforeOk: one if, one recursive call. Skip: one call, at the window's last character
    and k = |p| - 1. Table loop: a bound on j, "keys hold |p| - 1 - LastBefore(p, d, j)", and
    "non-keys have LastBefore(p, d, j) == -1". Search loop: one invariant over the windows
    already passed.
H3. LastBeforeOk:  if k > 0 { LastBeforeOk(p, c, k - 1); }
    Skip:          LastBeforeOk(p, t[i + |p| - 1], |p| - 1);
    table loop:    invariant 0 <= j <= |p| - 1
                   invariant forall d :: d in tbl ==> tbl[d] == |p| - 1 - LastBefore(p, d, j)
                   invariant forall d :: d !in tbl ==> LastBefore(p, d, j) == -1
    search loop:   invariant forall k :: 0 <= k < i ==> !MatchAt(p, t, k)
*/
