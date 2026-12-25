// H042 | Longest common subsequence | 40-75 min | DP table, array2, nested loop invariants
// GOAL
//   Compute the LCS length of a and b bottom-up in a 2-D table T, where T[p, q] is the cell in
//   row p, column q, in O(|a| * |b|) time; prove it equals the (exponential) recursive
//   specification LCS(a, b, |a|, |b|). LCS is a ghost function: the ensures and the invariants may
//   use it, the code may not. The check does not see the running time: a compiled copy of LCS
//   (exponential) also verifies, and that is not a solution. Give the table invariants explicit
//   triggers {:trigger T[p, q]}: without them the proof can run out of resource (guide.dfy, entry
//   R4).
//
// GUIDE
//   Entries R1–R6: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each method and lemma below has a SKELETON: the order in which those entries are used.

/* SKELETON · LCSLength
  1. m, n := |a|, |b|. Allocate the table T with m + 1 rows and n + 1 columns; T[i, j] will
     hold LCS(a, b, i, j). Its cells start arbitrary, so every one must be written.          R1
  2. Two nested loops, row by row, left to right: for i := 0 to m + 1, and inside it
     for j := 0 to n + 1. Then row i - 1 and T[i, j - 1] are ready when T[i, j] is computed.  R3
  3. Outer invariant: every row above i is right:
       forall p, q :: 0 <= p < i && 0 <= q <= n ==> T[p, q] == …                             R3
  4. Inner invariants: the outer invariant again (the inner loop writes T, so it is forgotten
     otherwise), and row i is right left of j:  forall q :: 0 <= q < j ==> T[i, q] == …    R3, R2
  5. Give both copies of the rows-above quantifier the trigger {:trigger T[p, q]}, written
     after `forall p, q`. (A trigger {:trigger T[i, q]} on the row invariant does no harm.)  R4
  6. In the body: compute the new value into a local v by the three cases of LCS(a, b, i, j),
     reading only cells the invariants cover; assert v == LCS(a, b, i, j) as a check (the
     verifier unfolds LCS one level by itself); then write T[i, j] := v.                     R1
  7. After the loops (i = m + 1) the outer invariant covers T[m, n]: len := T[m, n].
  Checkpoints. Without the inner copy of the outer invariant: "this invariant could not be proved
  to be maintained by the loop" on the outer invariant, and "assertion might not hold" on the
  assert of step 6. Without the row invariant: the same two errors. Without the trigger on both
  copies of the rows-above invariant: "Verification out of resource" on LCSLength (dropping only
  one of the two still verifies).
*/

// BEGIN SPEC
function Max(x: nat, y: nat): nat { if x >= y then x else y }

ghost function LCS(a: seq<int>, b: seq<int>, i: nat, j: nat): nat
  requires i <= |a| && j <= |b|
{
  if i == 0 || j == 0 then 0
  else if a[i - 1] == b[j - 1] then LCS(a, b, i - 1, j - 1) + 1
  else Max(LCS(a, b, i - 1, j), LCS(a, b, i, j - 1))
}

method LCSLength(a: seq<int>, b: seq<int>) returns (len: nat)
  ensures len == LCS(a, b, |a|, |b|)
// END SPEC
{
  var m, n := |a|, |b|;
  var T := new nat[m + 1, n + 1];
  for i := 0 to m + 1
    invariant forall p, q {:trigger T[p, q]} :: 0 <= p < i && 0 <= q <= n ==> T[p, q] == LCS(a, b, p, q)
  {
    for j := 0 to n + 1
      invariant forall p, q {:trigger T[p, q]} :: 0 <= p < i && 0 <= q <= n ==> T[p, q] == LCS(a, b, p, q)
      invariant forall q {:trigger T[i, q]} :: 0 <= q < j ==> T[i, q] == LCS(a, b, i, q)
    {
      var v: nat;
      if i == 0 || j == 0 {
        v := 0;
      } else if a[i - 1] == b[j - 1] {
        v := T[i - 1, j - 1] + 1;
      } else {
        v := Max(T[i - 1, j], T[i, j - 1]);
      }
      assert v == LCS(a, b, i, j);
      T[i, j] := v;
    }
  }
  len := T[m, n];
}

// MILESTONE (optional: change or delete)
// Space-saving variant: only the previous row is needed. Same answer, O(|b|) memory.
/* SKELETON · LCSTwoRows (milestone)
  1. prev := row 0 of the table, a new array of n + 1 zeros: new nat[n + 1](_ => 0).          R5
  2. for i := 1 to |a| + 1. Invariants: prev.Length == n + 1, and prev holds row i - 1:
       forall q :: 0 <= q <= n ==> prev[q] == …                                               R2
  3. In the body: a new array cur, cur[0] := 0, then an inner loop for j := 1 to n + 1 with
     `modifies cur` (so prev keeps its contents) and "cur is right left of j".           R5, R2
  4. prev := cur ends the pass; after the loop, len := prev[n].                              W1
  Checkpoints. Without `modifies cur`: "this invariant could not be proved to be maintained by
  the loop" on the cur invariant. Without cur[0] := 0: "this loop invariant could not be proved
  on entry" on the same invariant.
*/
method LCSTwoRows(a: seq<int>, b: seq<int>) returns (len: nat)
  ensures len == LCS(a, b, |a|, |b|)
{
  var n := |b|;
  var prev := new nat[n + 1](_ => 0);
  for i := 1 to |a| + 1
    invariant fresh(prev) && prev.Length == n + 1
    invariant forall q :: 0 <= q <= n ==> prev[q] == LCS(a, b, i - 1, q)
  {
    var cur := new nat[n + 1];
    cur[0] := 0;
    for j := 1 to n + 1
      modifies cur
      invariant forall q :: 0 <= q < j ==> cur[q] == LCS(a, b, i, q)
    {
      if a[i - 1] == b[j - 1] {
        cur[j] := prev[j - 1] + 1;
      } else {
        cur[j] := Max(prev[j], cur[j - 1]);
      }
    }
    prev := cur;
  }
  len := prev[n];
}

// MILESTONE (optional: change or delete)
// A common subsequence is no longer than either prefix. {:induction false}: Dafny would find this
// induction by itself; here the proof is the recursive calls you write (R6).
/* SKELETON · LCSBound (milestone)
  1. Split on the three cases of LCS(a, b, i, j): i == 0 || j == 0, a[i - 1] == b[j - 1], else.
  2. In each recursive case, call LCSBound once for every LCS term that case unfolds to (one call,
     then two calls). Each call is an induction hypothesis; the base case needs none.           R6
  Checkpoints. Without the call of the equal case, or without either call of the last case: "a
  postcondition could not be proved on this return path", on both conjuncts of the ensures.
*/
lemma {:induction false} LCSBound(a: seq<int>, b: seq<int>, i: nat, j: nat)
  requires i <= |a| && j <= |b|
  ensures LCS(a, b, i, j) <= i && LCS(a, b, i, j) <= j
{
  if i == 0 || j == 0 {
  } else if a[i - 1] == b[j - 1] {
    LCSBound(a, b, i - 1, j - 1);
  } else {
    LCSBound(a, b, i - 1, j);
    LCSBound(a, b, i, j - 1);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Fill the table row by row, left to right (R3), so T[i - 1, *] and T[i, j - 1] are ready when
    you compute T[i, j]. The entry T[i, j] mirrors one unfolding of LCS(a, b, i, j). R4 fills its
    table column by column; here the roles of rows and columns are swapped. LCSBound is an
    induction on the pair (i, j), as R6 is on Binom.
H2. Outer invariant: rows 0 .. i-1 are correct. Inner invariants: the outer one again (R3), plus
    row i is correct left of j (R2). Trigger the rows-above quantifiers on the cell T[p, q] (R4).
    The verifier unfolds LCS once per new cell by itself. LCSTwoRows: W1, with LCS for Binom.
    LCSBound: follow the three cases of LCS; each LCS term of a case needs its own call (R6).
H3. invariant forall p, q {:trigger T[p, q]} :: 0 <= p < i && 0 <= q <= n ==> T[p, q] == LCS(a, b, p, q)
    inner: invariant forall q {:trigger T[i, q]} :: 0 <= q < j ==> T[i, q] == LCS(a, b, i, q)
    (compute the new value into a local v, assert v == LCS(a, b, i, j), then write T[i, j] := v)
    LCSBound, last case: LCSBound(a, b, i - 1, j); LCSBound(a, b, i, j - 1);
*/
