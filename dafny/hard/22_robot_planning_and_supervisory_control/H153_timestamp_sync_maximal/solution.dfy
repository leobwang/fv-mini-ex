// H153 | Sensor timestamp pairing: valid, injective, maximal | 45-90 min | two pointers, cross invariant, exists witnesses, assign such that, forall statements, induction on a distance, milestones, robotics
// GOAL
//   A robot fuses two sensors, say a camera and a lidar. Each sends a stream of message
//   timestamps in microseconds: a: seq<int> and b: seq<int>, each strictly increasing (Incr:
//   every timestamp is later than the one before it). Two timestamps x, y are Close when
//   Abs(x - y) <= tol, for a tolerance tol: nat (Abs is the absolute value). A pairing is
//   m: seq<(nat, nat)>; a pair (i, j) in m pairs a-message i with b-message j. Matching(a, b, tol,
//   m): every pair is in range and Close, and both indices strictly increase along m, so no
//   message is paired twice (injective) and the order is kept. UsedA(m, i) / UsedB(m, j): index
//   i of a / j of b appears in some pair of m. Maximal(a, b, tol, m): no unused a-message is
//   Close to an unused b-message, so nothing more can be paired. Write Sync, which returns a
//   Matching that is Maximal, with the greedy two-pointer algorithm: look at a[i] and b[j]; pair
//   them when they are Close, otherwise move past the smaller (earlier) timestamp. The model is
//   this greedy tolerance pairing of two sorted streams only, not ROS message_filters'
//   ApproximateTime policy (no queues, no third stream, no best-match search).
//
// GUIDE
//   Entries R1–R5, W1–W2: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used, by milestone.

/* SKELETON · Sync
  The milestones below the spec (IncrLe, UsedAppend, SkipA, SkipB) are one decomposition; prove
  them first, in this order.
  1. IncrLe: Incr speaks about neighbours only. Induct on the distance y - x: when x < y, call
     IncrLe at (x, y - 1); Incr at k = y - 1 gives the last link.                              R1
  2. UsedAppend, first two ensures: a forall statement over the used indices; in its body, name
     the position k of m that uses the index (:|) and mention position k of m + [p].           R2, R3
     Third ensures: mention the new last position |m| of m + [p].                              R4
  3. SkipA and SkipB: a forall statement whose body is IncrLe from j to y (from i to x).       W1
  4. Sync: m := [], i, j := 0, 0, and one loop `while i < |a| && j < |b|` (Dafny guesses a
     termination measure that works). Three invariants, by role:                               W2
       m is a Matching (the first postcondition, kept by every pass);
       every pair in m has its a-index below i and its b-index below j, so appending (i, j)
       keeps both index orders;                                                                R5
       the cross invariant: an unused a-index x and an unused b-index y are not Close whenever
       at least one of them is already passed (x below i, or y below j).                       W2
     Body: if a[i] and b[j] are Close, call UsedAppend on the m before the append, append (i, j)
     and move both pointers. Otherwise, if a[i] < b[j], call SkipA and move i; else call SkipB
     and move j.                                                                               W1, W2
  5. After the loop one pointer is at its end, so every pair (x, y) in range has x < i or y < j:
     the cross invariant at that point is Maximal, with no further step.                       W2
  Checkpoints. Without the SkipA call, or without the SkipB call: "this invariant could not be
  proved to be maintained by the loop", on the cross invariant. Without the UsedAppend call:
  "Verification out of resource (Sync)". Without the cross invariant: "a postcondition could not
  be proved on this return path" at the `{` that opens Sync's body, related location the Maximal
  ensures. Without the Matching invariant: the same error three times, at the same `{`, for the
  Matching ensures: once with related location its in-range-and-Close clause, twice with related
  location its index-order clause. Without the below-i-and-j invariant: "this invariant could not
  be proved to be maintained by the loop" on the Matching invariant, related location the same
  index-order clause. In IncrLe without the recursive call: "a postcondition could not be proved
  on this return path" for `ensures s[x] <= s[y]`. In UsedAppend without the line that mentions
  position |m|: two such errors on the third ensures, related locations the bodies of UsedA and
  UsedB. In UsedAppend without either of the two lines that mention position k: "possible
  violation of postcondition of forall statement" at the `forall` line that holds it (the UsedA
  one or the UsedB one), related location the body of UsedA or of UsedB. In SkipA without its
  forall statement: the postcondition error on its ensures; the same for SkipB.
  Try a checkpoint on a copy of this file: tools/check-file <copy>.
*/

// BEGIN SPEC
// The absolute value of x.
function Abs(x: int): int { if x < 0 then -x else x }

// Timestamps x and y are at most tol microseconds apart.
predicate Close(x: int, y: int, tol: nat) { Abs(x - y) <= tol }

// The stream s is strictly increasing: each timestamp is later than the one before it.
predicate Incr(s: seq<int>) { forall k :: 0 <= k < |s| - 1 ==> s[k] < s[k + 1] }

// m pairs a-indices with b-indices: every pair is in range and Close, and both indices
// strictly increase along m (so no message is paired twice, and the order is kept).
predicate Matching(a: seq<int>, b: seq<int>, tol: nat, m: seq<(nat, nat)>)
{
  (forall k :: 0 <= k < |m| ==> m[k].0 < |a| && m[k].1 < |b| && Close(a[m[k].0], b[m[k].1], tol)) &&
  (forall k :: 0 <= k < |m| - 1 ==> m[k].0 < m[k + 1].0 && m[k].1 < m[k + 1].1)
}

// a-index i (b-index j) appears in some pair of m.
ghost predicate UsedA(m: seq<(nat, nat)>, i: nat) { exists k :: 0 <= k < |m| && m[k].0 == i }
ghost predicate UsedB(m: seq<(nat, nat)>, j: nat) { exists k :: 0 <= k < |m| && m[k].1 == j }

// No unused a-message is Close to an unused b-message.
ghost predicate Maximal(a: seq<int>, b: seq<int>, tol: nat, m: seq<(nat, nat)>)
{
  forall i, j :: 0 <= i < |a| && 0 <= j < |b| && !UsedA(m, i) && !UsedB(m, j) ==> !Close(a[i], b[j], tol)
}

method Sync(a: seq<int>, b: seq<int>, tol: nat) returns (m: seq<(nat, nat)>)
  requires Incr(a) && Incr(b)
  ensures Matching(a, b, tol, m)
  ensures Maximal(a, b, tol, m)
// END SPEC
{
  m := [];
  var i, j := 0, 0;
  while i < |a| && j < |b|
    invariant Matching(a, b, tol, m)
    invariant forall k :: 0 <= k < |m| ==> m[k].0 < i && m[k].1 < j
    invariant forall x, y :: 0 <= x < |a| && 0 <= y < |b| && (x < i || y < j) && !UsedA(m, x) && !UsedB(m, y) ==> !Close(a[x], b[y], tol)
  {
    if Close(a[i], b[j], tol) {
      UsedAppend(m, (i, j));   // WHY: a lemma about the m before the append
      m := m + [(i, j)];
      i, j := i + 1, j + 1;
    } else if a[i] < b[j] {
      SkipA(a, b, tol, i, j);
      i := i + 1;
    } else {
      SkipB(a, b, tol, i, j);
      j := j + 1;
    }
  }
}

// MILESTONE (optional: change or delete)
// In a strictly increasing stream, a later index never holds an earlier timestamp.
lemma IncrLe(s: seq<int>, x: nat, y: nat)
  requires Incr(s) && x <= y < |s|
  ensures s[x] <= s[y]
  decreases y - x
{
  if x < y {
    IncrLe(s, x, y - 1);
  }
}

// MILESTONE (optional: change or delete)
// Appending a pair p keeps every used index used, and uses both indices of p.
lemma UsedAppend(m: seq<(nat, nat)>, p: (nat, nat))
  ensures forall x :: UsedA(m, x) ==> UsedA(m + [p], x)
  ensures forall y :: UsedB(m, y) ==> UsedB(m + [p], y)
  ensures UsedA(m + [p], p.0) && UsedB(m + [p], p.1)
{
  forall x | UsedA(m, x) ensures UsedA(m + [p], x) {
    var k :| 0 <= k < |m| && m[k].0 == x;
    assert (m + [p])[k] == m[k];
  }
  forall y | UsedB(m, y) ensures UsedB(m + [p], y) {
    var k :| 0 <= k < |m| && m[k].1 == y;
    assert (m + [p])[k] == m[k];
  }
  assert (m + [p])[|m|] == p;
}

// MILESTONE (optional: change or delete)
// a[i] is too early for b[j], so it is too early for every later b-message as well.
lemma SkipA(a: seq<int>, b: seq<int>, tol: nat, i: nat, j: nat)
  requires Incr(b) && i < |a| && j < |b|
  requires !Close(a[i], b[j], tol) && a[i] < b[j]
  ensures forall y :: j <= y < |b| ==> !Close(a[i], b[y], tol)
{
  forall y | j <= y < |b| { IncrLe(b, j, y); }
}

// MILESTONE (optional: change or delete)
// b[j] is too early for a[i], so it is too early for every later a-message as well.
lemma SkipB(a: seq<int>, b: seq<int>, tol: nat, i: nat, j: nat)
  requires Incr(a) && i < |a| && j < |b|
  requires !Close(a[i], b[j], tol) && b[j] <= a[i]
  ensures forall x :: i <= x < |a| ==> !Close(a[x], b[j], tol)
{
  forall x | i <= x < |a| { IncrLe(a, i, x); }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Incr gives neighbours only, so "later is larger" needs an induction (R1). The loop is W2's
    two-pointer loop, with Close in place of equality, and with the unused filters: an index
    that is paired drops out of Maximal.
H2. Invariants: Matching, the bound on m's indices (R5), and W2's cross invariant restricted to
    unused indices. Pairing needs UsedAppend (R2–R4): an index still unused after the append was
    unused before it, and (i, j) itself is now used. Skipping needs SkipA or SkipB (W1): the
    skipped timestamp is Close to nothing later.
H3. invariant forall k :: 0 <= k < |m| ==> m[k].0 < i && m[k].1 < j
    invariant forall x, y :: 0 <= x < |a| && 0 <= y < |b| && (x < i || y < j) && !UsedA(m, x) && !UsedB(m, y) ==> !Close(a[x], b[y], tol)
    UsedAppend body: forall x | UsedA(m, x) ensures UsedA(m + [p], x)
                     { var k :| 0 <= k < |m| && m[k].0 == x; assert (m + [p])[k] == m[k]; }
*/
