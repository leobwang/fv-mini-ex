// M151 | Range scan on a sorted secondary index | 8-12 min | method call, quantifier instantiation, forall statement, seq membership, existential ensures, secondary index, storage engines
// GOAL
//   A table is a sequence t of rows Row(key, val); a row's RowId is its position in t. A
//   secondary index on key is a sequence idx of RowIds listed in key order, so that the query
//   "every row with lo <= key < hi" reads one contiguous run of idx instead of the whole table.
//   IndexOk(t, idx) says: every entry is a RowId of t, no RowId appears twice, every RowId
//   appears, and the key t[idx[i]].key never decreases as the position i grows. LowerBound(t,
//   idx, x) is given and verified (a binary search): it returns the first position b whose key
//   is >= x (every entry before b has key < x, every entry from b on has key >= x).
//   Write RangeScan(t, idx, lo, hi) for lo <= hi. It returns out, the RowIds whose key lies in
//   the half-open range [lo, hi), as ONE slice idx[b..e] of the index: the entries before b have
//   key < lo, the entries from e on have key >= hi, and a RowId is in out exactly when its row's
//   key is in [lo, hi), the answer a full table scan would give. IndexOk is ghost: code cannot
//   call it.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment: toggle its `// ◀` step and see the error
//   it fixes, or uncomment its `// ? ` probes. R1 and R3 have probes only, no step.
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · RangeScan
  1. Two calls: b := LowerBound(t, idx, lo) and e := LowerBound(t, idx, hi). After a call the
     verifier knows the callee's ensures, and nothing from its body.                         R1
  2. The slice idx[b..e] needs b <= e, and `assert b <= e;` alone fails. In the case e < b,
     name the entry at position e in an assert: both calls' ensures speak about t[idx[e]] and
     they disagree, so the case is impossible.     if e < b { assert … ; }                    R2
  3. out is idx[b..e]. The first ensures (exists b, e :: …) then needs no step: your b and e
     are its witnesses. Neither does the direction "r in out ==> lo <= t[r].key < hi".        R3
  4. The other direction: a row r of t with its key in [lo, hi) is in out. IndexOk's clause
     "every RowId appears" is used only where a term `r in idx` appears, and nothing mentions
     one. A forall statement over such rows r, whose body asserts that term:
       forall r | … ensures r in out { assert … ; }                                          R4
  Checkpoints. Without step 2: "upper bound below lower bound or above length of sequence" at
  idx[b..e]. Writing `assert b <= e;` in its place: "assertion might not hold" on it. Without
  step 4: "a postcondition could not be proved on this return path", related location the
  ensures `forall r :: r in out <==> …`. The forall statement with an empty body: "possible
  violation of postcondition of forall statement" at its `ensures r in out`. Calling
  LowerBound(t, idx, hi + 1) for e (an inclusive hi): the postcondition error on `<==>`.
*/

// BEGIN SPEC
datatype Row = Row(key: int, val: int)

ghost predicate IndexOk(t: seq<Row>, idx: seq<nat>) {
  && (forall i :: 0 <= i < |idx| ==> idx[i] < |t|)
  && (forall i, j :: 0 <= i < j < |idx| ==> idx[i] != idx[j])
  && (forall r :: 0 <= r < |t| ==> r in idx)
  && (forall i, j :: 0 <= i < j < |idx| ==> t[idx[i]].key <= t[idx[j]].key)
}

method LowerBound(t: seq<Row>, idx: seq<nat>, x: int) returns (b: nat)
  requires IndexOk(t, idx)
  ensures b <= |idx|
  ensures forall i :: 0 <= i < b ==> t[idx[i]].key < x
  ensures forall i :: b <= i < |idx| ==> t[idx[i]].key >= x
{
  var l, h := 0, |idx|;
  while l < h
    invariant 0 <= l <= h <= |idx|
    invariant forall i :: 0 <= i < l ==> t[idx[i]].key < x
    invariant forall i :: h <= i < |idx| ==> t[idx[i]].key >= x
  {
    var m := l + (h - l) / 2;
    if t[idx[m]].key < x { l := m + 1; } else { h := m; }
  }
  b := l;
}

method RangeScan(t: seq<Row>, idx: seq<nat>, lo: int, hi: int) returns (out: seq<nat>)
  requires IndexOk(t, idx) && lo <= hi
  ensures (exists b, e :: (0 <= b <= e <= |idx| && out == idx[b..e]
            && (forall i :: 0 <= i < b ==> t[idx[i]].key < lo)
            && (forall i :: e <= i < |idx| ==> t[idx[i]].key >= hi)))
  ensures forall r :: r in out <==> 0 <= r < |t| && lo <= t[r].key < hi
// END SPEC
{
  var b := LowerBound(t, idx, lo);
  var e := LowerBound(t, idx, hi);
  // WHY: the calls' ensures are foralls over positions; naming t[idx[e]] applies both at e.
  if e < b { assert t[idx[e]].key < lo; }
  out := idx[b..e];
  forall r | 0 <= r < |t| && lo <= t[r].key < hi
    ensures r in out
  {
    assert r in idx;
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Call LowerBound once per end of the range (R1); out is the slice between the two positions.
    Two facts the verifier does not find alone: b <= e, and that every row in range is in idx.
H2. Both are quantifier instantiations: a forall fact is used only at terms that appear. For
    b <= e the term is t[idx[e]], in the case e < b (R2, W1). For the coverage it is r in idx,
    inside a forall statement over the rows in range (R4).
H3. if e < b { assert t[idx[e]].key < lo; }
    forall r | 0 <= r < |t| && lo <= t[r].key < hi ensures r in out { assert r in idx; }
*/
