// E005 | Sum of a range | 2-3 min | recursive function, decreases
// GOAL
//   Define SumRange(lo, hi) = lo + (lo+1) + ... + (hi-1) recursively (0 if lo >= hi).
//   Dafny must see that the recursion terminates: give a decreases clause.
//   Three frozen lemmas check the definition: SumRangeTests on four ranges, AddTop (a range with
//   one more number at the top has that number added to its sum) and EmptyRange on every range.
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The function below has a SKELETON: the order in which those entries are used.

/* SKELETON · SumRange
  1. The body is one `if … then … else …`. Base case 0 when the range is empty, and empty
     includes lo > hi (SumRange(5, 2) == 0). Otherwise lo plus a call on lo + 1.              R2
  2. Between the signature and the body (after END SPEC), a `decreases` clause: a measure that
     goes down when lo goes up and is positive in the else branch, the distance between the
     two bounds.                                                                              R1, W1
  Checkpoints. No clause: two errors at the call SumRange(lo + 1, hi), "cannot prove
  termination; try supplying a decreases clause" and "decreases expression at index 0 must be
  bounded below by 0" (the default measure is the tuple (lo, hi), compared left to right; index 0
  is its first component lo, an int that may be negative). Guard lo == hi instead of lo >= hi:
  "decreases expression must be bounded below by 0" at the call, and "a postcondition could not
  be proved on this return path" on SumRange(5, 2) == 0 in SumRangeTests and in EmptyRange.
  `decreases hi`: "decreases clause might not decrease" at the call.
*/

// BEGIN SPEC
function SumRange(lo: int, hi: int): int
// END SPEC
  decreases hi - lo
{
  if lo >= hi then 0 else lo + SumRange(lo + 1, hi)
}

// BEGIN SPEC
lemma SumRangeTests()
  ensures SumRange(0, 5) == 10 && SumRange(-3, 1) == -6
  ensures SumRange(4, 4) == 0 && SumRange(5, 2) == 0
{}

lemma AddTop(lo: int, hi: int)
  requires lo <= hi
  ensures SumRange(lo, hi + 1) == SumRange(lo, hi) + hi
  decreases hi - lo
{
  if lo < hi { AddTop(lo + 1, hi); }
}

lemma EmptyRange(lo: int, hi: int)
  requires lo >= hi
  ensures SumRange(lo, hi) == 0
{}
// END SPEC

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The default measure (lo, then hi) fails: lo goes up at the call (R1). What goes down instead,
    and is it at least 0 whenever the call is made (R2)?
H2. Measure the distance from lo up to hi, as R1 measures limit - x and W1 goal - pos. The guard
    must send every empty range, lo > hi included, to the base case (R2).
H3. decreases hi - lo   (base case: if lo >= hi then 0)
*/
