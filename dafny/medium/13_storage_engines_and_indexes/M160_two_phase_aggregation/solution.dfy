// M160 | Two-phase GROUP BY with AVG partials | 15-20 min | map comprehension over a key union, per-case ensures, induction on the right operand, map extensionality, existential witness, GROUP BY aggregation
// GOAL
//   SELECT key, AVG(val) ... GROUP BY key, run the way parallel engines run it (Spark, Presto,
//   Citus): every worker aggregates its own share of the rows into partials, and a coordinator
//   combines the partials. A row is Row(key, val). SumCount(t, g) is the pair (sum, count) of the
//   vals of the rows of t whose key is g; Groups(t) is the set of keys in t; Agg(t) maps each g in
//   Groups(t) to SumCount(t, g). AVG for g is sum / count; it is never divided here.
//   1. Write Combine(a, b), the coordinator's step: for every group in a or b, add the two
//      partials component by component; a group missing from one map counts as (0, 0). Its
//      ensures say this, one per case (in a only, in b only, in both). Write it first: callers
//      assume an ensures even before it is proved, and against a wrong body it proves anything,
//      so TwoPhase shows no error with an empty body until Combine is right.
//   2. Prove TwoPhase: aggregating x + y gives the same map as combining Agg(x) and Agg(y).
//   3. Prove AvgNotDecomposable: bare averages cannot be combined. SameAvg(p, q) says the pairs
//      p = (s, c) and q = (s', c') have the same average s/c = s'/c', compared without dividing
//      as s * c' == s' * c. AvgsHideTotal(x, y, x2, y2, g) says: for group g, x and x2 have the
//      same average, y and y2 have the same average, but x + y and x2 + y2 do not. A coordinator
//      that receives only the two averages gets the same input in both cases, so it is wrong in
//      one of them. Find x, y, x2, y2 and g.
//   SumCount, Groups and Agg are ghost: code cannot call them.
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each function and lemma below has a SKELETON: the order in which those entries are used.

/* SKELETON · Combine
  1. One map comprehension over the union of the two key sets:
       map g | g in a.Keys + b.Keys :: …                                                       R1
  2. The value at g: read each side with a default, the pair in a if g in a and (0, 0)
     otherwise, the same for b; then add sums to sums and counts to counts.                     R1
  The four ensures then need no step: the comprehension gives its keys and its value at each
  key, and the verifier does the case split.
  Checkpoints. Keys a.Keys only: "a postcondition could not be proved on this return path" on
  the first ensures (the keys). Reading a[g] without testing g in a: "element might not be in
  domain" at the comprehension, and that postcondition error on the third ensures (g in b only).
  Both are the only error in the file: with Combine wrong, the lemmas below verify.
*/

// BEGIN SPEC
datatype Row = Row(key: int, val: int)

ghost function SumCount(t: seq<Row>, g: int): (int, nat)
{
  if |t| == 0 then (0, 0)
  else
    var p := SumCount(t[..|t| - 1], g);
    if t[|t| - 1].key == g then (p.0 + t[|t| - 1].val, p.1 + 1) else p
}

ghost function Groups(t: seq<Row>): set<int> { set r | r in t :: r.key }

ghost function Agg(t: seq<Row>): map<int, (int, nat)>
{ map g | g in Groups(t) :: SumCount(t, g) }

function Combine(a: map<int, (int, nat)>, b: map<int, (int, nat)>): map<int, (int, nat)>
  ensures forall g :: g in Combine(a, b) <==> g in a || g in b
  ensures forall g :: g in a && g !in b ==> Combine(a, b)[g] == a[g]
  ensures forall g :: g !in a && g in b ==> Combine(a, b)[g] == b[g]
  ensures forall g :: g in a && g in b ==> Combine(a, b)[g] == (a[g].0 + b[g].0, a[g].1 + b[g].1)
// END SPEC
{
  map g | g in a.Keys + b.Keys ::
    var p := if g in a then a[g] else (0, 0);
    var q := if g in b then b[g] else (0, 0);
    (p.0 + q.0, p.1 + q.1)
}

lemma {:induction false} SumCountConcat(x: seq<Row>, y: seq<Row>, g: int)
  ensures SumCount(x + y, g).0 == SumCount(x, g).0 + SumCount(y, g).0
  ensures SumCount(x + y, g).1 == SumCount(x, g).1 + SumCount(y, g).1
{
  if |y| == 0 {
    assert x + y == x;
  } else {
    assert (x + y)[..|x + y| - 1] == x + y[..|y| - 1];
    SumCountConcat(x, y[..|y| - 1], g);
  }
}

lemma Absent(t: seq<Row>, g: int)
  requires g !in Groups(t)
  ensures SumCount(t, g) == (0, 0)
{
}

/* SKELETON · TwoPhase
  1. A helper lemma first, outside the spec regions: for one group g, the sum and the count of
     x + y are those of x plus those of y (one ensures per component). SumCount peels the LAST
     row, so induct on y, the right operand, with {:induction false} (R2's shape):            R2
       y empty:     the step x + y == x;
       y nonempty:  the step "x + y without its last row is x + y[..|y| - 1]", then the
                    helper on y[..|y| - 1].
  2. A second helper: g !in Groups(t) ==> SumCount(t, g) == (0, 0). Leave out
     {:induction false} and Dafny proves it with an empty body.                                R3
  3. TwoPhase itself needs no induction. Both sides have the keys Groups(x) + Groups(y): no step
     (Groups(x + y) is known to be that union, Combine's first ensures gives the other side).
     One forall statement over Groups(x + y) whose ensures is "the two sides agree at g"; in its
     body, helper 1 at g, then helper 2 for x if g !in Groups(x), and for y if g !in Groups(y):
     that side counts as (0, 0).                                                          R4, W1
  Checkpoints. In helper 1, without the step x + y == x: "a postcondition could not be proved
  on this return path" on both ensures, at the empty branch; without the slice step, or without
  the call: the same at the nonempty branch. Helper 2 with {:induction false} and an empty body:
  that error on its ensures. In TwoPhase, without the helper-2 calls (either one): "possible
  violation of postcondition of forall statement"; without the helper-1 call: the same. Without
  the whole forall statement, or with the forall but no ensures: "a postcondition could not be
  proved on this return path" on TwoPhase.
*/

// BEGIN SPEC
lemma TwoPhase(x: seq<Row>, y: seq<Row>)
  ensures Agg(x + y) == Combine(Agg(x), Agg(y))
// END SPEC
{
  forall g | g in Groups(x + y)
    ensures Agg(x + y)[g] == Combine(Agg(x), Agg(y))[g]
  {
    SumCountConcat(x, y, g);
    if g !in Groups(x) { Absent(x, g); }
    if g !in Groups(y) { Absent(y, g); }
  }
}

/* SKELETON · AvgNotDecomposable
  1. Choose the witness: one group, key 0, and x2 := x. y and y2 must have the same average but
     different counts, and x's average must differ from y's. If y and y2 have equal counts,
     their sums are equal too and the two totals agree; if x and y have the same average, so do
     both totals.                                                                               R5
  2. Call TwoPhase on each concatenation: it gives Agg(x + y2) in terms of Agg(x) and Agg(y2),
     which the verifier does not always work out by itself.                                     R5
  3. assert AvgsHideTotal(x, y, x, y2, 0); this names the witness of the exists.                R5
  Checkpoints. Without the assert: "a postcondition could not be proved on this return path" on
  the exists. With y := [Row(0, 2)] and y2 := [Row(0, 2), Row(0, 2)]: without the call
  TwoPhase(x, y2), "assertion might not hold" at the assert, with the related location the
  last conjunct of AvgsHideTotal (the !SameAvg line); without TwoPhase(x, y) alone, no error
  (the verifier works out the two-row x + y itself). Equal counts (y2 := y) or x with y's
  average (x := [Row(0, 2)]): that same assertion error.
*/

// BEGIN SPEC
ghost predicate SameAvg(p: (int, nat), q: (int, nat)) { p.0 * q.1 == q.0 * p.1 }

ghost predicate AvgsHideTotal(x: seq<Row>, y: seq<Row>, x2: seq<Row>, y2: seq<Row>, g: int)
{
  && g in Agg(x) && g in Agg(y) && g in Agg(x + y)
  && g in Agg(x2) && g in Agg(y2) && g in Agg(x2 + y2)
  && SameAvg(Agg(x)[g], Agg(x2)[g])
  && SameAvg(Agg(y)[g], Agg(y2)[g])
  && !SameAvg(Agg(x + y)[g], Agg(x2 + y2)[g])
}

lemma AvgNotDecomposable()
  ensures exists x, y, x2, y2, g :: AvgsHideTotal(x, y, x2, y2, g)
// END SPEC
{
  // WHY: y and y2 share the average 2 but not the count (1 and 2), and x's average 0 differs
  // from it. With equal counts, or equal averages for x and y, the totals agree.
  var x := [Row(0, 0)];
  var y := [Row(0, 2)];
  var y2 := [Row(0, 2), Row(0, 2)];
  TwoPhase(x, y);
  TwoPhase(x, y2);
  assert AvgsHideTotal(x, y, x, y2, 0);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Combine is one comprehension over a.Keys + b.Keys with (0, 0) for a missing side (R1).
    Everything else rests on one per-group fact, the sum and count of a concatenation, proved by
    induction on the right operand (R2).
H2. TwoPhase: a forall statement over the keys with a per-key ensures (R4), calling the
    concatenation helper and the absent-group helper (R3, W1). AvgNotDecomposable: a concrete
    witness, TwoPhase calls for the concatenations, and an assert of the predicate (R5).
H3. lemma {:induction false} SumCountConcat(x: seq<Row>, y: seq<Row>, g: int)
      ensures SumCount(x + y, g).0 == SumCount(x, g).0 + SumCount(y, g).0
      ensures SumCount(x + y, g).1 == SumCount(x, g).1 + SumCount(y, g).1
    lemma Absent(t: seq<Row>, g: int) requires g !in Groups(t) ensures SumCount(t, g) == (0, 0) { }
    Witness: x := [Row(0, 0)]; y := [Row(0, 2)]; y2 := [Row(0, 2), Row(0, 2)]; x2 := x
    (y and y2 both average 2; x + y averages 1, x + y2 averages 4/3)
*/
