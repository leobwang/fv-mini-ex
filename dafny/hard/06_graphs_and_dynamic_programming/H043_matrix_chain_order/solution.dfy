// H043 | Matrix-chain order | 40-75 min | interval DP, array2, length-indexed invariant, downto loop, mutual recursion, induction upward, forall statement, milestones
// GOAL
//   d lists the shapes of a matrix chain: matrix t is d[t] x d[t + 1]. Cost(d, i, j), for i < j,
//   is the classic matrix-chain recurrence for the piece of matrices i, ..., j - 1: 0 for one
//   matrix, otherwise Best(d, i, j, i + 1), where Best(d, i, j, k0) is the minimum over the last
//   splits k0 <= k < j of Cost(d, i, k) + Cost(d, k, j) + d[i] * d[k] * d[j] (the last term
//   multiplies the d[i] x d[k] result by the d[k] x d[j] one). BestLe: Best(d, i, j, k0) is at
//   most the cost of every split k >= k0. It carries {:induction false}, which turns off Dafny's
//   automatic induction (it would prove BestLe by itself), so the recursive call is yours.
//   ChainCost returns c = Cost(d, 0, |d| - 1), which is also at most the cost of every last split
//   k of the whole chain, by filling a 2-D table T (T[p, q] = Cost(d, p, q) for p < q) in
//   O(|d|^3) time. REVIEW RULE: ./check cannot see running time, and a compiled copy of the ghost
//   Cost and Best (exponential) also verifies (cheatsheet Traps); that is not a solution.
//
// GUIDE
//   Entries R1–R4 and W1: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma and the method below each have a SKELETON: the order in which those entries are
//   used. Each MILESTONE has its own short SKELETON.

// BEGIN SPEC
function Min(x: nat, y: nat): nat { if x <= y then x else y }

ghost function Cost(d: seq<nat>, i: nat, j: nat): nat
  requires i < j < |d|
  decreases j - i, j - i
{
  if j == i + 1 then 0 else Best(d, i, j, i + 1)
}

ghost function Best(d: seq<nat>, i: nat, j: nat, k0: nat): nat
  requires i < k0 < j < |d|
  decreases j - i, j - k0
{
  var c := Cost(d, i, k0) + Cost(d, k0, j) + d[i] * d[k0] * d[j];
  if k0 == j - 1 then c else Min(c, Best(d, i, j, k0 + 1))
}
// END SPEC

// MILESTONE (optional: change or delete)
// The table invariant of ChainCost, as one predicate: T has |d| rows and |d| columns, every
// piece (p, q) shorter than len holds its Cost, and so does every piece of length exactly len
// that starts before i.
/* SKELETON · Done (milestone)
  1. The dimensions first: T.Length0 == |d| && T.Length1 == |d|. The predicate's body is
     checked on its own, and reading T[p, q] needs p < T.Length0 and q < T.Length1.
  2. Then one forall over the pieces 0 <= p < q < |d|: "shorter than len, or of length len and
     starting before i" implies T[p, q] == Cost(d, p, q). Bind both ends p and q; do not
     write T[p, p + len] (R2: a shifted index gets no trigger).                                R2
  Checkpoints. With Done still `true`: ChainCost fails with "a precondition for this call could
  not be proved" at the BestOf call, "a postcondition could not be proved on this return path"
  on its first ensures, and "possible violation of postcondition of forall statement" on the
  forall of its step 6 (c is not known to be Cost, so CostLe's fact about Cost does not reach
  c). Without step 1: "index 0 out of range" and "index 1 out of range", on
  the forall of step 2.
*/
ghost predicate Done(d: seq<nat>, T: array2<nat>, len: nat, i: nat)
  reads T
{
  T.Length0 == |d| && T.Length1 == |d| &&
  forall p, q :: 0 <= p < q < |d| && (q - p < len || (q - p == len && p < i)) ==> T[p, q] == Cost(d, p, q)
}

// MILESTONE (optional: change or delete)
// One cell: given every shorter piece inside (i, j) in the table, compute Cost(d, i, j).
/* SKELETON · BestOf (milestone)
  1. A single matrix (j == i + 1) costs 0: return it.                                         R1
  2. Otherwise start v at the last split, k = j - 1: v is then Best(d, i, j, j - 1), the end
     of Best's recursion.                                                                     R1
  3. Run k downward with for k := j - 1 downto i + 1. Invariant: v is Best from k on. In the
     body k has already moved down, so v is Best from k + 1: one more split, combined with Min,
     makes it Best from k.                                                                R3, W1
  4. After the loop v is Best from i + 1, which is Cost(d, i, j) with no step (R1).            R1
  Checkpoints. Without the invariant: "a postcondition could not be proved on this return
  path" on the ensures. Without step 1: "lower bound must not exceed upper bound" at the for
  loop (for one matrix, j - 1 < i + 1). Running k upward instead (for k := i + 1 to j - 1,
  same start and invariant): "this loop invariant could not be proved on entry" and "this
  invariant could not be proved to be maintained by the loop", both on the invariant.
*/
method BestOf(d: seq<nat>, T: array2<nat>, i: nat, j: nat) returns (v: nat)
  requires i < j < |d| && T.Length0 == |d| && T.Length1 == |d|
  requires forall k :: i < k < j ==> T[i, k] == Cost(d, i, k) && T[k, j] == Cost(d, k, j)
  ensures v == Cost(d, i, j)
{
  if j == i + 1 { return 0; }
  v := T[i, j - 1] + T[j - 1, j] + d[i] * d[j - 1] * d[j];
  for k := j - 1 downto i + 1
    invariant v == Best(d, i, j, k)  // WHY: in the body k is already one lower, so v is Best(.., k + 1)
  {
    v := Min(T[i, k] + T[k, j] + d[i] * d[k] * d[j], v);
  }
}

/* SKELETON · BestLe
  1. The decreases clause is given: the recursion moves k0 up toward k, so k - k0 shrinks.    R4
  2. When k0 < k, call BestLe at k0 + 1: that is Best's own recursive argument. When k0 == k
     the split k is the first one Best looks at, and Min does the rest.                       R4
  Checkpoint. Without the call: "a postcondition could not be proved on this return path" on
  the ensures.
*/

// BEGIN SPEC
lemma {:induction false} BestLe(d: seq<nat>, i: nat, j: nat, k0: nat, k: nat)
  requires i < k0 <= k < j < |d|
  ensures Best(d, i, j, k0) <= Cost(d, i, k) + Cost(d, k, j) + d[i] * d[k] * d[j]
  decreases k - k0
// END SPEC
{
  if k0 < k {
    BestLe(d, i, j, k0 + 1, k);
  }
}

// MILESTONE (optional: change or delete)
// What the recurrence means: no split k of the piece (i, j) is cheaper than Cost(d, i, j).
// ChainCost's second ensures is this fact for the whole chain.
/* SKELETON · CostLe (milestone)
  1. Cost(d, i, j) unfolds to Best(d, i, j, i + 1) by itself (R1): one call of the spec lemma
     BestLe from the first split.                                                         R1, R4
  Checkpoint. Empty body: "a postcondition could not be proved on this return path".
*/
lemma CostLe(d: seq<nat>, i: nat, k: nat, j: nat)
  requires i < k < j < |d|
  ensures Cost(d, i, j) <= Cost(d, i, k) + Cost(d, k, j) + d[i] * d[k] * d[j]
{
  BestLe(d, i, j, i + 1, k);
}

/* SKELETON · ChainCost
  1. n := |d|; allocate T with n rows and n columns. Only the cells T[p, q] with p < q are
     used: T[p, q] will hold Cost(d, p, q).
  2. Fill the table by LENGTH, not row by row: T[i, j] reads T[i, k] (same row, to its left)
     and T[k, j] (rows below), and both pieces are shorter. Outer loop for len := 1 to n,
     inner loop for i := 0 to n - len over the pieces (i, i + len).                            R2
  3. Invariants: the milestone Done. The outer loop keeps Done(d, T, len, 0); the inner loop
     keeps Done(d, T, len, i), which already contains every shorter piece, so it needs no
     second copy of the outer invariant. At the end of the inner loop (i = n - len) every
     piece of length len is in, and that is Done(d, T, len + 1, 0) with no step (R2's second
     probe shows the same move on two separate invariants).                                    R2
  4. In the inner body: v := BestOf(d, T, i, i + len), then T[i, i + len] := v. Every split
     piece is shorter than len, so Done gives BestOf's requires with no step (R2). The call
     keeps every cell of T: BestOf has no modifies clause, and a call forgets only the objects
     in the callee's modifies (ANNOTATION_EFFECTS.md, "a method call").                 R2, W1
  5. After the loops, Done(d, T, n, 0) covers (0, n - 1): c := T[0, n - 1].                   R2
  6. The second ensures: a forall statement (E024) over 0 < k < n - 1, with that ensures at k,
     whose body is one call of the milestone CostLe at (0, k, n - 1).                         R4
  Milestones: Done (step 3), BestOf (step 4), CostLe (step 6).
  Checkpoints. Without step 6: "a postcondition could not be proved on this return path" on
  the second ensures. Without the inner invariant: "this invariant could not be proved to be
  maintained by the loop" on the outer invariant, and "a precondition for this call could not
  be proved" at the BestOf call. Without the outer invariant: "a postcondition could not be
  proved on this return path" on the first ensures, "this loop invariant could not be proved on
  entry" on the inner invariant, and "possible violation of postcondition of forall statement"
  on step 6's forall (it needs c == Cost(d, 0, n - 1)). Rows from the top instead, as in H042 (for i := 0 to n, then
  for j := i + 1 to n; invariants: every row above i is filled, and row i left of j): "a
  precondition for this call could not be proved" at the BestOf call, since a piece (k, j)
  with k > i lies in a row that is not filled yet.
*/

// BEGIN SPEC
method ChainCost(d: seq<nat>) returns (c: nat)
  requires |d| >= 2
  ensures c == Cost(d, 0, |d| - 1)
  ensures forall k :: 0 < k < |d| - 1 ==> c <= Cost(d, 0, k) + Cost(d, k, |d| - 1) + d[0] * d[k] * d[|d| - 1]
// END SPEC
{
  var n := |d|;
  var T := new nat[n, n];
  for len := 1 to n
    invariant Done(d, T, len, 0)
  {
    for i := 0 to n - len
      invariant Done(d, T, len, i)  // WHY: it contains every shorter piece too, so the outer facts survive
    {
      var v := BestOf(d, T, i, i + len);
      T[i, i + len] := v;
    }
  }
  c := T[0, n - 1];
  forall k | 0 < k < n - 1
    ensures c <= Cost(d, 0, k) + Cost(d, k, n - 1) + d[0] * d[k] * d[n - 1]
  {
    CostLe(d, 0, k, n - 1);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Fill T by the length of the piece (R2): every split of (i, j) makes two shorter pieces. For
    one cell, follow Best's recursion backward with a downward loop (R3, W1 is the same loop
    for a sum). BestLe is an induction on k0 toward k (R4); ChainCost's second ensures is
    CostLe at every k.
H2. Done(d, T, len, i): T is |d| x |d|, and T[p, q] == Cost(d, p, q) for every piece shorter
    than len and every piece of length len starting before i. Outer invariant at i = 0, inner
    at i. BestOf: start v at Best(d, i, j, j - 1) and keep v == Best(d, i, j, k) while k runs
    down to i + 1. BestLe: recurse at k0 + 1 while k0 < k; CostLe: one BestLe call.
H3. Done:  T.Length0 == |d| && T.Length1 == |d| && forall p, q :: 0 <= p < q < |d| &&
             (q - p < len || (q - p == len && p < i)) ==> T[p, q] == Cost(d, p, q)
    BestOf's loop:  for k := j - 1 downto i + 1  invariant v == Best(d, i, j, k)
    After c := T[0, n - 1]:  forall k | 0 < k < n - 1 ensures … { CostLe(d, 0, k, n - 1); }
*/
