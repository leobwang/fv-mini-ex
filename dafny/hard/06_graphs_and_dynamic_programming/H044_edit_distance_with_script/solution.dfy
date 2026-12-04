// H044 | Edit distance with an optimal script | 60-120 min | edit distance, edit scripts, datatype with match, optimality spec, induction on a script, array2, downto, nested loops, recursive method, traceback, forall statement, milestones [R25]
// GOAL
//   Integers only. An edit script ops: seq<Op> turns a: seq<int> into b: seq<int>, read left to
//   right, one op at a time: Keep copies a[0], which must equal b[0]; Sub(c) replaces a[0] by c,
//   which must be b[0]; Ins(c) inserts c, which must be b[0]; Del deletes a[0]. Edits(ops, a, b)
//   says the script turns all of a into all of b. Cost(ops) counts every op except Keep. Return
//   a script ops and its cost d with Edits(ops, a, b) and Cost(ops) == d, such that every script
//   ops' that turns a into b costs at least d: d is the edit distance of a and b, and ops is a
//   cheapest script. Edits and Cost are ghost: specs, invariants and asserts may use them, code
//   may not. s[i..] is the suffix of s from index i, and T[i, j] is the cell of a 2-D array T in
//   row i, column j. The milestones suggest a path: ED(a, b), a recursive edit distance; a lower
//   bound for every script (LowerBound); a table with T[i, j] == ED(a[i..], b[j..]), filled from
//   the far end (FillTable); and a traceback that reads a script off the table (Trace).
//   LowerBound carries {:induction false}: Dafny would otherwise try the induction by itself, so
//   its induction hypothesis is known only where the body calls it on a shorter script. The spec
//   cannot force the table: a recursive method that ignores it, in exponential time, also passes.
//
// GUIDE
//   Entries R1–R6 and W1–W3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · EditDistance
  1. Milestone ED: the edit distance of two sequences, by cases on their first elements. If a
     is empty, insert all of b; if b is empty, delete all of a. Otherwise the cheapest of three
     branches: Keep or Sub (cost 0 when a[0] == b[0], else 1) plus ED of both tails; Del plus
     ED(a[1..], b); Ins plus ED(a, b[1..]). Min3 is there for it. Dafny finds the termination
     measure by itself.
  2. Milestone LowerBound: induction on the script. When ops is nonempty, match on ops[0], and
     in each case call LowerBound once, on ops[1..] and the sequences that op leaves. The
     verifier unfolds Edits, Cost and ED one level by itself.                                R1
  3. Milestone FillTable: T has |a| + 1 rows and |b| + 1 columns (row |a| and column |b| are
     the empty suffixes). Two loops from the far end: for i := |a| + 1 downto 0, and inside it
     for j := |b| + 1 downto 0, so row i + 1 and cell T[i, j + 1] are ready when T[i, j] is
     computed. ED of a suffix unfolds to the next suffixes with no step.                     R2
       outer invariant: every row from i down to the last is right;
       inner invariants: the outer one again, for the rows below i (the inner loop writes T,
       so it forgets them otherwise), and row i is right from column j on.               R3, W1
     Body: compute v by ED's cases at (i, j), borders first (they read no cell), then
     T[i, j] := v.
  4. Milestone Trace: recursion from cell (i, j) toward (|a|, |b|). At a border, emit Ins or
     Del and recurse. Inside, pick a branch whose cost matches T[i, j], recurse on the cell
     it moves to, and put that branch's op in front of the returned script. Either index may
     move, so the recursion needs a decreases clause: what is left of a plus what is left
     of b.                                                                               R4, R5, W2
  5. EditDistance: FillTable, Trace from (0, 0) (a[0..] is a, no step), d := T[0, 0]. The
     optimality ensures quantifies over all scripts: a forall statement whose body calls
     LowerBound proves it.                                                                R6, W3
  Checkpoints. Without the forall statement: "a postcondition could not be proved on this
  return path" on the optimality ensures; with the statement but without the LowerBound call
  in its body: "possible violation of postcondition of forall statement". In LowerBound,
  without the call of any one case: "a postcondition could not be proved on this return path".
  In FillTable, without the inner copy of the outer invariant: "this invariant could not be
  proved to be maintained by the loop", twice, on the outer invariant and on the row
  invariant; without the row invariant: that error on the outer invariant only; without the
  outer invariant: the postcondition error on FillTable's table ensures, and "this loop
  invariant could not be proved on entry" on the inner copy; with |a| downto 0 for the outer
  loop (row |a| is never written): "this loop invariant could not be proved on entry" on the
  outer invariant. In Trace, without the decreases clause: "cannot prove termination; try
  supplying a decreases clause" at recursive calls (on the reference Trace, at two of the calls
  that advance i).
*/

// BEGIN SPEC
datatype Op = Keep | Sub(c: int) | Ins(c: int) | Del

ghost predicate Edits(ops: seq<Op>, a: seq<int>, b: seq<int>) {
  if |ops| == 0 then a == [] && b == []
  else match ops[0]
    case Keep => |a| > 0 && |b| > 0 && a[0] == b[0] && Edits(ops[1..], a[1..], b[1..])
    case Sub(c) => |a| > 0 && |b| > 0 && b[0] == c && Edits(ops[1..], a[1..], b[1..])
    case Ins(c) => |b| > 0 && b[0] == c && Edits(ops[1..], a, b[1..])
    case Del => |a| > 0 && Edits(ops[1..], a[1..], b)
}

ghost function Cost(ops: seq<Op>): nat {
  if |ops| == 0 then 0 else (if ops[0].Keep? then 0 else 1) + Cost(ops[1..])
}

method EditDistance(a: seq<int>, b: seq<int>) returns (d: nat, ops: seq<Op>)
  ensures Edits(ops, a, b) && Cost(ops) == d
  ensures forall ops' :: Edits(ops', a, b) ==> Cost(ops') >= d
// END SPEC
{
  var T := FillTable(a, b);
  ops := Trace(T, a, b, 0, 0);
  d := T[0, 0];
  // WHY: the ensures quantifies over every script; one LowerBound call per script, all at once.
  forall ops' | Edits(ops', a, b) ensures Cost(ops') >= d {
    LowerBound(ops', a, b);
  }
}

// A helper for ED (change or delete freely).
function Min3(x: nat, y: nat, z: nat): nat {
  if x <= y && x <= z then x else if y <= z then y else z
}

// MILESTONE (optional: change or delete)
// The edit distance of a and b, by the recurrence on their first elements.
ghost function ED(a: seq<int>, b: seq<int>): nat
{
  if |a| == 0 then |b|
  else if |b| == 0 then |a|
  else Min3((if a[0] == b[0] then 0 else 1) + ED(a[1..], b[1..]), 1 + ED(a[1..], b), 1 + ED(a, b[1..]))
}

// MILESTONE (optional: change or delete)
// No script costs less than ED.
lemma {:induction false} LowerBound(ops: seq<Op>, a: seq<int>, b: seq<int>)
  requires Edits(ops, a, b)
  ensures Cost(ops) >= ED(a, b)
  decreases |ops|
{
  if |ops| > 0 {
    match ops[0]
    case Keep =>
      LowerBound(ops[1..], a[1..], b[1..]);
    case Sub(c) =>
      LowerBound(ops[1..], a[1..], b[1..]);
    case Ins(c) =>
      LowerBound(ops[1..], a, b[1..]);
    case Del =>
      LowerBound(ops[1..], a[1..], b);
  }
}

// MILESTONE (optional: change or delete)
// The table of ED over all pairs of suffixes.
method FillTable(a: seq<int>, b: seq<int>) returns (T: array2<nat>)
  ensures T.Length0 == |a| + 1 && T.Length1 == |b| + 1
  ensures forall p, q :: 0 <= p <= |a| && 0 <= q <= |b| ==> T[p, q] == ED(a[p..], b[q..])
{
  T := new nat[|a| + 1, |b| + 1];
  for i := |a| + 1 downto 0
    invariant forall p, q :: i <= p <= |a| && 0 <= q <= |b| ==> T[p, q] == ED(a[p..], b[q..])
  {
    for j := |b| + 1 downto 0
      // WHY: the inner loop writes T, so the rows below i are forgotten unless restated.
      invariant forall p, q :: i < p <= |a| && 0 <= q <= |b| ==> T[p, q] == ED(a[p..], b[q..])
      invariant forall q :: j <= q <= |b| ==> T[i, q] == ED(a[i..], b[q..])
    {
      var v: nat;
      if i == |a| {
        v := |b| - j;
      } else if j == |b| {
        v := |a| - i;
      } else {
        v := Min3((if a[i] == b[j] then 0 else 1) + T[i + 1, j + 1], 1 + T[i + 1, j], 1 + T[i, j + 1]);
      }
      T[i, j] := v;
    }
  }
}

// MILESTONE (optional: change or delete)
// A cheapest script from the suffixes a[i..] and b[j..], read off the table.
method Trace(T: array2<nat>, a: seq<int>, b: seq<int>, i: nat, j: nat) returns (ops: seq<Op>)
  requires T.Length0 == |a| + 1 && T.Length1 == |b| + 1 && i <= |a| && j <= |b|
  requires forall p, q :: 0 <= p <= |a| && 0 <= q <= |b| ==> T[p, q] == ED(a[p..], b[q..])
  ensures Edits(ops, a[i..], b[j..]) && Cost(ops) == T[i, j]
  // WHY: either index may grow, so neither i nor j alone goes down; their distance to the end does.
  decreases (|a| - i) + (|b| - j)
{
  if i == |a| && j == |b| {
    ops := [];
  } else if i == |a| {
    var rest := Trace(T, a, b, i, j + 1);
    ops := [Ins(b[j])] + rest;
  } else if j == |b| {
    var rest := Trace(T, a, b, i + 1, j);
    ops := [Del] + rest;
  } else if T[i, j] == (if a[i] == b[j] then 0 else 1) + T[i + 1, j + 1] {
    var rest := Trace(T, a, b, i + 1, j + 1);
    ops := [if a[i] == b[j] then Keep else Sub(b[j])] + rest;
  } else if T[i, j] == 1 + T[i + 1, j] {
    var rest := Trace(T, a, b, i + 1, j);
    ops := [Del] + rest;
  } else {
    var rest := Trace(T, a, b, i, j + 1);
    ops := [Ins(b[j])] + rest;
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Four milestones, in order: a recursive ED (the three branches of the last edit on the first
    elements), LowerBound by induction on the script (R1, as for Gap), a table of ED over all
    suffix pairs filled from the far end (W1's shape, with ED's three branches), and a recursive
    traceback (W2's shape). The method itself is three lines plus a forall statement (W3).
H2. ED(a, b): |b| if a is empty, |a| if b is empty, else Min3 of the three branches. LowerBound:
    one recursive call per case of ops[0] (Keep and Sub drop both heads, Ins drops b's, Del a's).
    FillTable: invariants over p from i (outer), p > i plus row i from column j (inner), R3.
    Trace: decreases (|a| - i) + (|b| - j) (R4); the border cases first, then compare T[i, j]
    with each branch's cost read from the table (R5 prepends the op).
H3. ED, last case: Min3((if a[0] == b[0] then 0 else 1) + ED(a[1..], b[1..]),
                        1 + ED(a[1..], b), 1 + ED(a, b[1..]))
    LowerBound:  if |ops| > 0 { match ops[0] case Keep => LowerBound(ops[1..], a[1..], b[1..]); … }
    FillTable:   invariant forall p, q :: i <= p <= |a| && 0 <= q <= |b| ==> T[p, q] == ED(a[p..], b[q..])
      inner:     the same with i < p, plus
                 invariant forall q :: j <= q <= |b| ==> T[i, q] == ED(a[i..], b[q..])
    Trace, a middle case:  else if T[i, j] == 1 + T[i + 1, j] {
                             var rest := Trace(T, a, b, i + 1, j); ops := [Del] + rest; }
    EditDistance:  forall ops' | Edits(ops', a, b) ensures Cost(ops') >= d { LowerBound(ops', a, b); }
*/
