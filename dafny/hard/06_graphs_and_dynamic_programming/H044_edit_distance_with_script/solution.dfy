// H044 | Edit distance with an optimal script | 60-120 min | edit distance, edit scripts, datatype with match, optimality spec, induction on a script, array2, downto, nested loops, recursive method, traceback, forall statement, milestones [R25]
// GOAL
//   Edits(ops, a, b): the script ops (Keep, Sub(c), Ins(c), Del, each applied to the front) turns
//   a into b; Cost(ops) counts every op but Keep; ED(a, b) is the edit-distance recurrence. Prove
//   LowerBound (no script costs less than ED; {:induction false} turns off Dafny's automatic
//   induction, so the stub fails and the induction is your recursive calls), then return a
//   cheapest script and its cost d. s[i..] is the suffix of s from index i, and T[i, j] is the
//   cell of a 2-D array T in row i, column j.
//   REVIEW RULES (./check enforces neither; a solution that breaks one is wrong even when ./check
//   prints PASS): every lemma you add also carries {:induction false}, since a lemma without it
//   lets Dafny do LowerBound's induction for you; and EditDistance takes O(|a|·|b|) steps (the
//   table), so a method that recurses on ED's three branches, in exponential time, is out.
//
// GUIDE
//   Entries R1–R6 and W1–W3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma and the method below each have a SKELETON: the order in which those entries are used.

/* SKELETON · LowerBound
  1. Induction on the script. When ops is nonempty, match on ops[0]. In each case the verifier
     unfolds Edits, Cost and ED one level by itself.                                         R1
  2. In each case call LowerBound once, on ops[1..] and the sequences that op leaves: Keep and
     Sub drop both heads, Ins drops b's, Del drops a's. The empty script needs no call.      R1
  Checkpoints. Without the call of any one case: "a postcondition could not be proved on this
  return path" on the ensures, pointing at that case. Deleting the whole case line with its
  call instead: "missing case in match statement: Keep" (or that case's name) at the match.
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

function Min3(x: nat, y: nat, z: nat): nat {
  if x <= y && x <= z then x else if y <= z then y else z
}

// The cheapest of the three first moves: Keep or Sub (both heads), Del (a's head), Ins (b's head).
ghost function ED(a: seq<int>, b: seq<int>): nat {
  if |a| == 0 then |b|
  else if |b| == 0 then |a|
  else Min3((if a[0] == b[0] then 0 else 1) + ED(a[1..], b[1..]), 1 + ED(a[1..], b), 1 + ED(a, b[1..]))
}

lemma {:induction false} LowerBound(ops: seq<Op>, a: seq<int>, b: seq<int>)
  requires Edits(ops, a, b)
  ensures Cost(ops) >= ED(a, b)
  decreases |ops|
// END SPEC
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

/* SKELETON · EditDistance
  1. Milestone FillTable: T has |a| + 1 rows and |b| + 1 columns (row |a| and column |b| are
     the empty suffixes). Two loops from the far end: for i := |a| + 1 downto 0, and inside it
     for j := |b| + 1 downto 0, so row i + 1 and cell T[i, j + 1] are ready when T[i, j] is
     computed. ED of a suffix unfolds to the next suffixes with no step.                     R2
       outer invariant: every row from i down to the last is right;
       inner invariants: the outer one again, for the rows below i (the inner loop writes T,
       so it forgets them otherwise), and row i is right from column j on. When the inner
       loop ends (j = 0) these two give the outer invariant at i with no assert, and row
       i + 1 stays readable throughout (R3's probe).                                    R3, W1
     Body: compute v by ED's cases at (i, j), borders first (they read no cell), then
     T[i, j] := v.
  2. Milestone Trace: recursion from cell (i, j) toward (|a|, |b|). At a border, emit Ins or
     Del and recurse. Inside, pick a branch whose cost matches T[i, j], recurse on the cell
     it moves to, and put that branch's op in front of the returned script. Either index may
     move, so the recursion needs a decreases clause: what is left of a plus what is left
     of b.                                                                               R4, R5, W2
  3. EditDistance: FillTable, Trace from (0, 0) (a[0..] is a, no step), d := T[0, 0]. The
     optimality ensures quantifies over all scripts: a forall statement whose body calls
     LowerBound proves it.                                                                R6, W3
  Checkpoints. Without the forall statement: "a postcondition could not be proved on this
  return path" on the optimality ensures; with the statement but without the LowerBound call
  in its body: "possible violation of postcondition of forall statement". In FillTable, with
  the three invariants of step 1 written as foralls over the cells T[p, q] with i <= p <= |a|
  (outer) and i < p <= |a| (inner copy), and over T[i, q] with j <= q <= |b| (row): without
  the inner copy, "this invariant could not be proved to be maintained by the loop", twice, on
  the outer invariant and on the row invariant; without the row invariant, that error on the
  outer invariant only; without the outer invariant, the postcondition error on FillTable's
  table ensures and "this loop invariant could not be proved on entry" on the inner copy; with
  |a| downto 0 for the outer loop (row |a| is never written), "this loop invariant could not
  be proved on entry" on the outer invariant. In Trace, without the decreases clause:
  "cannot prove termination; try supplying a decreases clause" at recursive calls (on the
  reference Trace, at two of the calls that advance i).
*/

// BEGIN SPEC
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
H1. LowerBound is an induction on the script (R1). Then two milestones: a table of
    ED over all suffix pairs filled from the far end (W1's shape, with ED's three branches), and
    a recursive traceback (W2's shape). The method itself is three lines plus a forall
    statement (W3).
H2. LowerBound: one recursive call per case of ops[0] (Keep and Sub drop both heads, Ins drops
    b's, Del a's). FillTable: invariants over p from i (outer), p > i plus row i from column j
    (inner), R3. Trace: decreases (|a| - i) + (|b| - j) (R4); the border cases first, then
    compare T[i, j] with each branch's cost read from the table (R5 prepends the op).
H3. LowerBound:  if |ops| > 0 { match ops[0] case Keep => LowerBound(ops[1..], a[1..], b[1..]); … }
    FillTable:   invariant forall p, q :: i <= p <= |a| && 0 <= q <= |b| ==> T[p, q] == ED(a[p..], b[q..])
      inner:     the same with i < p, plus
                 invariant forall q :: j <= q <= |b| ==> T[i, q] == ED(a[i..], b[q..])
    Trace, a middle case:  else if T[i, j] == 1 + T[i + 1, j] {
                             var rest := Trace(T, a, b, i + 1, j); ops := [Del] + rest; }
    EditDistance:  forall ops' | Edits(ops', a, b) ensures Cost(ops') >= d { LowerBound(ops', a, b); }
*/
