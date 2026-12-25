// H059 | CYK parser | 45-90 min | CNF grammar, ghost predicate, array2 of sets, set comprehension, {:trigger}, :|, set equality, interval DP, milestones
// GOAL
//   A grammar g in Chomsky normal form (CNF) has the nonterminals 0, ..., g.n - 1, a start
//   symbol g.start and a list of rules g.rules of two kinds: Bin(A, B, C) is the rule A -> B C
//   (A may be replaced by B followed by C) and Term(A, c) is A -> c (A may be replaced by the
//   character c). WF(g): the start symbol and every nonterminal in a rule are below g.n.
//   Derives(g, A, w): the nonterminal A derives the nonempty word w. A one-letter word needs
//   the rule A -> w[0]; a longer word needs a rule A -> B C and a split point k, 1 <= k < |w|,
//   with B deriving w[..k] and C deriving w[k..]. Derives is a ghost predicate: its exists
//   ranges over all nats B and C, so code cannot run it.
//   Leaves(g, c) is the set of left sides of the rules A -> c. Combine(g, T, i, len) reads a
//   table T: array2<set<nat>>: the set of left sides A of the rules A -> B C such that, for
//   some split k with 1 <= k < len, B is in T[i, k] and C is in T[i + k, len - k].
//   Write Cyk, the Cocke-Younger-Kasami parser. It returns a table T with |w| rows and |w| + 1
//   columns that obeys the CYK recurrence: T[i, 1] == Leaves(g, w[i]), and every longer piece
//   w[i..i + len] (len >= 2) has T[i, len] == Combine(g, T, i, len). Its answer accepts is
//   g.start in T[0, |w|], and it must be true exactly when g.start derives w. The recurrence
//   is part of the spec, so the proof is about the table: show that T[i, len] is the set of
//   nonterminals that derive the piece w[i..i + len], filling T by increasing len.
//
// GUIDE
//   Entries R1–R5 and W1–W2: one per construct, each an experiment (toggle its step, see the
//   error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used. Each MILESTONE
//   has its own short SKELETON.

// BEGIN SPEC
datatype Rule = Bin(lhs: nat, l: nat, r: nat) | Term(lhs: nat, c: char)

datatype Grammar = Grammar(n: nat, start: nat, rules: seq<Rule>)

predicate WF(g: Grammar)
{
  g.start < g.n &&
  forall r :: r in g.rules ==> r.lhs < g.n && (r.Bin? ==> r.l < g.n && r.r < g.n)
}

ghost predicate Derives(g: Grammar, A: nat, w: seq<char>)
  decreases |w|
{
  if |w| == 1 then Term(A, w[0]) in g.rules
  else |w| >= 2 && exists k, B, C :: 1 <= k < |w| && Bin(A, B, C) in g.rules
                                     && Derives(g, B, w[..k]) && Derives(g, C, w[k..])
}
function Leaves(g: Grammar, c: char): set<nat>
{
  set r | r in g.rules && r.Term? && r.c == c :: r.lhs
}

function Combine(g: Grammar, T: array2<set<nat>>, i: nat, len: nat): set<nat>
  requires i + len <= T.Length0 && len < T.Length1
  reads T
{
  set r, k | r in g.rules && r.Bin? && 1 <= k < len && r.l in T[i, k] && r.r in T[i + k, len - k] :: r.lhs
}
// END SPEC

// MILESTONE (optional: change or delete; CellN uses Cell)
// The spec of one table cell: the nonterminals below g.n that derive the piece w[i..i + len].
/* SKELETON · Cell (milestone)
  1. A set comprehension over A: nat with the condition A < g.n && Derives(g, A, w[i..i + len]).
     The bound A < g.n makes the set finite (without it Dafny rejects the comprehension).     R1
  2. Give it the trigger Derives(g, A, w[i..i + len]) right after the bound variable: Dafny
     never picks a term with + in it (here i + len) as a trigger by itself.                    R1
  Checkpoint. Without the {:trigger}: "Warning: Could not find a trigger for this quantifier",
  on the comprehension; the checker treats it as an error.
*/
ghost function Cell(g: Grammar, w: seq<char>, i: nat, len: nat): set<nat>
  requires i + len <= |w|
{
  set A: nat {:trigger Derives(g, A, w[i..i + len])} | A < g.n && Derives(g, A, w[i..i + len])
}

// MILESTONE (optional: change or delete; CellN uses Filled)
// The table invariant: T has |w| rows and |w| + 1 columns, every piece shorter than len holds
// its Cell, and so does every piece of length exactly len that starts before i.
/* SKELETON · Filled (milestone)
  1. The dimensions first: the body is checked on its own, and reading T[j, l] needs
     j < T.Length0 and l < T.Length1.                                                          W2
  2. One forall over the pieces (j, l): j >= 0, l >= 1, j + l <= |w|, and "shorter than len,
     or of length len and starting before i" implies T[j, l] == Cell(g, w, j, l).             W2
  Checkpoints. Without step 1: "index 0 out of range" and "index 1 out of range" on the
  forall of step 2, and 7 more errors in the solution's CellN (Combine's requires, T's
  indices). Without 0 <= j (j is an int there): "index 0 out of range" on the forall, and 3
  invariant errors in Cyk. While Filled is still `true` (the stub): "function precondition
  could not be proved" twice on CellN's ensures (Combine's requires on T's size).
*/
ghost predicate Filled(g: Grammar, w: seq<char>, T: array2<set<nat>>, len: nat, i: nat)
  reads T
{
  T.Length0 == |w| && T.Length1 == |w| + 1 &&
  forall j, l :: 0 <= j && 1 <= l && j + l <= |w| && (l < len || (l == len && j < i)) ==> T[j, l] == Cell(g, w, j, l)
}

// MILESTONE (optional: change or delete)
// One cell is right: if every piece shorter than len is in the table, Combine gives Cell.
/* SKELETON · CellN (milestone)
  Two sets are equal when each is a subset of the other: two forall statements.              R5
  1. A in Cell(g, w, i, len) ==> A in Combine(g, T, i, len). Derives unfolds by itself (len >= 2):
     pick the split and the rule with  var k, B, C :| …;  (the exists of Derives, about
     w[i..i + len][..k] and w[i..i + len][k..]).                                                R2
     Turn those slices of a slice into w[i..i + k] and w[i + k..i + len]: one call of a lemma
     of your own with both equations as its ensures and an empty body (write it after CellN;
     Dafny ignores declaration order).                                                         R3
     Then B is in Cell(g, w, i, k), which Filled says is T[i, k]; the same for C. Assert both
     memberships: Bin(A, B, C) and k are then a witness of Combine's comprehension.            R4
  2. A in Combine(g, T, i, len) ==> A in Cell(g, w, i, len): var r, k :| … picks the rule and
     the split from Combine's comprehension; the same slice lemma call; Derives then holds
     with that witness, with no step.                                                      R2, R3
  Checkpoints. Without the slice lemma call in step 1: "assertion might not hold" on the
  membership assert. Without the membership assert: "possible violation of postcondition of
  forall statement" on the first forall. Without the call in step 2: the same, on the second
  forall. Asserting the two slice equations inline instead of the call also verifies here,
  but it is fragile (cheatsheet Traps): prefer the lemma.
*/
lemma CellN(g: Grammar, w: seq<char>, i: nat, len: nat, T: array2<set<nat>>)
  requires WF(g) && 2 <= len && i + len <= |w|
  requires Filled(g, w, T, len, 0)
  ensures Cell(g, w, i, len) == Combine(g, T, i, len)
{
  var s := w[i..i + len];
  forall A | A in Cell(g, w, i, len) ensures A in Combine(g, T, i, len) {
    var k, B, C :| 1 <= k < len && Bin(A, B, C) in g.rules && Derives(g, B, s[..k]) && Derives(g, C, s[k..]);
    Halves(w, i, k, len);
    assert B in T[i, k] && C in T[i + k, len - k];
  }
  forall A | A in Combine(g, T, i, len) ensures A in Cell(g, w, i, len) {
    var r, k :| r in g.rules && r.Bin? && 1 <= k < len && r.l in T[i, k] && r.r in T[i + k, len - k] && r.lhs == A;
    Halves(w, i, k, len);
  }
}

lemma Halves(w: seq<char>, i: nat, k: nat, len: nat)
  requires k <= len && i + len <= |w|
  ensures w[i..i + len][..k] == w[i..i + k] && w[i..i + len][k..] == w[i + k..i + len]
{
}

/* SKELETON · Cyk
  1. n := |w|; allocate T := new set<nat>[n, n + 1]. Only the cells T[i, len] with len >= 1
     and i + len <= n are used: T[i, len] will be Cell(g, w, i, len).
  2. Length 1 first: for i := 0 to n, T[i, 1] := Leaves(g, w[i]). Invariant:
     Filled(g, w, T, 1, i). Dafny proves that Leaves(g, w[i]) is Cell(g, w, i, 1) by itself.   W2
  3. Then by length, as in W2: for len := 2 to n + 1, inside it for i := 0 to n - len + 1,
     with the invariants Filled(g, w, T, len, 0) (outer) and Filled(g, w, T, len, i) (inner).
     At the end of the inner loop every piece of length len is in: that is Filled at len + 1,
     with no step.                                                                             W2
  4. In the inner body: CellN(g, w, i, len, T), then T[i, len] := Combine(g, T, i, len).
  5. After the loops the table is full (Filled at n + 1), but the recurrence ensures speaks of
     Combine on the final table, and Combine reads all of T, so what the loop's CellN calls
     said about it is lost at each later write: one forall statement over the pieces (i, len)
     with len >= 2,
     ensures T[i, len] == Combine(g, T, i, len), whose body calls CellN(g, w, i, len, T).
     The ensures about T[i, 1] needs no step.                                                  R5
  6. accepts := g.start in T[0, n]. Filled covers the piece (0, n), but that piece is
     w[0..n], not w: one extensionality step, as at the end of W2.                             W2
  Checkpoints. Without the assert of step 6: one error, "a postcondition could not be
  proved on this return path", on the ensures accepts <==> Derives(...). Without the forall
  statement of step 5: the same error, on the recurrence ensures (the one with Combine); with
  the forall statement but an empty body: "possible violation of postcondition of forall
  statement" on its ensures. Without the CellN call of step 4: one error, "this invariant could
  not be proved to be maintained by the loop", on the inner invariant (related location:
  Filled's forall). Without the inner invariant: that error on the outer invariant, and "a
  precondition for this call could not be proved" at the CellN call of step 4. Without the
  invariant of step 2: "this loop invariant could not be proved on entry", on the outer
  invariant of 3.
*/

// BEGIN SPEC
method Cyk(g: Grammar, w: seq<char>) returns (accepts: bool, T: array2<set<nat>>)
  requires WF(g) && |w| >= 1
  ensures T.Length0 == |w| && T.Length1 == |w| + 1
  ensures forall i :: 0 <= i < |w| ==> T[i, 1] == Leaves(g, w[i])
  ensures forall i, len :: 0 <= i && 2 <= len && i + len <= |w| ==> T[i, len] == Combine(g, T, i, len)
  ensures accepts == (g.start in T[0, |w|])
  ensures accepts <==> Derives(g, g.start, w)
// END SPEC
{
  var n := |w|;
  T := new set<nat>[n, n + 1];
  for i := 0 to n
    invariant Filled(g, w, T, 1, i)
  {
    T[i, 1] := Leaves(g, w[i]);
  }
  for len := 2 to n + 1
    invariant Filled(g, w, T, len, 0)
  {
    for i := 0 to n - len + 1
      invariant Filled(g, w, T, len, i)
    {
      CellN(g, w, i, len, T);
      T[i, len] := Combine(g, T, i, len);
    }
  }
  forall i, len | 0 <= i && 2 <= len && i + len <= n
    ensures T[i, len] == Combine(g, T, i, len)
  {
    CellN(g, w, i, len, T);
  }
  accepts := g.start in T[0, n];
  assert w[0..n] == w;  // WHY: Filled speaks of the piece w[0..n]; the ensures speaks of w
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Cell(g, w, i, len) is the ghost answer for one piece; the table holds it (W2's Ready is
    the same invariant for counts). CellN says that Combine on a table filled below len
    computes Cell: a set equality of the shape of W1 (R5), with Combine's comprehension read
    as in R4.
H2. Cell: set A: nat {:trigger Derives(...)} | A < g.n && Derives(g, A, w[i..i + len]) (R1).
    Filled: dimensions, then every piece (j, l) shorter than len, or of length len with j < i,
    holds Cell. Cyk: a length-1 loop, then len from 2 and i inside it; CellN before each
    write, and CellN again for every piece once the table is full. CellN: two forall
    statements (R5), each picking a witness with :| (R2), a slice lemma (R3), and in the
    first one the two memberships asserted (R4).
H3. Filled:   T.Length0 == |w| && T.Length1 == |w| + 1 && forall j, l :: 0 <= j && 1 <= l
                && j + l <= |w| && (l < len || (l == len && j < i)) ==> T[j, l] == Cell(g, w, j, l)
    CellN, first forall body:
      var k, B, C :| 1 <= k < len && Bin(A, B, C) in g.rules && Derives(g, B, s[..k]) && Derives(g, C, s[k..]);
      Halves(w, i, k, len); assert B in T[i, k] && C in T[i + k, len - k];
    (s is w[i..i + len]; Halves ensures w[i..i + len][..k] == w[i..i + k] and the [k..] one.)
    CellN, second forall body: var r, k :| (Combine's condition) && r.lhs == A; Halves(w, i, k, len);
    Cyk, after the loops:
      forall i, len | 0 <= i && 2 <= len && i + len <= n ensures T[i, len] == Combine(g, T, i, len)
      { CellN(g, w, i, len, T); }
*/
