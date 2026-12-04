// M158 | Nested-loop join computes Join in nested-loop order | 12-18 min | datatypes, tuples, nested loops, lemma, induction, sequence append, extensionality, relational join, query processing
// GOAL
//   A relation (a table) is a seq<Row>, each Row(key, val) a join key and a payload. The equi-join
//   of R and S on key pairs every row r of R with every row s of S that has s.key == r.key, and
//   outputs the triple (r.key, r.val, s.val). Matches(r, S) is r's triples, in S order. Join(R, S)
//   is Matches(R[0], S), then Matches(R[1], S), and so on: the order of a nested-loop join, with
//   bag semantics, so duplicate rows give duplicate triples. Join is the join written as a list
//   comprehension, [(r.key, r.val, s.val) for r in R for s in S if r.key == s.key], as recursion
//   from the FRONT (the first row, then the rest); so is Matches. Write NLJoin(R, S), the
//   nested-loop join a database runs when no index helps: for each row of R, scan all of S. It
//   must return exactly Join(R, S): the same triples, the same multiplicities, the same order.
//   Matches and Join are ghost: code cannot call them.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · NLJoin
  1. out starts empty. Outer loop for i := 0 to |R|, with one invariant: out is the join of
     the rows of R already scanned with all of S:   out == Join(R[..i], S)                   W1
  2. Inner loop for j := 0 to |S|. It changes out, so its invariant must say what ALL of out
     is: the outer value, then R[i]'s matches in the part of S already scanned:
       out == Join(R[..i], S) + Matches(R[i], …)                                             R4
  3. Inner body: if S[j].key == R[i].key, append the triple (R[i].key, R[i].val, S[j].val).
     Before it: your Matches append lemma at S[..j] and S[j], plus the step that turns
     S[..j + 1] into S[..j] + [S[j]].                                                   R1, R2
  4. After the inner loop (still in the outer body): S[..|S|] is S (R3); your Join append
     lemma at R[..i] and R[i], plus the step that turns R[..i + 1] into R[..i] + [R[i]].  R2, R3
  5. After the outer loop: R[..|R|] is R.                                                     R3
  6. Two lemmas of your own, below NLJoin (outside the spec), each "one more element at the
     back" for a function that recurses from the front:
       Matches(r, S + [s]) is Matches(r, S), then r and s's triple if s.key == r.key
       Join(R + [r], S) is Join(R, S) + Matches(r, S)
     Dafny does the induction by itself; each needs one extensionality assert, under
     `if |S| > 0` (`if |R| > 0` for Join): unguarded, S[1..] is out of range when S is empty and
     Dafny says "lower bound out of range" on the assert.                                    R1
  No step is needed for regrouping: (A + B) + [t] and A + (B + [t]) are the same to Dafny, and
  so are (A + B) + C and A + (B + C).
  Checkpoints. Without the Matches lemma call, or without the S[..j + 1] step, or appending the
  triple in another order: "this invariant could not be proved to be maintained by the loop"
  on the inner invariant. Without the inner invariant, or without the Join lemma call, the
  R[..i + 1] step or the S[..|S|] step: that error on the outer invariant. Without the R[..|R|]
  step: "a postcondition could not be proved on this return path" on the ensures. An empty
  lemma body: that postcondition error at the lemma.
*/

// BEGIN SPEC
datatype Row = Row(key: int, val: int)

ghost function Matches(r: Row, S: seq<Row>): seq<(int, int, int)> {
  if |S| == 0 then []
  else (if S[0].key == r.key then [(r.key, r.val, S[0].val)] else []) + Matches(r, S[1..])
}

ghost function Join(R: seq<Row>, S: seq<Row>): seq<(int, int, int)> {
  if |R| == 0 then [] else Matches(R[0], S) + Join(R[1..], S)
}

method NLJoin(R: seq<Row>, S: seq<Row>) returns (out: seq<(int, int, int)>)
  ensures out == Join(R, S)
// END SPEC
{
  out := [];
  for i := 0 to |R|
    invariant out == Join(R[..i], S)
  {
    for j := 0 to |S|
      invariant out == Join(R[..i], S) + Matches(R[i], S[..j])
    {
      MatchesAppend(R[i], S[..j], S[j]);
      assert S[..j + 1] == S[..j] + [S[j]];
      if S[j].key == R[i].key {
        out := out + [(R[i].key, R[i].val, S[j].val)];
      }
    }
    // WHY: the lemmas speak of X + [x], the invariants of a prefix X[..k + 1] or X[..|X|];
    // Dafny matches them only after these extensionality asserts.
    assert S[..|S|] == S;
    JoinAppend(R[..i], S, R[i]);
    assert R[..i + 1] == R[..i] + [R[i]];
  }
  assert R[..|R|] == R;
}

lemma MatchesAppend(r: Row, S: seq<Row>, s: Row)
  ensures Matches(r, S + [s]) == Matches(r, S) + (if s.key == r.key then [(r.key, r.val, s.val)] else [])
{
  if |S| > 0 {
    assert (S + [s])[1..] == S[1..] + [s];
  }
}

lemma JoinAppend(R: seq<Row>, S: seq<Row>, r: Row)
  ensures Join(R + [r], S) == Join(R, S) + Matches(r, S)
{
  if |R| > 0 {
    assert (R + [r])[1..] == R[1..] + [r];
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Two loops, two invariants, two lemmas: one level each. The specs recurse from the front,
    while the loops grow out at the back, so each level needs an append lemma (R1) and a step
    that splits off the last element of a growing prefix (R2). W1 is the same shape on shelves.
H2. Outer invariant out == Join(R[..i], S). The inner loop changes out, so its invariant
    restates the outer part (R4). After each loop, the whole prefix is the whole sequence (R3).
H3. invariant out == Join(R[..i], S) + Matches(R[i], S[..j])
    lemma MatchesAppend(r: Row, S: seq<Row>, s: Row)
      ensures Matches(r, S + [s]) ==
              Matches(r, S) + (if s.key == r.key then [(r.key, r.val, s.val)] else [])
    (body: if |S| > 0 { assert (S + [s])[1..] == S[1..] + [s]; }; JoinAppend is the same shape)
*/
