// H095 | Sort-merge join with duplicate keys | 50-80 min | datatypes, tuples, two-pointer loop, lexicographic decreases, ghost out-parameter, assert by, lemma, induction, {:induction false}, sequence concatenation, extensionality, relational join, sort-merge join, query processing, milestones
// GOAL
//   A relation (a table) is a seq<Row>, each Row(key, val) a join key and a payload. The equi-join
//   of R and S pairs every row r of R with every row s of S that has s.key == r.key and outputs
//   the triple (r.key, r.val, s.val). Matches(r, S) is r's triples, in S order. Join(R, S) is
//   Matches(R[0], S), then Matches(R[1], S), and so on: nested-loop order, with bag semantics
//   (duplicate rows give duplicate triples). Both are defined from the FRONT, as in M158.
//   SortedByKey(s): every key is <= every later key, so equal keys sit next to each other; either
//   side may hold many rows with one key. A key group of s is a slice s[lo..hi], lo < hi, whose
//   keys are all equal and which cannot be extended on either side: IsGroup(s, lo, hi). A
//   Block(rlo, rhi, slo, shi) names a group R[rlo..rhi] and a group S[slo..shi]; BlockOk says
//   both are key groups with the same key. Cross(R, S, b) is the join of those two groups (its
//   guard returns [] when b's bounds fall outside R or S, a case BlockOk rules out), and
//   Glue(R, S, bs) is the Cross of every block of bs, in order.
//   Write SortMergeJoin(R, S), the join a database runs when both inputs are sorted on the key:
//   two cursors i into R and j into S; skip the row with the smaller key; on equal keys find both
//   whole groups, emit their cross product, and move both cursors past them. It returns exactly
//   out == Join(R, S), plus a ghost list of the blocks it emitted: out is their Glue. The blocks
//   witness that Join(R, S) splits into whole matching key-group pairs, the fact that justifies
//   the merge. They are ghost, so they do not force how out is computed: no functional spec can
//   enforce the algorithm. Every spec function is ghost: code cannot call it. The milestone
//   GroupMatches carries {:induction false}: Dafny's automatic induction would prove it with an
//   empty body, so its recursive call is yours.
//
// GUIDE
//   Entries R1–R7 and W1–W2: one per construct, each an experiment (toggle its step, see the
//   error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · SortMergeJoin
  1. out and blocks start empty; two cursors i, j := 0, 0. One loop, while i < |R|. Some
     passes move only j, so the guessed measure |R| - i does not go down: give a decreases
     with one component per cursor.                                                       R4, W1
  2. Invariants, in words (the shapes are W1's and W2's):
       the bounds 0 <= i <= |R| and 0 <= j <= |S| (never inferred from the guard)
       every block so far is BlockOk:  the first ensures, unchanged                           W2
       out is the Glue of the blocks:  the second ensures, unchanged                          W2
       out is the join of the rows of R already passed with all of S:  out == Join(R[..i], S)
       the S frontier: every row of S before j has a key below R[i]'s, when i < |R|
         (shape: i < |R| ==> forall q :: 0 <= q < j ==> …)                                    W1
       the R frontier: every row of R before i has a key below S[j]'s, when j < |S|
         (it is what makes R[i] the START of its group, for IsGroup)
  3. The body has three branches.
     a. j == |S| or R[i].key < S[j].key: R[i] matches nothing (below j by the S frontier,
        from j on by sortedness). Prove the new Join value in one assert … by { … } (R6):
        your lemma NoMatch at R[i], JoinConcat at R[..i] and [R[i]], and the step that turns
        R[..i + 1] into R[..i] + [R[i]] (M158 R2). Then i := i + 1.                      R1, R6
     b. S[j].key < R[i].key: j := j + 1. No step: out does not change, and both frontiers
        follow from the branch test and SortedByKey (all pairs).
     c. Equal keys: ie := GroupEnd(R, i); je := GroupEnd(S, j);
        cross := NestedLoop(R[i..ie], S[j..je]). Prove out + cross == Join(R[..ie], S) in one
        assert … by { … }: GroupMatches at R[i..ie], S, j, je and the key; JoinConcat at
        R[..i] and R[i..ie]; and the step that turns R[..ie] into R[..i] + R[i..ie]. Then
        append cross to out and Block(i, ie, j, je) to blocks, and set i, j := ie, je.     R3, R6
        No step for the rest: the new block is BlockOk by GroupEnd's ensures and the two
        frontiers, Glue unfolds by itself on blocks + [b] (W2's probe), and the frontiers
        hold at ie and je by sortedness.
  4. After the loop: R[..|R|] is R (M158 R3).
  5. Milestones, after the body (each optional: change or delete it):
       GroupEnd: R5 on rows, starting at lo + 1.                                              R5
       NestedLoop: M158's NLJoin, with MatchesConcat and JoinConcat at a one-element list
         [x] in place of M158's append lemmas. As plain statements (M158's style) they need
         nothing more. Inside assert … by blocks, also state each one-element value once,
         after its block: Matches(A[i], [B[j]]) is the if-expression of one Matches step,
         and Join([A[i]], B) == Matches(A[i], B).                                             R7
       MatchesConcat, JoinConcat: the base-case step and the R1 step; Dafny supplies the
         induction.                                                                           R1
       GroupMatches: split S in three (R3), the two MatchesConcat calls, NoMatch on the two
         outer parts, and the recursive call on A[1..] (R2).                              R2, R3
       NoMatch (yours, write it next to GroupMatches): if no row of S has r's key, then
         Matches(r, S) == []. No step: Dafny's automatic induction proves it with an empty
         body. It is the "nothing matches" fact behind every skip.
  Checkpoints. Without the decreases: "cannot prove termination; try supplying a decreases
  clause for the loop", at the while. Without the R frontier: "this invariant could not be
  proved to be maintained by the loop", on the BlockOk invariant. Without the S frontier: that
  error too, plus "a precondition for this call could not be proved" at NoMatch (the requires
  about S[q].key != r.key) and at GroupMatches. Leaving out one step inside a by-block:
  "assertion might not hold", at that assert … by. Both branches' steps as plain statements,
  with no by-blocks: "Verification of 'SortMergeJoin' timed out after 30 seconds" (a wall-clock
  limit: on a slower machine or under other limits it can read "Verification out of resource"
  or just take long). Each branch alone as plain statements still verifies. Without
  step 4: "a postcondition could not be proved on this return path", on ensures out ==
  Join(R, S). GroupMatches without its recursive call: that postcondition error at the lemma.
  NestedLoop with its steps inside by-blocks but no one-element value after them: "this
  invariant could not be proved to be maintained by the loop", on m == Matches(A[i], B[..j])
  (inner) and on out == Join(A[..i], B) (outer); one missing value, one of the two errors.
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

ghost predicate SortedByKey(s: seq<Row>) {
  forall p, q :: 0 <= p < q < |s| ==> s[p].key <= s[q].key
}

ghost predicate IsGroup(s: seq<Row>, lo: int, hi: int) {
  0 <= lo < hi <= |s|
  && (forall p :: lo <= p < hi ==> s[p].key == s[lo].key)
  && (lo == 0 || s[lo - 1].key != s[lo].key)
  && (hi == |s| || s[hi].key != s[lo].key)
}

datatype Block = Block(rlo: nat, rhi: nat, slo: nat, shi: nat)

ghost predicate BlockOk(R: seq<Row>, S: seq<Row>, b: Block) {
  IsGroup(R, b.rlo, b.rhi) && IsGroup(S, b.slo, b.shi) && R[b.rlo].key == S[b.slo].key
}

ghost function Cross(R: seq<Row>, S: seq<Row>, b: Block): seq<(int, int, int)> {
  if b.rlo <= b.rhi <= |R| && b.slo <= b.shi <= |S| then Join(R[b.rlo..b.rhi], S[b.slo..b.shi]) else []
}

ghost function Glue(R: seq<Row>, S: seq<Row>, bs: seq<Block>): seq<(int, int, int)> {
  if |bs| == 0 then [] else Glue(R, S, bs[..|bs| - 1]) + Cross(R, S, bs[|bs| - 1])
}

method SortMergeJoin(R: seq<Row>, S: seq<Row>) returns (out: seq<(int, int, int)>, ghost blocks: seq<Block>)
  requires SortedByKey(R) && SortedByKey(S)
  ensures forall t :: 0 <= t < |blocks| ==> BlockOk(R, S, blocks[t])
  ensures out == Glue(R, S, blocks)
  ensures out == Join(R, S)
// END SPEC
{
  out, blocks := [], [];
  var i, j := 0, 0;
  while i < |R|
    invariant 0 <= i <= |R| && 0 <= j <= |S|
    invariant forall t :: 0 <= t < |blocks| ==> BlockOk(R, S, blocks[t])
    invariant out == Glue(R, S, blocks)
    invariant out == Join(R[..i], S)
    invariant i < |R| ==> forall q :: 0 <= q < j ==> S[q].key < R[i].key
    invariant j < |S| ==> forall p :: 0 <= p < i ==> R[p].key < S[j].key
    decreases |R| - i, |S| - j
  {
    if j == |S| || R[i].key < S[j].key {
      // WHY: each branch's lemma facts stay inside its `by` block. Written as plain statements
      // in both branches, they meet all the loop's quantifiers at once and the method times out.
      assert out == Join(R[..i + 1], S) by {
        NoMatch(R[i], S);
        JoinConcat(R[..i], [R[i]], S);
        assert R[..i + 1] == R[..i] + [R[i]];
      }
      i := i + 1;
    } else if S[j].key < R[i].key {
      j := j + 1;
    } else {
      var ie := GroupEnd(R, i);
      var je := GroupEnd(S, j);
      var cross := NestedLoop(R[i..ie], S[j..je]);
      assert out + cross == Join(R[..ie], S) by {
        GroupMatches(R[i..ie], S, j, je, R[i].key);
        JoinConcat(R[..i], R[i..ie], S);
        assert R[..ie] == R[..i] + R[i..ie];
      }
      out, blocks := out + cross, blocks + [Block(i, ie, j, je)];
      i, j := ie, je;
    }
  }
  assert R[..|R|] == R;
}

// MILESTONE (optional: change or delete)
// The end of the key group that starts at lo: the first position after lo whose key differs
// from s[lo]'s, or |s|.
method GroupEnd(s: seq<Row>, lo: int) returns (hi: int)
  requires 0 <= lo < |s|
  ensures lo < hi <= |s|
  ensures forall p :: lo <= p < hi ==> s[p].key == s[lo].key
  ensures hi == |s| || s[hi].key != s[lo].key
{
  hi := lo + 1;
  while hi < |s| && s[hi].key == s[lo].key
    invariant lo < hi <= |s|
    invariant forall p :: lo <= p < hi ==> s[p].key == s[lo].key
  {
    hi := hi + 1;
  }
}

// MILESTONE (optional: change or delete)
// M158's nested-loop join, used here on one pair of groups.
method NestedLoop(A: seq<Row>, B: seq<Row>) returns (out: seq<(int, int, int)>)
  ensures out == Join(A, B)
{
  out := [];
  for i := 0 to |A|
    invariant out == Join(A[..i], B)
  {
    var m := [];
    for j := 0 to |B|
      invariant m == Matches(A[i], B[..j])
    {
      assert Matches(A[i], B[..j + 1]) == Matches(A[i], B[..j]) + Matches(A[i], [B[j]]) by {
        MatchesConcat(A[i], B[..j], [B[j]]);
        assert B[..j + 1] == B[..j] + [B[j]];
      }
      assert Matches(A[i], [B[j]]) == (if B[j].key == A[i].key then [(A[i].key, A[i].val, B[j].val)] else []);
      if B[j].key == A[i].key {
        m := m + [(A[i].key, A[i].val, B[j].val)];
      }
    }
    assert B[..|B|] == B;
    assert Join(A[..i + 1], B) == Join(A[..i], B) + Join([A[i]], B) by {
      JoinConcat(A[..i], [A[i]], B);
      assert A[..i + 1] == A[..i] + [A[i]];
    }
    assert Join([A[i]], B) == Matches(A[i], B);
    out := out + m;
  }
  assert A[..|A|] == A;
}

// MILESTONE (optional: change or delete)
// Matches distributes over a split of S.
lemma MatchesConcat(r: Row, S1: seq<Row>, S2: seq<Row>)
  ensures Matches(r, S1 + S2) == Matches(r, S1) + Matches(r, S2)
{
  if |S1| == 0 {
    assert S1 + S2 == S2;
  } else {
    assert (S1 + S2)[1..] == S1[1..] + S2;
  }
}

// MILESTONE (optional: change or delete)
// Join distributes over a split of R.
lemma JoinConcat(R1: seq<Row>, R2: seq<Row>, S: seq<Row>)
  ensures Join(R1 + R2, S) == Join(R1, S) + Join(R2, S)
{
  if |R1| == 0 {
    assert R1 + R2 == R2;
  } else {
    assert (R1 + R2)[1..] == R1[1..] + R2;
  }
}

// MILESTONE (optional: change or delete)
// Rows of A all have key k, and no row of S outside S[lo..hi] has key k: only that slice of S
// contributes to the join.
lemma {:induction false} GroupMatches(A: seq<Row>, S: seq<Row>, lo: int, hi: int, k: int)
  requires 0 <= lo <= hi <= |S|
  requires forall p :: 0 <= p < |A| ==> A[p].key == k
  requires forall q :: 0 <= q < |S| && !(lo <= q < hi) ==> S[q].key != k
  ensures Join(A, S) == Join(A, S[lo..hi])
{
  if |A| > 0 {
    assert S == S[..lo] + S[lo..hi] + S[hi..];
    MatchesConcat(A[0], S[..lo] + S[lo..hi], S[hi..]);
    MatchesConcat(A[0], S[..lo], S[lo..hi]);
    NoMatch(A[0], S[..lo]);
    NoMatch(A[0], S[hi..]);
    GroupMatches(A[1..], S, lo, hi, k);
  }
}

lemma NoMatch(r: Row, S: seq<Row>)
  requires forall q :: 0 <= q < |S| ==> S[q].key != r.key
  ensures Matches(r, S) == []
{
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Each pass does one of three things: skip R[i] (it matches nothing), skip S[j] (it matches
    nothing still ahead in R), or emit one pair of whole groups. W1 is the walk with its
    frontier; W2 is the two descriptions of out, one through a ghost witness. The milestones are
    R5 (GroupEnd), M158 + R7 (NestedLoop), R1 (the concat lemmas) and R3 + R2 (GroupMatches).
H2. Invariants: the bounds, BlockOk for every block, out == Glue(R, S, blocks), out ==
    Join(R[..i], S), and two frontiers. Prove each branch's new Join value inside an
    assert … by { … } (R6). The decreases has one component per cursor (R4).
H3. invariant i < |R| ==> forall q :: 0 <= q < j ==> S[q].key < R[i].key
    invariant j < |S| ==> forall p :: 0 <= p < i ==> R[p].key < S[j].key
    decreases |R| - i, |S| - j
    skip R[i]: assert out == Join(R[..i + 1], S) by { NoMatch(R[i], S);
               JoinConcat(R[..i], [R[i]], S); assert R[..i + 1] == R[..i] + [R[i]]; }
    group:     assert out + cross == Join(R[..ie], S) by {
                 GroupMatches(R[i..ie], S, j, je, R[i].key); JoinConcat(R[..i], R[i..ie], S);
                 assert R[..ie] == R[..i] + R[i..ie]; }
    GroupMatches: if |A| > 0 { assert S == S[..lo] + S[lo..hi] + S[hi..];
      MatchesConcat(A[0], S[..lo] + S[lo..hi], S[hi..]); MatchesConcat(A[0], S[..lo], S[lo..hi]);
      NoMatch(A[0], S[..lo]); NoMatch(A[0], S[hi..]); GroupMatches(A[1..], S, lo, hi, k); }
*/
