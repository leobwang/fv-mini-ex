// H094 | Grace hash join: partition, then join each partition | 40-60 min | datatypes, tuples, front-recursive filter, append lemma, forall statement, sequence of sequences, multiset, lemma, induction, extensionality, relational join, grace hash join, partitioning, query processing, milestones
// GOAL
//   A relation (a table) is a seq<Row>, each Row(key, val) a join key and a payload. As in the
//   nested-loop join, Matches(r, S) is the triples (r.key, r.val, s.val) for the rows s of S with
//   s.key == r.key, in S order, and Join(R, S) is Matches(R[0], S), then Matches(R[1], S), and so
//   on: nested-loop order, duplicates kept. Both are defined from the FRONT.
//   A grace hash join handles relations too big for memory in two phases. Phase 1 partitions
//   both inputs by a hash of the join key, P(k) = k % 4 (Dafny's % is never negative, so P(k) is
//   0, 1, 2 or 3 even for a negative key); a real system writes each partition to its own disk
//   file. Part(R, p) is the rows of R with P(key) == p, in R's order. Phase 2 joins partition p
//   of R with partition p of S, for p = 0, 1, 2, 3, each pair small enough to fit in memory; a
//   real system builds an in-memory hash table on one side, and here a nested loop takes its
//   place. Two matching rows have the same key, so the same P: no match crosses partitions.
//   The price is the order: the output comes partition by partition, so it equals Join(R, S)
//   only as a multiset (a bag: the same elements with the same counts, in any order).
//   multiset(s) is the bag of s's elements.
//   Write Partition (phase 1) and GraceJoin (both phases). NLJoin, the nested-loop join, is given
//   and verified: call it for each pair of partitions. GraceJoin's second ensures is the theorem
//   that partitioning is sound; the milestones build it. Matches, Join and Part are ghost: code
//   cannot call them. P is not ghost: code may call it.
//
// GUIDE
//   Entries R1–R6, W1–W2: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Partition, GraceJoin and each MILESTONE have a SKELETON: the order in which those entries
//   are used.

// BEGIN SPEC
datatype Row = Row(key: int, val: int)

ghost function Matches(r: Row, S: seq<Row>): seq<(int, int, int)> {
  if |S| == 0 then []
  else (if S[0].key == r.key then [(r.key, r.val, S[0].val)] else []) + Matches(r, S[1..])
}

ghost function Join(R: seq<Row>, S: seq<Row>): seq<(int, int, int)> {
  if |R| == 0 then [] else Matches(R[0], S) + Join(R[1..], S)
}

// the partition of a key: 0, 1, 2 or 3
function P(k: int): int { k % 4 }

// partition p of R: the rows whose key has P(key) == p, in R's order
ghost function Part(R: seq<Row>, p: int): seq<Row> {
  if |R| == 0 then [] else (if P(R[0].key) == p then [R[0]] else []) + Part(R[1..], p)
}
// END SPEC

// GIVEN: the nested-loop join (the solution of the nested-loop join problem), verified. Call it;
// you need not read or change it.
method NLJoin(R: seq<Row>, S: seq<Row>) returns (out: seq<(int, int, int)>)
  ensures out == Join(R, S)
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

// MILESTONE (optional: change or delete)
/* SKELETON · PartSnoc (milestone)
  One more row at the BACK of R, for Part, which recurses from the FRONT. Dafny does the
  induction on R by itself (the lemma at R[1..]); you supply the one step that lets that
  hypothesis apply: (R + [x])[1..] is R[1..] + [x].                                          R1
  Checkpoint. An empty body: "a postcondition could not be proved on this return path" on the
  ensures (the same error without the step).
*/
lemma PartSnoc(R: seq<Row>, x: Row, p: int)
  ensures Part(R + [x], p) == Part(R, p) + (if P(x.key) == p then [x] else [])
{
  if |R| > 0 {
    assert (R + [x])[1..] == R[1..] + [x];
  }
}

/* SKELETON · Partition
  1. parts starts as four empty partitions, [[], [], [], []]. One loop, for i := 0 to |R|.
  2. Two invariants:
       parts keeps its four entries:        |parts| == 4
       entry p is partition p of the rows already scanned, for every p in 0..3:
                                            forall p :: 0 <= p < 4 ==> parts[p] == …     W1
  3. In the body: the row goes to entry P(R[i].key), at the back; every other entry is
     unchanged. One update of a sequence of sequences.                                      R3
     Before it, two steps that move the invariant from R[..i] to R[..i + 1]: PartSnoc at
     R[..i] and R[i] for EVERY p in 0..3 (one forall statement), and the step that turns
     R[..i + 1] into R[..i] + [R[i]].                                                    R2, W1
  4. After the loop: R[..|R|] is R.                                                          W1
  Checkpoints. Without the forall statement, or without the R[..i + 1] step: "this invariant
  could not be proved to be maintained by the loop" on the forall invariant. Without the
  R[..|R|] step: "a postcondition could not be proved on this return path" on the second
  ensures. Without |parts| == 4: four errors, that postcondition error on |parts| == 4, the
  maintained error on the forall invariant, and "index out of range" at parts[p] in that
  invariant and at the update.
*/

// BEGIN SPEC
method Partition(R: seq<Row>) returns (parts: seq<seq<Row>>)
  ensures |parts| == 4
  ensures forall p :: 0 <= p < 4 ==> parts[p] == Part(R, p)
// END SPEC
{
  parts := [[], [], [], []];
  for i := 0 to |R|
    invariant |parts| == 4
    invariant forall p :: 0 <= p < 4 ==> parts[p] == Part(R[..i], p)
  {
    forall p | 0 <= p < 4 { PartSnoc(R[..i], R[i], p); }
    assert R[..i + 1] == R[..i] + [R[i]];
    var b := P(R[i].key);
    parts := parts[b := parts[b] + [R[i]]];
  }
  assert R[..|R|] == R;
}

// MILESTONE (optional: change or delete)
/* SKELETON · MatchesPart (milestone)
  The heart of the grace join: r's matches all lie in r's own partition, so scanning that
  partition finds them all. Dafny does the induction on S by itself. Split on whether S[0] is
  in r's partition, P(S[0].key) == P(r.key).
    It is: no step. Part(S, …) is [S[0]] followed by the rest's partition, and Matches of it
    unfolds by itself.
    It is not: then S[0].key != r.key too, so both sides drop S[0]. But Part(S, …) is
    [] + the rest's partition, and Matches does not see through the `[] +`: assert that
    the partition of S equals the partition of S[1..].                                       R4
  Checkpoint. An empty body, or no step in the second case: "a postcondition could not be
  proved on this return path" on the ensures.
*/
lemma MatchesPart(r: Row, S: seq<Row>)
  ensures Matches(r, S) == Matches(r, Part(S, P(r.key)))
{
  if |S| > 0 && P(S[0].key) != P(r.key) {
    // WHY: Part(S, k) unfolds to [] + Part(S[1..], k), and Matches does not see through the
    // `[] +` until this assert compares the two sequences.
    assert Part(S, P(r.key)) == Part(S[1..], P(r.key));
  }
}

// MILESTONE (optional: change or delete)
/* SKELETON · JoinPart (milestone)
  The rows of partition p of R need only partition p of S. Induction on R, done by Dafny.
  Split on whether R[0] is in partition p.
    It is: R[0]'s key has partition p, so MatchesPart at R[0] and S is exactly the fact
    needed for the first block of the join.
    It is not: the same `[] +` step as in MatchesPart, now for Part(R, p).                    R4
  Checkpoints. Without the MatchesPart call, or without the step: "a postcondition could not
  be proved on this return path" on the ensures.
*/
lemma JoinPart(R: seq<Row>, S: seq<Row>, p: int)
  ensures Join(Part(R, p), S) == Join(Part(R, p), Part(S, p))
{
  if |R| > 0 {
    if P(R[0].key) == p {
      MatchesPart(R[0], S);
    } else {
      assert Part(R, p) == Part(R[1..], p);
    }
  }
}

// MILESTONE (optional: change or delete)
/* SKELETON · BagSplit (milestone)
  Every triple of Join(R, S) comes from one row of R, and that row is in exactly one
  partition. Induction on R, done by Dafny. For R nonempty, Join(R, S) unfolds to
  Matches(R[0], S) + Join(R[1..], S); what is missing is the same unfolding for each of the
  four Join(Part(R, q), S): R[0]'s block where q is R[0]'s partition, nothing elsewhere.
  1. One forall statement over q in 0..3, with an ensures that says exactly that:
       Join(Part(R, q), S) == (if … then Matches(R[0], S) else []) + Join(Part(R[1..], q), S)
                                                                                         R5, W2
  2. Its body: the R4 step for Part(R, q) when R[0] is not in q. Nothing when it is.         R4
  No step for the multiset arithmetic: multiset(A + B) == multiset(A) + multiset(B) on a
  written A + B, and regrouping the sum, are known by themselves.                            R6
  Checkpoints. Without the forall statement: "a postcondition could not be proved on this
  return path" on the ensures. With the forall but without the step in its body:
  "Verification out of resource (BagSplit)".
*/
lemma BagSplit(R: seq<Row>, S: seq<Row>)
  ensures multiset(Join(R, S)) == multiset(Join(Part(R, 0), S)) + multiset(Join(Part(R, 1), S))
                                + multiset(Join(Part(R, 2), S)) + multiset(Join(Part(R, 3), S))
{
  if |R| > 0 {
    forall q | 0 <= q < 4
      ensures Join(Part(R, q), S)
              == (if P(R[0].key) == q then Matches(R[0], S) else []) + Join(Part(R[1..], q), S)
    {
      if P(R[0].key) != q {
        assert Part(R, q) == Part(R[1..], q);
      }
    }
  }
}

/* SKELETON · GraceJoin
  1. Phase 1: partition R and S with Partition.
  2. Phase 2: one NLJoin call per partition, p = 0, 1, 2, 3, on partition p of R and partition
     p of S, and out is the four results concatenated in order. The first ensures then needs
     no step: Partition's and NLJoin's ensures give it.
  3. The second ensures: JoinPart at (R, S, p) for every p in 0..3 (one forall statement),
     then BagSplit(R, S). The multiset arithmetic needs no step.                         R2, R6
  Checkpoints. Without the JoinPart calls, or without the BagSplit call: "a postcondition
  could not be proved on this return path" on the multiset ensures. out := NLJoin(R, S)
  (the plain nested-loop join): that error on the first ensures; its order differs.
*/

// BEGIN SPEC
method GraceJoin(R: seq<Row>, S: seq<Row>) returns (out: seq<(int, int, int)>)
  ensures out == Join(Part(R, 0), Part(S, 0)) + Join(Part(R, 1), Part(S, 1))
               + Join(Part(R, 2), Part(S, 2)) + Join(Part(R, 3), Part(S, 3))
  ensures multiset(out) == multiset(Join(R, S))
// END SPEC
{
  var rp := Partition(R);
  var sp := Partition(S);
  var o0 := NLJoin(rp[0], sp[0]);
  var o1 := NLJoin(rp[1], sp[1]);
  var o2 := NLJoin(rp[2], sp[2]);
  var o3 := NLJoin(rp[3], sp[3]);
  out := o0 + o1 + o2 + o3;
  forall p | 0 <= p < 4 { JoinPart(R, S, p); }
  BagSplit(R, S);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Two phases, as the ensures say. Partition is W1's locker loop with four entries (R1, R2,
    R3). GraceJoin's first ensures is four NLJoin calls on Partition's output and needs no
    step. The second ensures is the theorem: MatchesPart, then JoinPart, then BagSplit, each an
    induction Dafny does by itself, with the R4 step where the first row is dropped (W2).
H2. Partition: invariant |parts| == 4 and parts[p] == Part(R[..i], p) for every p in 0..3;
    in the body a forall statement calling PartSnoc at every p (R2) and the R[..i + 1] step.
    MatchesPart and JoinPart: if/else on the first row's partition; only the "not in it"
    branch needs the assert, and JoinPart's "in it" branch calls MatchesPart(R[0], S). BagSplit:
    the forall statement of W2, over q in 0..3. GraceJoin: forall p { JoinPart(R, S, p); }
    and BagSplit(R, S) after the four joins.
H3. invariant forall p :: 0 <= p < 4 ==> parts[p] == Part(R[..i], p)
      body: forall p | 0 <= p < 4 { PartSnoc(R[..i], R[i], p); }
            assert R[..i + 1] == R[..i] + [R[i]];
            parts := parts[P(R[i].key) := parts[P(R[i].key)] + [R[i]]];
    PartSnoc:    if |R| > 0 { assert (R + [x])[1..] == R[1..] + [x]; }
    MatchesPart: if |S| > 0 && P(S[0].key) != P(r.key) {
                   assert Part(S, P(r.key)) == Part(S[1..], P(r.key));
                 }
    BagSplit:    if |R| > 0 {
                   forall q | 0 <= q < 4
                     ensures Join(Part(R, q), S) == (if P(R[0].key) == q then Matches(R[0], S)
                                                    else []) + Join(Part(R[1..], q), S)
                   { if P(R[0].key) != q { assert Part(R, q) == Part(R[1..], q); } }
                 }
*/
