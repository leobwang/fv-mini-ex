// M159 | Hash join: build on S, probe with R | 15-20 min | datatypes, tuples, maps, map with a default, for loops, remaining-work invariant, lemma, induction, ghost parameter, hash join, query processing
// GOAL
//   A relation (a table) is a seq<Row>, each Row(key, val) a join key and a payload. The equi-join
//   of R and S pairs every row r of R with every row s of S that has s.key == r.key and outputs
//   the triple (r.key, r.val, s.val). Matches(r, S) is r's triples in S order; Join(R, S) is
//   Matches(R[0], S), then Matches(R[1], S), and so on: nested-loop order, with duplicates kept.
//   Both are defined from the FRONT (the first row, then the rest), as in the nested-loop join.
//   A hash join runs in two phases. Build fills a hash table ht: map<int, seq<int>> from a key
//   to its bucket, the payloads of the S rows with that key in S order (PayloadsOf(S, k));
//   Get(ht, k) is ht[k], or [] for a key that is absent. Built(ht, S) says every key's bucket is
//   right. Probe goes through R: for each row r, in order, it outputs Emit(r, Get(ht, r.key)),
//   r paired with each payload of its bucket. The intended algorithm reads S once and R once,
//   but the spec checks only the results (Built, and Join), not the cost. Probe's S is a ghost
//   parameter, so its code cannot read S: it must use ht. Write Build and Probe so that Probe
//   returns exactly Join(R, S), and prove MatchesFromBucket (r's matches are Emit of r's bucket),
//   which Probe needs. MatchesFromBucket is marked {:induction false}: Dafny does not try the
//   induction by itself, so you write the recursive call. Matches, Join, PayloadsOf and Built are
//   ghost: code cannot call them.
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma and the methods below each have a SKELETON: the order in which those entries are used.

// BEGIN SPEC
datatype Row = Row(key: int, val: int)

ghost function Matches(r: Row, S: seq<Row>): seq<(int, int, int)> {
  if |S| == 0 then []
  else (if S[0].key == r.key then [(r.key, r.val, S[0].val)] else []) + Matches(r, S[1..])
}

ghost function Join(R: seq<Row>, S: seq<Row>): seq<(int, int, int)> {
  if |R| == 0 then [] else Matches(R[0], S) + Join(R[1..], S)
}

// the bucket of key k: the payloads of the rows of S with key k, in S order
ghost function PayloadsOf(S: seq<Row>, k: int): seq<int> {
  if |S| == 0 then []
  else (if S[0].key == k then [S[0].val] else []) + PayloadsOf(S[1..], k)
}

// a hash-table lookup where an absent key has the empty bucket
function Get(ht: map<int, seq<int>>, k: int): seq<int> {
  if k in ht then ht[k] else []
}

// the probe's output for one row r of R: r paired with each payload of its bucket, in order
function Emit(r: Row, ps: seq<int>): seq<(int, int, int)> {
  if |ps| == 0 then [] else [(r.key, r.val, ps[0])] + Emit(r, ps[1..])
}

ghost predicate Built(ht: map<int, seq<int>>, S: seq<Row>) {
  forall k :: Get(ht, k) == PayloadsOf(S, k)
}
// END SPEC

/* SKELETON · MatchesFromBucket
  1. Induction on S: if S is nonempty, call MatchesFromBucket on S[1..]. That is the induction
     hypothesis, for the rest of S. For S == [] both sides are [] with no step.               R1
  2. Split on whether the first row matches, S[0].key == r.key.
       It matches: no step. The bucket is [S[0].val] followed by the rest's bucket, and Emit
       of it unfolds by itself.
       It does not: the bucket of S is the rest's bucket, but only after `[] + …` is gone.
       Assert that the bucket of S equals the bucket of S[1..], so that Emit of one is Emit
       of the other.                                                                          R2, W1
  Checkpoints. Without the recursive call, or without the R2 step: one error, "a postcondition
  could not be proved on this return path", on the ensures.
*/

// BEGIN SPEC
lemma {:induction false} MatchesFromBucket(r: Row, S: seq<Row>)
  ensures Matches(r, S) == Emit(r, PayloadsOf(S, r.key))
// END SPEC
{
  if |S| > 0 {
    MatchesFromBucket(r, S[1..]);
    if S[0].key != r.key {
      assert PayloadsOf(S, r.key) == PayloadsOf(S[1..], r.key);
    }
  }
}

/* SKELETON · Build
  1. ht starts as map[]. One loop, for j := 0 to |S|.                                         R3
  2. In the body: append S[j].val at the END of S[j].key's bucket, using Get for the old
     bucket: ht := ht[S[j].key := …].                                                        R4
  3. One invariant, over every key k (a forall, like Built's): the bucket built so far,
     followed by the payloads the rows S[j..] still to read will add, is the whole bucket.
       forall k :: Get(ht, k) + … == PayloadsOf(S, k)                                         R3, W2
     PayloadsOf recurses from the front, so the invariant names what is LEFT (S[j..]), not what
     is done (S[..j]).
  4. No other step: at j = 0 the bucket so far is [], PayloadsOf(S[j..], k) unfolds by itself
     on a suffix, and after the loop S[|S|..] is empty, so the invariant is Built(ht, S).
  Checkpoints. Without the invariant: one error, "a postcondition could not be proved on this
  return path", on ensures Built(ht, S), related location the forall in Built. The prefix
  invariant Built(ht, S[..j]): "this invariant could not be proved to be maintained by the
  loop" on it, and the postcondition error. Putting the payload at the front of the bucket:
  "this invariant could not be proved to be maintained by the loop".
*/

// BEGIN SPEC
method Build(S: seq<Row>) returns (ht: map<int, seq<int>>)
  ensures Built(ht, S)
// END SPEC
{
  ht := map[];
  for j := 0 to |S|
    // WHY: PayloadsOf recurses from the front, so name what is left (S[j..]), not what is done
    // (S[..j]): the suffix unfolds by itself, the prefix would need an append lemma.
    invariant forall k :: Get(ht, k) + PayloadsOf(S[j..], k) == PayloadsOf(S, k)
  {
    ht := ht[S[j].key := Get(ht, S[j].key) + [S[j].val]];
  }
}

/* SKELETON · Probe
  1. out starts as []. One loop, for i := 0 to |R|.                                          R3
  2. One invariant, the same idea as Build's: out, followed by the join of the rows of R still
     to read, is the whole join.
       out + Join(…) == Join(R, S)                                                            R3
  3. In the body: call MatchesFromBucket at R[i] and S (a lemma call may use the ghost S),
     then append R[i]'s output, Emit of its bucket, to out.                                   R5
     Built (the requires) turns Get(ht, R[i].key) into PayloadsOf(S, R[i].key) with no step.
  Checkpoints. Without the lemma call: one error, "this invariant could not be proved to be
  maintained by the loop", on the invariant. The prefix invariant out == Join(R[..i], S): that
  error on it, and "a postcondition could not be proved on this return path" on the ensures.
  Writing out := Emit(…) + out: the invariant error. Putting S[0].key into out: rejected before
  verification, "ghost variables such as S are allowed only in specification contexts".
*/

// BEGIN SPEC
method Probe(R: seq<Row>, ghost S: seq<Row>, ht: map<int, seq<int>>) returns (out: seq<(int, int, int)>)
  requires Built(ht, S)
  ensures out == Join(R, S)
// END SPEC
{
  out := [];
  for i := 0 to |R|
    invariant out + Join(R[i..], S) == Join(R, S)
  {
    MatchesFromBucket(R[i], S);
    out := out + Emit(R[i], Get(ht, R[i].key));
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Build appends each payload of S to the end of its key's bucket; Probe emits each row's bucket
    (W2). Both functions recurse from the front, so both invariants say what is LEFT to read
    (R3). The lemma is an induction on S (W1).
H2. Build: a forall-over-keys invariant with Get (R4): bucket so far + PayloadsOf of the rest =
    the whole bucket. Probe: out + the join of the rest = the whole join, and a call to
    MatchesFromBucket at R[i] in the body (R5). Lemma: the recursive call (R1) and, when the
    first row does not match, an equation between two buckets (R2).
H3. invariant forall k :: Get(ht, k) + PayloadsOf(S[j..], k) == PayloadsOf(S, k)
    invariant out + Join(R[i..], S) == Join(R, S)
    if S[0].key != r.key { assert PayloadsOf(S, r.key) == PayloadsOf(S[1..], r.key); }
*/
