// M152 | Hash index refines map<K, set<RowId>> | 15-20 min | set comprehensions, map comprehension, witness terms, forall statement, assign such that, loop invariants, refinement, hash index
// GOAL
//   A hash index on one column of a table. A RowId is a nat, a row's position in the table; an
//   entry (key, rid) says row rid has value key in the column. Several rows may share a key, so
//   the index stands for a map from keys to SETS of RowIds. The index has NB = 4 buckets b[0..3],
//   each a seq of entries, and P(k) = k % 4 is the bucket of key k (Dafny's % is never negative).
//   BucketsOk(b) says there are 4 buckets and every entry sits in the bucket of its key. The
//   abstraction: Entries(b) is the set of all entries, Keys(b) the keys that occur, Rids(b, k)
//   the rids paired with k, Abs(b) maps each key in Keys(b) to its Rids, and Get(m, k) is m[k],
//   or {} for a key not in m. Filter(s, k) lists the rids paired with k in s, in order.
//   Write Insert(b, k, rid): it returns b' with BucketsOk(b') and, for every key q,
//   Get(Abs(b'), q) == Get(Abs(b), q) plus rid when q == k. Write Lookup(b, bucket, k): it is
//   given the one bucket it may read, bucket == b[P(k)], and b as a ghost parameter (code cannot
//   read it), so it reads only bucket P(k). It returns Filter(bucket, k), and as a set that is
//   exactly Get(Abs(b), k): the rids of k in ALL buckets, which BucketsOk puts in bucket P(k).
//   BucketsOk, Entries, Keys, Rids, Abs, Get and Filter are ghost: code cannot call them; P can.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The methods below have SKELETONs: the order in which those entries are used.

// BEGIN SPEC
const NB: nat := 4

function P(k: int): nat { k % NB }

ghost predicate BucketsOk(b: seq<seq<(int, nat)>>) {
  && |b| == NB
  && forall i, j :: 0 <= i < |b| && 0 <= j < |b[i]| ==> P(b[i][j].0) == i
}

ghost function Entries(b: seq<seq<(int, nat)>>): set<(int, nat)> {
  set i, j | 0 <= i < |b| && 0 <= j < |b[i]| :: b[i][j]
}

ghost function Keys(b: seq<seq<(int, nat)>>): set<int> {
  set e | e in Entries(b) :: e.0
}

ghost function Rids(b: seq<seq<(int, nat)>>, k: int): set<nat> {
  set e | e in Entries(b) && e.0 == k :: e.1
}

ghost function Abs(b: seq<seq<(int, nat)>>): map<int, set<nat>> {
  map k | k in Keys(b) :: Rids(b, k)
}

ghost function Get(m: map<int, set<nat>>, k: int): set<nat> {
  if k in m then m[k] else {}
}

ghost function Filter(s: seq<(int, nat)>, k: int): seq<nat> {
  if |s| == 0 then []
  else Filter(s[..|s| - 1], k) + (if s[|s| - 1].0 == k then [s[|s| - 1].1] else [])
}
// END SPEC

/* SKELETON · Insert
  1. Append the entry (k, rid) to bucket P(k) with a sequence update of b: bucket P(k) becomes
     b[P(k)] + [(k, rid)], every other bucket stays. BucketsOk(b') then needs no step.
  2. The per-key ensures needs no step of its own once three facts about Entries are known:
       the new entry is in Entries(b'):  an assert that names its position in b'            R1
       every old entry is still there:   Entries(b) <= Entries(b'), by a forall statement
                                         over e in Entries(b) whose body picks e's position
                                         i, j with :| and names the same position in b'      R2
       nothing else is new:              Entries(b') <= Entries(b) + {(k, rid)} needs no step
  Checkpoints. Without the R1 step: "a postcondition could not be proved on this return path",
  related location the per-key ensures `forall q :: Get(Abs(b'), q) == …`. Asserting
  `(k, rid) in Entries(b')` instead of the R1 step: "assertion might not hold" on that assert.
  Without the assert inside the R2 forall: "possible violation of postcondition of forall
  statement" on the forall line. Appending to bucket 0 instead of P(k), with the R1 step left
  unchanged: four errors, the first the postcondition error on `ensures BucketsOk(b')` with "this
  proposition could not be proved" at the forall inside BucketsOk (the other three come from the
  R1 step naming bucket P(k), where the entry is not). If the R1 step names bucket 0 too, only
  the BucketsOk error is left.
*/

// BEGIN SPEC
method Insert(b: seq<seq<(int, nat)>>, k: int, rid: nat) returns (b': seq<seq<(int, nat)>>)
  requires BucketsOk(b)
  ensures BucketsOk(b')
  ensures forall q :: Get(Abs(b'), q) == Get(Abs(b), q) + (if q == k then {rid} else {})
// END SPEC
{
  b' := b[P(k) := b[P(k)] + [(k, rid)]];
  // WHY: Entries(b') knows a member only at a term b'[i][j] the proof mentions; this names the new one.
  assert b'[P(k)][|b[P(k)]|] == (k, rid);
  forall e | e in Entries(b) ensures e in Entries(b') {
    var i, j :| 0 <= i < |b| && 0 <= j < |b[i]| && b[i][j] == e;
    assert b'[i][j] == e;
  }
}

/* SKELETON · Lookup
  1. out := []; one loop, for i := 0 to |bucket|. When bucket[i].0 == k, append bucket[i].1
     to out. b is a ghost parameter: a loop over b's buckets that appends to out is rejected
     before verification ("assignment to non-ghost variable is not allowed in this context,
     because the statement is in a ghost context").
  2. Two invariants about the part already scanned, bucket[..i]:
       out is its Filter:                   out == Filter(bucket[..i], k)
       out holds exactly the rids paired with k in it:
                                            forall r :: r in out <==> …                    R4
  3. In the body, before anything else: the prefix step for bucket at i, so that
     Filter(bucket[..i + 1], k) unfolds one element.                                        R3
  4. After the loop: the prefix step that says bucket[..|bucket|] is bucket.               R3
     The set ensures then needs no step: BucketsOk puts every entry with key k in bucket
     P(k), and the R4 invariant says which rids those are.
  Checkpoints. Without the R3 step in the body: "this invariant could not be proved to be
  maintained by the loop" on the Filter invariant. Without the R3 step after the loop: "a
  postcondition could not be proved on this return path", related location
  `ensures out == Filter(bucket, k)`. Without the R4 invariant: the same error, related
  location the set ensures `(set r | r in out) == Get(Abs(b), k)`.
*/

// BEGIN SPEC
method Lookup(ghost b: seq<seq<(int, nat)>>, bucket: seq<(int, nat)>, k: int) returns (out: seq<nat>)
  requires BucketsOk(b)
  requires bucket == b[P(k)]
  ensures out == Filter(bucket, k)
  ensures (set r | r in out) == Get(Abs(b), k)
// END SPEC
{
  out := [];
  for i := 0 to |bucket|
    invariant out == Filter(bucket[..i], k)
    invariant forall r :: r in out <==> (k, r) in bucket[..i]
  {
    assert bucket[..i + 1][..i] == bucket[..i];
    if bucket[i].0 == k {
      out := out + [bucket[i].1];
    }
  }
  assert bucket[..|bucket|] == bucket;
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Insert appends (k, rid) to bucket P(k); the work is to show the verifier that Entries grew by
    exactly that entry (W1). Lookup is one scan of bucket P(k) that keeps out in step with the
    scanned prefix (W2).
H2. Insert: one assert naming the new entry's position (R1), and a forall statement for "every old
    entry is still there" that picks its position with :| (R2). Lookup: two invariants, Filter of
    the prefix and "r in out exactly when (k, r) is in the prefix" (R4), plus the prefix step in
    the body and after the loop (R3).
H3. assert b'[P(k)][|b[P(k)]|] == (k, rid);
    forall e | e in Entries(b) ensures e in Entries(b') {
      var i, j :| 0 <= i < |b| && 0 <= j < |b[i]| && b[i][j] == e;  assert b'[i][j] == e; }
    invariant forall r :: r in out <==> (k, r) in bucket[..i]   (step: assert bucket[..i + 1][..i] == bucket[..i];)
*/
