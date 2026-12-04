// H030 | Hash table with chaining refines a map | 60-120 min | dynamic frames, ghost map, array of sequences, rehash, loop modifies, nested loop invariants
// GOAL
//   Implement a hash map from int keys to int values by separate chaining. buckets is an array
//   of buckets; a bucket is a sequence of entries, and an entry e is a pair (k, v) of a key
//   e.0 and a value e.1. The entry for key k lives in bucket Hash(k, n), where n is the number
//   of buckets and Hash(k, n) = k % n: for n > 0 that is always in 0 .. n - 1, even for a
//   negative k (Dafny's % is Euclidean: -7 % 3 == 2). Clients see only the ghost Contents, a
//   map<int, int> (the abstract state: key k has value Contents[k]), and the ghost Repr (the
//   footprint: the map object, its current array, and any old arrays Resize left in it).
//   Valid() is FROZEN and ties Contents to the buckets: read it first. NoDupKeys(b) says no
//   two entries of bucket b have the same key.
//   Implement the constructor (n empty buckets), Get, Put, Remove, and Resize, which moves
//   every entry into a NEW array with twice as many buckets (each entry to its new home
//   bucket). m[k := v] is the map m with key k set to v; m - {k} is m without the key k.
//
// GUIDE
//   Entries R1–R8: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each declaration with a hole below has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
function Hash(k: int, n: int): int
  requires n > 0
{
  k % n
}

ghost predicate NoDupKeys(b: seq<(int, int)>)
{
  forall i, j :: 0 <= i < j < |b| ==> b[i].0 != b[j].0
}

class HashMap {
  var buckets: array<seq<(int, int)>>
  ghost var Contents: map<int, int>
  ghost var Repr: set<object>

  ghost predicate Valid()
    reads this, Repr
    ensures Valid() ==> this in Repr
  {
    this in Repr && buckets in Repr && buckets.Length > 0 &&
    (forall h :: 0 <= h < buckets.Length ==> NoDupKeys(buckets[h])) &&
    (forall h, e :: 0 <= h < buckets.Length && e in buckets[h] ==>
       Hash(e.0, buckets.Length) == h && e.0 in Contents && Contents[e.0] == e.1) &&
    (forall k :: k in Contents ==> (k, Contents[k]) in buckets[Hash(k, buckets.Length)])
  }

  function NumBuckets(): nat
    reads this, Repr
    requires Valid()
  {
    buckets.Length
  }
// END SPEC

/* SKELETON · ? (the constructor: it has no name)
  Valid() is frozen. Every method requires it and must give it back, so know its parts by name
  (the checkpoints below use these names):
    footprint:     this and buckets are in Repr;
    nonempty:      buckets.Length > 0, so Hash(k, buckets.Length) is defined and is an index;
    no-dup:        no bucket holds two entries with the same key (NoDupKeys);
    soundness:     every entry e of bucket h belongs there (Hash(e.0, buckets.Length) == h)
                   and agrees with the map (e.0 in Contents and Contents[e.0] == e.1);
    completeness:  every key k of Contents has its entry (k, Contents[k]) in its home bucket,
                   buckets[Hash(k, buckets.Length)].
  1. Allocate buckets with n buckets that are known to be empty: give new an initializer.     R1
  2. Contents is the empty map, map[].                                                        R2
  3. The footprint: Repr holds this and buckets. Both are new, so fresh(Repr) holds.
  NumBuckets() is buckets.Length, so NumBuckets() == n needs nothing more.
  Checkpoints ("postcondition" is "a postcondition could not be proved on this return path",
  and "on X" names the Valid part the related location points to). Without the initializer
  (new seq<(int, int)>[n]): 2 errors, postconditions on no-dup and on soundness (the buckets
  may hold anything). Without step 2: 2 errors, a postcondition on completeness and one on
  Contents == map[]. Without step 3: 3 errors, postconditions on Valid's this in Repr and
  buckets in Repr, and on fresh(Repr).
*/

// BEGIN SPEC
  constructor (n: nat)
    requires n > 0
    ensures Valid() && fresh(Repr) && Contents == map[] && NumBuckets() == n
// END SPEC
  {
    buckets := new seq<(int, int)>[n](_ => []);
    Contents := map[];
    Repr := {this, buckets};
  }

/* SKELETON · Get
  1. b := the home bucket of k, buckets[Hash(k, buckets.Length)]. By nonempty, Hash is
     defined and lands in 0 .. buckets.Length - 1, so the index is in range.                  R3
  2. i := BucketFind(b, k) (milestone below).                                                 R4
  3. found is i < |b|; v is b[i].1 when found, and any value (say 0) otherwise.
  Derived facts, no assert needed: when found, b[i] is an entry of k's home bucket with key
  k, so soundness gives k in Contents and Contents[k] == b[i].1. When not found, no entry of
  b has key k; completeness says (k, Contents[k]) would be in b if k were a key, so it is not.
  Checkpoint. With a BucketFind that lacks its last ensures (i == |b| ==> …): 1 error,
  "a postcondition could not be proved on this return path" on found <==> k in Contents.
*/

// BEGIN SPEC
  method Get(k: int) returns (found: bool, v: int)
    requires Valid()
    ensures found <==> k in Contents
    ensures found ==> v == Contents[k]
// END SPEC
  {
    var b := buckets[Hash(k, buckets.Length)];
    var i := BucketFind(b, k);
    found := i < |b|;
    v := if found then b[i].1 else 0;
  }

/* SKELETON · Put
  1. h := the home bucket of k, Hash(k, buckets.Length).                                      R3
  2. ONE write to cell h: bucket h without its entry for k (BucketRemove, milestone below),
     then the new entry (k, v) at the end. Every other bucket keeps its entries.          R5, R6
  3. The ghost update: Contents := Contents[k := v].                                          R2
  Derived facts, no assert needed. The new bucket has no duplicate key: BucketRemove's
  result has none and has no entry with key k (its two ensures), and (k, v) is the only entry
  with key k. Every other bucket's entries hash elsewhere, so their keys are not k, and
  Contents[k := v] gives them their old values. Repr does not change, so
  fresh(Repr - old(Repr)) holds (the difference is empty).
  Checkpoints, 1 error each, "a postcondition could not be proved on this return path".
  Without step 3: on soundness. Appending (k, v) without BucketRemove: on no-dup. Without
  the appended (k, v): on completeness.
*/

// BEGIN SPEC
  method Put(k: int, v: int)
    requires Valid()
    modifies Repr
    ensures Valid() && fresh(Repr - old(Repr))
    ensures Contents == old(Contents)[k := v]
// END SPEC
  {
    var h := Hash(k, buckets.Length);
    buckets[h] := BucketRemove(buckets[h], k) + [(k, v)];
    Contents := Contents[k := v];
  }

/* SKELETON · Remove
  1. Bucket h := Hash(k, buckets.Length) becomes BucketRemove of itself (one write).  R3, R5, R6
  2. The ghost update: Contents := Contents - {k}.                                            R2
  Derived facts, no assert needed: BucketRemove keeps every entry with another key and its
  result has no duplicate key; k has no entry left anywhere (only bucket h could hold one).
  Checkpoints, 1 error each, "a postcondition could not be proved on this return path".
  Without step 2: on completeness. Without step 1: on soundness.
*/

// BEGIN SPEC
  method Remove(k: int)
    requires Valid()
    modifies Repr
    ensures Valid() && fresh(Repr - old(Repr))
    ensures Contents == old(Contents) - {k}
// END SPEC
  {
    var h := Hash(k, buckets.Length);
    buckets[h] := BucketRemove(buckets[h], k);
    Contents := Contents - {k};
  }

/* SKELETON · Resize
  Resize is the rehash. Let n := buckets.Length, the old number of buckets, and m := 2 * n.
  1. nb := a NEW array of m empty buckets. It is fresh: no other object is nb, and
     nb.Length == m stays known everywhere (an array's length never changes).                 R1
  2. An outer loop over the old buckets, for i := 0 to n, and in it an inner loop over the
     entries of b := buckets[i], for j := 0 to |b|. Give the OUTER loop the clause
     `modifies nb`: then neither loop writes this, so buckets, Contents, Repr and Valid()
     stay known in both loops with no invariant (Valid() reads this and Repr, and nb, being
     fresh, is not in Repr).                                                              R7, W3
  3. The body of the inner loop appends e := b[j] to nb's bucket Hash(e.0, m). No search
     is needed: e.0 has no entry in nb yet.                                                   R5
  4. The invariants say "nb is a valid table for the entries moved so far": three
     invariants per loop, the copies of Valid's no-dup, soundness and completeness parts for
     nb (with m for buckets.Length), restricted to the MOVED keys.                        W1, W2
       outer loop: a key k is moved when Hash(k, n) < i (its old bucket is done);
       inner loop: when Hash(k, n) < i, or its entry is among b[..j].
     Soundness also says every entry in nb is a moved one: that is how the verifier knows
     that e.0 has no entry in nb yet (it is in b at j, and NoDupKeys(b) keeps it out of
     b[..j]).
     At the end of the inner loop (j == |b|) every key with Hash(k, n) == i is moved, by
     completeness of the old table; at the end of the outer loop (i == n) every key is,
     since Hash(k, n) < n. No assert needed for either.
  5. Swap the new array in: buckets := nb, and nb joins the footprint. Contents does not
     change. nb is fresh, so fresh(Repr - old(Repr)) holds.                               R8, W3
  Checkpoints, each measured by deleting one piece from the solution ("postcondition" is
  "a postcondition could not be proved on this return path"):
    without `modifies nb`: 5 errors. "index out of range" at buckets[i] (the loops may
      have changed this.buckets), and "this invariant could not be proved to be maintained
      by the loop" on the outer soundness and completeness invariants and on the inner
      no-dup and soundness invariants.
    without the outer soundness invariant: 2 errors, a postcondition on Valid's soundness,
      and "this loop invariant could not be proved on entry" on the inner soundness one.
    without the outer completeness invariant: 2 errors, a postcondition on Valid's
      completeness, and "could not be proved on entry" on the inner completeness one.
    without the inner soundness invariant: 2 errors, "could not be proved to be maintained
      by the loop" on the outer soundness invariant and on the inner no-dup invariant.
    without the outer no-dup, the inner no-dup or the inner completeness invariant:
      "Verification out of resource" for Resize (no error points at the missing fact).
    Out of resource has a second cause: WRONG CODE with the right invariants. The outer loop
    `for i := 0 to n - 1`, or no loops at all, also runs out. Before comparing invariants,
    rerun with --isolate-assertions (cheatsheet Part 5): each invariant and ensures then gets
    its own budget, and both of those give a postcondition on completeness.
    without Repr's update in step 5: 1 error, a postcondition on Valid's buckets in Repr.
    without buckets := nb: 1 error, a postcondition on NumBuckets() == 2 * old(NumBuckets()).
*/

// BEGIN SPEC
  method Resize()
    requires Valid()
    modifies Repr
    ensures Valid() && fresh(Repr - old(Repr))
    ensures Contents == old(Contents) && NumBuckets() == 2 * old(NumBuckets())
// END SPEC
  {
    var n := buckets.Length;
    var m := 2 * n;
    var nb := new seq<(int, int)>[m](_ => []);
    for i := 0 to n
      modifies nb  // WHY: without it the loops may write this, and forget buckets and Valid()
      invariant forall h :: 0 <= h < m ==> NoDupKeys(nb[h])
      invariant forall h, e :: 0 <= h < m && e in nb[h] ==>
        Hash(e.0, m) == h && e.0 in Contents && Contents[e.0] == e.1 && Hash(e.0, n) < i
      invariant forall k :: k in Contents && Hash(k, n) < i ==>
        (k, Contents[k]) in nb[Hash(k, m)]
    {
      var b := buckets[i];
      for j := 0 to |b|
        invariant forall h :: 0 <= h < m ==> NoDupKeys(nb[h])
        invariant forall h, e :: 0 <= h < m && e in nb[h] ==>
          Hash(e.0, m) == h && e.0 in Contents && Contents[e.0] == e.1 &&
          (Hash(e.0, n) < i || e in b[..j])
        invariant forall k :: k in Contents && (Hash(k, n) < i || (k, Contents[k]) in b[..j]) ==>
          (k, Contents[k]) in nb[Hash(k, m)]
      {
        var e := b[j];
        var h := Hash(e.0, m);
        nb[h] := nb[h] + [e];
      }
    }
    buckets := nb;
    Repr := Repr + {nb};
  }
}

// BEGIN SPEC
method Client()
{
  var b := new HashMap(2);
  var s := new HashMap(3);
  b.Put(1, 10);
  s.Put(1, 7);
  b.Put(1, 11);
  s.Remove(1);
  b.Resize();
  var f, v := b.Get(1);
  assert f && v == 11;
  assert b.Valid() && b.Contents == map[1 := 11];
  assert s.Valid() && s.Contents == map[];
}
// END SPEC

// MILESTONE (optional: change or delete)
// The index of the entry with key k in bucket b, or |b| when b has none. Get uses it. A while
// loop whose guard is i < |b| && b[i].0 != k stops at the first entry with key k (R4).
// Checkpoint. Without the loop's invariant about b[..i]: 1 error, "a postcondition could not
// be proved on this return path" on the last ensures.
method BucketFind(b: seq<(int, int)>, k: int) returns (i: nat)
  ensures i <= |b|
  ensures i < |b| ==> b[i].0 == k
  ensures i == |b| ==> forall e :: e in b ==> e.0 != k
{
  i := 0;
  while i < |b| && b[i].0 != k
    invariant i <= |b|
    invariant forall e :: e in b[..i] ==> e.0 != k
  {
    i := i + 1;
  }
}

// MILESTONE (optional: change or delete)
// Bucket b without its entry for k, if it has one. Put and Remove use it. Write it as a
// recursive function on b[0] and b[1..]. The first ensures is also what proves the second:
// at the recursive call it says which entries the shorter result can hold (R6).
// Checkpoint. Without the first ensures: 6 errors. The second ensures fails in BucketRemove
// itself, and Put (on no-dup, soundness and completeness) and Remove (on soundness and
// completeness) fail their postconditions.
function BucketRemove(b: seq<(int, int)>, k: int): seq<(int, int)>
  ensures forall e :: e in BucketRemove(b, k) <==> e in b && e.0 != k
  ensures NoDupKeys(b) ==> NoDupKeys(BucketRemove(b, k))
{
  if |b| == 0 then []
  else if b[0].0 == k then BucketRemove(b[1..], k)
  else [b[0]] + BucketRemove(b[1..], k)
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The constructor, Get, Put and Remove are a few lines each once the two milestones exist:
    R1 for the empty buckets, R3 for the home bucket, R4 for BucketFind, R5 for the one-bucket
    writes, R6 for BucketRemove, R2 for the ghost map updates. Resize is the exercise: a fresh
    array (R1), a loop that writes only it (R7), nested-loop invariants for the moved part
    (W1, W2), and the swap (R8, a review of M044).
H2. Put writes bucket h := BucketRemove(buckets[h], k) + [(k, v)]. Remove writes
    BucketRemove(buckets[h], k). Resize's invariants are Valid's last three parts for nb,
    "moved" meaning Hash(k, n) < i (outer loop) or Hash(k, n) < i || (k, Contents[k]) in
    b[..j] (inner loop), and soundness adds "and e is moved". BucketFind's invariant: no entry
    of b[..i] has key k.
H3. Resize, with n := buckets.Length, m := 2 * n and nb := new seq<(int, int)>[m](_ => []):
      for i := 0 to n
        modifies nb
        invariant forall h :: 0 <= h < m ==> NoDupKeys(nb[h])
        invariant forall h, e :: 0 <= h < m && e in nb[h] ==>
          Hash(e.0, m) == h && e.0 in Contents && Contents[e.0] == e.1 && Hash(e.0, n) < i
        invariant forall k :: k in Contents && Hash(k, n) < i ==>
          (k, Contents[k]) in nb[Hash(k, m)]
    The inner loop (for j := 0 to |b|) has the same three, with Hash(e.0, n) < i || e in b[..j]
    and Hash(k, n) < i || (k, Contents[k]) in b[..j]. After the loops: buckets := nb;
    Repr := Repr + {nb};
*/
