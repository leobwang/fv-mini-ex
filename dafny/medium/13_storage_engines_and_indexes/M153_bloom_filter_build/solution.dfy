// M153 | Bloom filter: exact bits, no false negatives | 15-20 min | array initializer, nested loops, exists in an invariant, accumulator loop, assign such that, witnesses, forall statement, seq comprehension, Bloom filter [R41]
// GOAL
//   A Bloom filter stores a set of keys as M = 16 bits and answers "might x be in the set?". It
//   uses k hash functions, k chosen when the filter is built, out of a family of K = 3: for i < K,
//   H(i, key) = (key * (2i + 1) + 5i) % 16 is the bit that hash i gives key (an int).
//   Hashed(keys, k, j): some hash i < k of some key in keys is bit j. Exact(bits, keys, k): bits
//   has 16 entries and bit j is true exactly when Hashed(keys, k, j), so every hashed bit is set
//   and no other bit is. MayContain(bits, x, k): all k bits of x are set.
//   The work is the exact build and the merge. Write Build(keys, k), a new array holding the exact
//   filter of keys, and Query(bits, x, k), which computes MayContain. k is a parameter, so both
//   need a loop over the hashes. Then prove Union: OR-ing two exact filters bit by bit gives the
//   exact filter of the joined key list keys1 + keys2, so filters built apart over two shards of
//   a key set can be merged. The OR is seq(M, j requires 0 <= j < M => a[j] || b[j]), the M bits
//   whose bit j is a[j] || b[j] (the requires keeps a[j] and b[j] in range).
//   The frozen lemma NoFalseNegatives (in an exact filter every key of keys queries true) follows
//   from Exact with no proof step, so it is stated, not a hole. A key not in keys may still find
//   its k bits set by other keys (a false positive), so Query's "true" means only "maybe".
//   Hashed, Exact and MayContain are ghost: code cannot call them.
//
// GUIDE
//   Entries R1–R7: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The methods and the lemma below each have a SKELETON: the order in which those entries are used.

// BEGIN SPEC
const M: nat := 16  // bits in the filter
const K: nat := 3   // hash functions in the family

function H(i: nat, key: int): nat
  requires i < K
{
  (key * (2 * i + 1) + 5 * i) % M
}

// some hash i < k of some key in keys is bit j
ghost predicate Hashed(keys: seq<int>, k: nat, j: int)
  requires k <= K
{
  exists n, i :: 0 <= n < |keys| && 0 <= i < k && H(i, keys[n]) == j
}

ghost predicate Exact(bits: seq<bool>, keys: seq<int>, k: nat)
  requires k <= K
{
  |bits| == M && forall j :: 0 <= j < M ==> (bits[j] <==> Hashed(keys, k, j))
}

ghost predicate MayContain(bits: seq<bool>, x: int, k: nat)
  requires |bits| == M && k <= K
{
  forall i :: 0 <= i < k ==> bits[H(i, x)]
}
// END SPEC

// BEGIN SPEC
lemma NoFalseNegatives(bits: seq<bool>, keys: seq<int>, k: nat, x: int)
  requires k <= K && Exact(bits, keys, k) && x in keys
  ensures MayContain(bits, x, k)
{
}
// END SPEC

/* SKELETON · Build
  1. Allocate bits with all M cells false: `new` with an initializer.                       R1
  2. Outer loop for n := 0 to |keys|. Invariant: bits is the exact filter of the keys done so
     far, forall j :: 0 <= j < M ==> (bits[j] <==> …) with Hashed(keys[..n], k, j) on the
     right. At n = |keys| it is the second ensures: keys[..|keys|] == keys needs no step.     W1
  3. Inner loop for i := 0 to k, writing bits[H(i, keys[n])] := true.                       R3
     Its invariant: the outer one, with one more way for bit j to be true: some hash i' < i of
     the current key keys[n] gives j (an exists over i', as in R2). It must restate the outer
     part: the inner loop writes bits, so everything the outer invariant said is forgotten.  R2, W1
  4. No step after the inner loop: the verifier gets from "keys[..n], plus all k hashes of
     keys[n]" to keys[..n + 1] by itself.
  Checkpoints. Plain `new bool[M]`: one error, "this loop invariant could not be proved on
  entry", on the outer invariant (the cells are unknown, not false). No inner invariant: "this
  invariant could not be proved to be maintained by the loop" on the outer invariant. An inner
  invariant that only restates the outer one: that error twice, on both invariants (after a
  write the outer formula is false until the key is done). Only the exists part: one error,
  the inner invariant "could not be proved on entry" (at i = 0 it says no bit is set).
*/

// BEGIN SPEC
method Build(keys: seq<int>, k: nat) returns (bits: array<bool>)
  requires k <= K
  ensures fresh(bits) && bits.Length == M
  ensures Exact(bits[..], keys, k)
// END SPEC
{
  bits := new bool[M](_ => false);
  for n := 0 to |keys|
    invariant forall j :: 0 <= j < M ==> (bits[j] <==> Hashed(keys[..n], k, j))
  {
    for i := 0 to k
      // WHY: the inner loop writes bits, so it must restate the outer invariant (plus the hashes
      // of keys[n] done so far); otherwise everything known about bits is forgotten.
      invariant forall j :: 0 <= j < M ==>
        (bits[j] <==> Hashed(keys[..n], k, j) || exists i' :: 0 <= i' < i && H(i', keys[n]) == j)
    {
      bits[H(i, keys[n])] := true;
    }
  }
}

/* SKELETON · Query
  1. MayContain is ghost, so compute it: maybe := true, then a loop for i := 0 to k that
     folds in bit H(i, x) with &&.                                                          R4
  2. Invariant: maybe tells whether the bits of the first i hashes are all set,
     maybe <==> forall i' :: 0 <= i' < i ==> …. At i = k it is the ensures; that
     bits[..][p] is bits[p] needs no step.                                                  R4
  Checkpoints. maybe := MayContain(bits[..], x, k); is rejected before verification: "a call to
  a ghost predicate is allowed only in specification contexts". No invariant: "a postcondition
  could not be proved on this return path", related location the ensures. The update
  maybe := bits[H(i, x)] (without maybe &&): "this invariant could not be proved to be
  maintained by the loop".
*/

// BEGIN SPEC
method Query(bits: array<bool>, x: int, k: nat) returns (maybe: bool)
  requires bits.Length == M && k <= K
  ensures maybe == MayContain(bits[..], x, k)
// END SPEC
{
  maybe := true;
  for i := 0 to k
    invariant maybe <==> forall i' :: 0 <= i' < i ==> bits[H(i', x)]
  {
    maybe := maybe && bits[H(i, x)];
  }
}

/* SKELETON · Union
  1. A forall statement over the bits: forall j | 0 <= j < M ensures (a[j] || b[j]) <==> … with
     Hashed(keys1 + keys2, k, j) on the right. Bit j of the seq(M, …) in the ensures is
     a[j] || b[j] with no step.                                                              R7
  2. From keys1 + keys2 back to a or b: no step. The verifier splits a position of
     keys1 + keys2 into one of keys1 or one of keys2 by itself.
  3. If a[j]: Exact(a, keys1, k) gives Hashed(keys1, k, j). Name its key position and hash
     with :|.                                                                                R5
     Then assert that hash at the same position of keys1 + keys2: the witness for
     Hashed(keys1 + keys2, k, j).                                                            R6, W2
  4. If b[j]: the same for keys2, but key n of keys2 sits at position |keys1| + n.           R6
  Checkpoints. Only the a[j] case: one error, "possible violation of postcondition of forall
  statement", on the forall statement's ensures. The b[j] case with the witness at position n
  instead of |keys1| + n: "assertion might not hold" on that assert. Either case without its
  assert: the forall statement's postcondition error again.
*/

// BEGIN SPEC
lemma Union(a: seq<bool>, b: seq<bool>, keys1: seq<int>, keys2: seq<int>, k: nat)
  requires k <= K && Exact(a, keys1, k) && Exact(b, keys2, k)
  ensures Exact(seq(M, j requires 0 <= j < M => a[j] || b[j]), keys1 + keys2, k)
// END SPEC
{
  forall j | 0 <= j < M
    ensures (a[j] || b[j]) <==> Hashed(keys1 + keys2, k, j)
  {
    if a[j] {
      var n, i :| 0 <= n < |keys1| && 0 <= i < k && H(i, keys1[n]) == j;
      assert H(i, (keys1 + keys2)[n]) == j;
    }
    if b[j] {
      var n, i :| 0 <= n < |keys2| && 0 <= i < k && H(i, keys2[n]) == j;
      assert H(i, (keys1 + keys2)[|keys1| + n]) == j;
    }
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Build: start from all-false bits (R1); each key sets its k bits in one inner pass (R3).
    Query: fold the k bits of x into maybe with && (R4). Union: a true bit of the merged filter
    comes from a key of keys1 or of keys2; name that key (R5) and show where it sits in
    keys1 + keys2 (R6).
H2. Build's outer invariant says bits is the exact filter of keys[..n]. The inner invariant adds
    "or some hash i' < i of keys[n] gives j" (R2) and restates the outer part (W1). Query's
    invariant is maybe <==> forall i' :: 0 <= i' < i ==> bits[H(i', x)] (R4). Union is a forall
    statement over j (R7) with two cases, if a[j] and if b[j], each a :| and one witness assert
    (W2). The direction from keys1 + keys2 back needs no step.
H3. invariant forall j :: 0 <= j < M ==>
      (bits[j] <==> Hashed(keys[..n], k, j) || exists i' :: 0 <= i' < i && H(i', keys[n]) == j)
    if b[j] { var n, i :| 0 <= n < |keys2| && 0 <= i < k && H(i, keys2[n]) == j;
              assert H(i, (keys1 + keys2)[|keys1| + n]) == j; }
*/
