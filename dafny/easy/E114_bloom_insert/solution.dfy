// E114 | Bloom filter insert | 1-3 min | seq update s[i := v], chained updates, exact per-bit ensures
// GOAL
//   A Bloom filter answers "might key be in the set?" with a bit array. Here it is bits: seq<bool>
//   of M = 16 bits, with K = 3 hash functions: for i < K, H(i, key) = (key * (2i + 1) + 5i) % 16
//   is the position that hash i gives key (an int). Write Insert(bits, key), the filter after
//   adding key: the result r has true exactly at the positions true in bits and at the K hashed
//   positions, so no bit is cleared and no other bit is set.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The function below has a SKELETON: the order in which those entries are used.

/* SKELETON · Insert
  1. Start from bits and set one position to true per hash function: one sequence update
     s[p := true] for each of H(0, key), H(1, key), H(2, key), chained into one expression.     R1, R3
  2. No bounds check is needed: H ends in % 16, which Dafny knows lies in 0 .. 15 even for a
     negative key, and |bits| == 16 is required.                                                R2
  3. Nothing else. An update keeps the length (the first ensures), and the verifier checks the
     per-bit <==> of the second ensures by itself.                                              R4
  Checkpoints. The stub body `bits`: one error, "a postcondition could not be proved on this
  return path", with the second ensures as related location. Leaving out the update for
  H(2, key): the same error. Returning all true bits, seq(M, _ => true): the same error.
*/

// BEGIN SPEC
const M: nat := 16  // bits in the filter
const K: nat := 3   // hash functions

function H(i: nat, key: int): nat
  requires i < K
{
  (key * (2 * i + 1) + 5 * i) % M
}

function Insert(bits: seq<bool>, key: int): (r: seq<bool>)
  requires |bits| == M
  ensures |r| == M
  ensures forall j :: 0 <= j < M ==> (r[j] <==> bits[j] || j == H(0, key) || j == H(1, key) || j == H(2, key))
// END SPEC
{
  bits[H(0, key) := true][H(1, key) := true][H(2, key) := true]
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Insert sets K positions to true and touches nothing else. Setting one position is one
    sequence update (R1); several updates chain left to right (R3).
H2. Three updates on bits in a row, one per hash function, every one writing true (W1 with three
    slots instead of two). The positions are in range by themselves (R2).
H3. bits[H(0, key) := true][H(1, key) := true]… (one more update, for H(2, key))
*/
