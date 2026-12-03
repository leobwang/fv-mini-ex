// E023 | Generic replace | 2-3 min | generics, T(==), recursion on seq
// GOAL
//   Replace every occurrence of x in s by y, for any element type that supports ==.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The function below has a SKELETON: the order in which those entries are used.

/* SKELETON · Replace
  1. The empty case first: if |s| == 0 then [] else …                                        R2
  2. Otherwise the new head: compare s[0] with x (allowed because T has (==)). It is y when
     they are equal, and s[0] otherwise.                                                       R1
  3. Prepend the new head, as a one-element sequence [ … ], to the recursive call on the tail
     s[1..]. Nothing else to write: both ensures for s follow from the recursive call's ensures
     for s[1..], which the verifier knows (as in W1).                                         R2, R3
  Checkpoints. Without step 1: one error, "index out of range", on s[0]. Recursing on s instead
  of s[1..]: "cannot prove termination; try supplying a decreases clause". Prepending s[0]
  unchanged, or putting the new head after the recursive result instead of before it: "a
  postcondition could not be proved on this return path", on the second ensures (forall i …).
*/

// BEGIN SPEC
function Replace<T(==)>(s: seq<T>, x: T, y: T): seq<T>
  ensures |Replace(s, x, y)| == |s|
  ensures forall i :: 0 <= i < |s| ==> Replace(s, x, y)[i] == (if s[i] == x then y else s[i])
// END SPEC
{
  if |s| == 0 then [] else [if s[0] == x then y else s[0]] + Replace(s[1..], x, y)
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Recurse on the tail s[1..], with the empty case first (R2; W1 has the same shape).
H2. Empty in, empty out. Otherwise compare the head with x (R1), and prepend the fixed head, as a
    one-element sequence, to the recursive result on the tail. Both ensures then follow from the
    recursive call's ensures (R3): no proof to write.
H3. The non-empty case: [if s[0] == x then y else s[0]] + Replace(s[1..], x, y)
*/
