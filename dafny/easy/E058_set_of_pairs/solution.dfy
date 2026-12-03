// E058 | Inversion pairs | 1-2 min | set comprehension, two bound variables, tuple
// GOAL
//   An inversion of a sequence s is a pair of positions (i, j) with i < j whose elements are out
//   of order: s[i] > s[j]. Return the set of all inversions of s, as pairs (i, j) of type
//   (int, int), in one expression: a set comprehension with two bound variables.
//
// GUIDE
//   Entry R1 (the construct) and W1 (a combination): each an experiment (toggle its step, see
//   the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The function below has a SKELETON: the order in which those entries are used.

/* SKELETON · Inversions
  1. The body is one set comprehension with TWO bound variables, i and j, and the pair (i, j)
     after the :: as the element.                                                            R1
  2. Its range bounds both variables by the positions of s and keeps only the out-of-order
     pairs. Write the bounds BEFORE the comparison, so s[i] and s[j] are read only at positions
     already known to be in range, as in W1.                                                 W1
  Checkpoints. The stub {}: one error, "a postcondition could not be proved on this return
  path", on the ensures. The element written (j, i): the same error. The comparison before the
  bounds: two "index out of range" errors, one on s[i] and one on s[j]. One bound variable
  ranging over pairs, set p: (int, int) | …, or a range with no upper bound on j: the file does
  not resolve ("the result of a set comprehension must be finite, but Dafny's heuristics can't
  figure out how to produce a bounded set of values for …").
*/

// BEGIN SPEC
function Inversions(s: seq<int>): set<(int, int)>
  ensures forall i, j :: (i, j) in Inversions(s) <==> 0 <= i < j < |s| && s[i] > s[j]
// END SPEC
{
  set i, j | 0 <= i < j < |s| && s[i] > s[j] :: (i, j)
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The ensures already says which pairs belong to the set. A set comprehension can say the same
    thing directly, with one bound variable per component of the pair (R1).
H2. set i, j | range :: (i, j). The range bounds i and j by the positions of s and then compares
    s[i] with s[j], in that order (W1).
H3. set i, j | 0 <= i < j < |s| && … :: (i, j)
*/
