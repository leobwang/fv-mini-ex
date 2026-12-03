// E055 | Kleene conjunction | 1-2 min | datatype, match on a pair, wildcard patterns
// GOAL
//   Tri is a three-valued truth value: F (false), U (unknown), T (true). And3(a, b) is Kleene's
//   conjunction: F when either side is F, T when both are T, U otherwise. Implement And3 with one
//   match on the pair (a, b), using wildcard patterns `_`.
//
// GUIDE
//   Entry R1 (the one new construct) and W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The function below has a SKELETON: the order in which those entries are used.

/* SKELETON · And3
  1. One match on the pair: match (a, b), cases tried from the top; the first that fits wins.   R1
  2. The F cases first: a is F (any b), then b is F (any a). Each needs one wildcard `_`.         R1
  3. Then both T.                                                                              R1
  4. Last, one wildcard case `_` for everything left. It is reached only when no case above
     fits, so there neither side is F and they are not both T.                                 R1
  Checkpoints. Without the case for "b is F": one error, "a postcondition could not be proved
  on this return path", at the final `_` case, on the first ensures. Without the final `_` case:
  "missing case in match expression", once for each of the three pairs no case fits. The final
  `_` moved above (T, T): the warning "this branch is redundant" on (T, T), plus that
  postcondition error on the second ensures. A case the cases above already cover, such as
  (F, F) after the two F cases: everything verifies, but the warning fails the file. The two F
  cases in either order, or (T, T) first: still verifies.
*/

// BEGIN SPEC
datatype Tri = F | U | T

function And3(a: Tri, b: Tri): Tri
  ensures (a == F || b == F) ==> And3(a, b) == F
  ensures (a == T && b == T) ==> And3(a, b) == T
  ensures ((a == U && b != F) || (b == U && a != F)) ==> And3(a, b) == U
// END SPEC
{
  match (a, b)
  case (F, _) => F
  case (_, F) => F
  case (T, T) => T
  case _ => U
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The answer depends on both arguments at once: match on the pair (a, b) (R1).
H2. Two F cases with one wildcard each, then (T, T), then a final `_`. The final case knows that
    every case above failed (R1's probes in the last case).
H3. match (a, b)  case (F, _) => F  case (_, F) => F  case (T, T) => …  case _ => …
*/
