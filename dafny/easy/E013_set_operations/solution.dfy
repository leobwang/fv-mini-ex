// E013 | Set filter and symmetric difference | 1-3 min | set, comprehension
// GOAL
//   Implement both functions with set expressions (no recursion needed).
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The two functions below each have a SKELETON: the order in which those entries are used.

/* SKELETON · Positives
  1. The body is ONE set expression, a comprehension set x | <range>: no recursion, no loop.  R1
  2. The range does two jobs, joined with &&: it bounds x by s (x in s), which keeps the set
     finite, and it filters, keeping only the elements the ensures allows.                     R1
  Checkpoints. Body set x | x in s (no filter): one error, "a postcondition could not be
  proved on this return path", pointing at `set`, related location the ensures. Range x > 0
  alone (no bound): the file does not resolve, "the result of a set comprehension must be
  finite, but Dafny's heuristics can't figure out how to produce a bounded set of values for
  'x'". The two conjuncts in the other order: verifies.
*/

// BEGIN SPEC
function Positives(s: set<int>): set<int>
  ensures forall x :: x in Positives(s) <==> x in s && x > 0
// END SPEC
{
  set x | x in s && x > 0
}

/* SKELETON · SymDiff
  1. Read the ensures: (x in a) != (x in b) compares two booleans, so it says "x is in exactly
     one of a and b" (!= on booleans is exclusive or).
  2. Build that set from a and b with the operators + * - alone; no comprehension is needed.
     Name the two cases in words first (in a but not b; in b but not a), write each case as
     a set, then join the cases.                                                               R2, W1
  Checkpoints. Body a - b: one error, "a postcondition could not be proved on this return
  path", pointing at the `-`, related location the ensures. Body a + b: the same error at the
  `+`.
*/

// BEGIN SPEC
function SymDiff(a: set<int>, b: set<int>): set<int>
  ensures forall x :: x in SymDiff(a, b) <==> (x in a) != (x in b)
// END SPEC
{
  (a - b) + (b - a)
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Positives is one comprehension (R1); SymDiff is one combination of the set operators (R2).
H2. Positives: bound x by s and filter with &&, as in R1. SymDiff: "in exactly one of a, b" is
    "in a but not b" or "in b but not a"; each case is a difference, and "or" is union (R2, W1).
H3. set x | x in s && x > 0       and       (a - b) + (b - a)
*/
