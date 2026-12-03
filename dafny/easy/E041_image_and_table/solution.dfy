// E041 | Set image and map comprehension | 1-3 min | set and map comprehensions
// GOAL
//   Build the set of doubles of s, and a map from each element of s to its square.
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The two functions below each have a SKELETON: the order in which those entries are used.

/* SKELETON · Doubles
  1. The body is ONE set comprehension with a part after `::`, set y | <range> :: <element>:
     no recursion, no loop.                                                                   R1
  2. The range bounds y by s, which keeps the set finite. The part after :: is the element that
     goes into the set for each y: what the ensures says x equals.                            R1
     The ensures' `exists y :: y in s && x == …` is exactly what the verifier knows about such
     a set, so nothing more is needed.                                                        R1
  Checkpoints. Body set y | y in s (no :: part): one error, "a postcondition could not be
  proved on this return path", pointing at `set`, related location the ensures. Body
  set y :: … (no range): the file does not resolve, "the result of a set comprehension must be
  finite, but Dafny's heuristics can't figure out how to produce a bounded set of values for
  'y'".
*/

// BEGIN SPEC
function Doubles(s: set<int>): set<int>
  ensures forall x :: x in Doubles(s) <==> exists y :: y in s && x == 2 * y
// END SPEC
{
  set y | y in s :: 2 * y
}

/* SKELETON · SquareTable
  1. The body is ONE map comprehension, map k | <range> :: <value>: no recursion.            R2
  2. The range decides the keys: the first ensures wants exactly the elements of s. The part
     after :: decides what each key maps to: the second ensures. (.Keys is the key set and
     m[k] the value stored under k, as in R2's probes and W1.)                                R2, W1
  Checkpoints. Body map k | k in s :: k: one error, "a postcondition could not be proved on
  this return path", pointing at `map`, related location the second ensures. Range
  k in s && k != 0: the same error, related location the first ensures (.Keys == s). No ::
  part: the file does not parse, "doublecolon expected", pointing at the token after the
  comprehension (the closing `}`), not at `map`. No range (map k :: …): the file does not
  resolve, "the result of a map comprehension must be finite …".
*/

// BEGIN SPEC
function SquareTable(s: set<int>): map<int, int>
  ensures SquareTable(s).Keys == s
  ensures forall k :: k in s ==> SquareTable(s)[k] == k * k
// END SPEC
{
  map k | k in s :: k * k
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Each body is one comprehension: Doubles a set with a part after :: (R1), SquareTable a map
    comprehension (R2).
H2. Bound the variable by s in the range (the keys of the map, R2). The part after :: is the
    element put into the set (R1, like x + 1 there) or the value stored under the key (R2, like
    k + d there).
H3. set y | y in s :: <the double of y>       map k | k in s :: <the square of k>
*/
