// E020 | Positive integers | 1-3 min | subset type, witness, nat
// GOAL
//   Make Pos a legal type (add a witness on the TODO line), then implement Add and Pred.
//   Every value you return must provably satisfy its type's constraint.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each declaration with a hole below has a SKELETON: the order in which those entries are used.

/* SKELETON · Pos
  1. Pos is a subset type of int; 0 is not in it, and Dafny tries 0 as the witness by default.
     On the line after the region, name one value of Pos: `witness` and a literal.            R1
  Checkpoints. No witness line: one error on `type Pos`, "cannot find witness that shows type is
  inhabited (only tried 0)". A witness that is not positive (witness 0): "the given witness
  expression might not satisfy constraint".
*/

// BEGIN SPEC
type Pos = x: int | x > 0
// END SPEC
  // TODO: Dafny tries witness 0, which is not a Pos

/* SKELETON · Add
  1. The body is one int expression. Its value is stored into the result type Pos, so the verifier
     must prove it is > 0, from the constraints of a and b (both known > 0).                  R1, R2
  2. The ensures pins the value down: no other choice than the one it names.
  Checkpoints. The stub body 0: one error, "value does not satisfy the subset constraints of
  'Pos'", on the body (the postcondition is not reported as well). Body a - b: that error and
  "a postcondition could not be proved on this return path".
*/

// BEGIN SPEC
function Add(a: Pos, b: Pos): Pos
  ensures Add(a, b) == a + b
// END SPEC
{
  0 // TODO
}

/* SKELETON · Pred
  1. The body is one int expression, stored into nat: the verifier must prove it is >= 0. It
     follows from p's constraint (p > 0), as in W1.                                           R1, R3
  Checkpoints. The stub body 0 is a nat: one error, "a postcondition could not be proved on this
  return path", on the body `0`, with the ensures as related location. Body p - 2: "value does
  not satisfy the subset constraints of 'nat'" and that postcondition error.
*/

// BEGIN SPEC
function Pred(p: Pos): nat
  ensures Pred(p) + 1 == p
// END SPEC
{
  0 // TODO
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. "cannot find witness … only tried 0" means 0 is not in Pos: name a value that is (R1). Each
    body is one expression; the ensures says which.
H2. Any positive literal is a witness (R1). For the bodies, the verifier proves the result is in
    the result type from the parameters' constraints (R2): positive + positive is positive, and
    p - 1 >= 0 because p > 0 (R3, W1).
H3. witness 1      a + b      p - 1
*/
