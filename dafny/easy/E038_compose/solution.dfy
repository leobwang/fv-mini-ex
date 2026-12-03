// E038 | Compose | 1-2 min | function types, lambdas
// GOAL
//   Return functions: the composition f after g, and f applied twice.
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The two functions below each have a SKELETON: the order in which those entries are used.

/* SKELETON · Compose
  1. The result has type int -> int, so the body is a lambda x => …, as Shift's body is in R2:
     it says what the result gives at an arbitrary x.                                       R2
  2. Inside the lambda, apply the parameters: g to x first, then f to that result. f and g are
     arbitrary functions (R1), so calling them is all the body can do with them; Plus in W1
     calls its parameter inside a lambda the same way.                                    R1, W1
  3. No proof is needed: the verifier applies the lambda to x by itself (R2) and compares the
     result with the ensures.
  Checkpoints. The stub's x => 0, or the wrong order x => g(f(x)): one error, "a postcondition
  could not be proved on this return path", pointing at Compose's ensures. The body f(g(x))
  without "x =>": the resolution errors "unresolved identifier: x" and "Function body type
  mismatch (expected int -> int, got int)".
*/

// BEGIN SPEC
function Compose(f: int -> int, g: int -> int): int -> int
  ensures forall x :: Compose(f, g)(x) == f(g(x))
// END SPEC
{
  x => f(g(x))
}

/* SKELETON · Twice
  1. Twice(f) is f after f, a composition, and you already have a function that returns
     compositions: the body is one call whose result is a function, as W1 calls Plus on
     Plus's own result. (A new lambda, as in Compose, works too.)                       W1, R2
  Checkpoints. The stub's f: one error, "a postcondition could not be proved on this return
  path", pointing at Twice's ensures. With the call, Twice verifies even while Compose's body is
  still the stub: at the call the verifier assumes Compose's ensures, though Compose itself is
  not proved yet. f(f): resolution errors, the first "incorrect argument type for function
  application parameter (expected int, found int -> int)".
*/

// BEGIN SPEC
function Twice(f: int -> int): int -> int
  ensures forall x :: Twice(f)(x) == f(f(x))
// END SPEC
{
  Compose(f, f)
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Each body is a function value: a lambda x => … (R2), or a call that returns one (W1).
H2. Compose: a lambda that applies g first, then f, to its argument (R1, R2). Twice is a
    special case of Compose: call it (W1).
H3. x => f(g(x))      Compose(f, f)
*/
