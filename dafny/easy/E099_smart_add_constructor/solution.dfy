// E099 | Smart constructor for addition | 1-2 min | datatype, discriminator, destructor, function ensures, forall over environments, smart constructor
// GOAL
//   Expr is a tiny expression language: a constant Const(n), a variable Var(name) named by a string,
//   or a sum Add(a, b). Values are unbounded ints (no overflow). An environment env: string -> int
//   gives every variable name a value, and Eval(e, env) is the value of e in env. Write the smart
//   constructor MkAdd(a, b): an expression worth a + b in EVERY environment that also simplifies
//   while it builds: two constants become one constant (their sum), and adding Const(0) on either
//   side returns the other side unchanged. Every other case is the plain node Add(a, b).
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The function below has a SKELETON: the order in which those entries are used.

/* SKELETON · MkAdd
  1. One if-then-else chain: one line per simplifying ensures, then the plain node last
     (as in W1). Each line's test is that ensures' left-hand side.                         R2, W1
  2. Both constants: the constant of the sum. Read a.n and b.n only behind the test that
     both are constants.                                                                    R1
  3. b is the constant 0: a. Then a is the constant 0: b. Compare with == against the
     constructor value; that tests the constructor and the field at once.                  R1
  4. Otherwise: Add(a, b). The forall-env ensures needs no step on any line: for an
     arbitrary env the verifier unfolds Eval one level on each result.                     R3
  The rules overlap (Const(3) and Const(0) meet steps 2 and 3) and agree there, so the order
  of the three simplifying lines does not matter.
  Checkpoints. The stub Add(a, b): three errors "a postcondition could not be proved on this
  return path" at Add, related locations the second, third and fourth ensures; the forall-env
  ensures already holds. Without the b == Const(0) line: one such error, related location the
  third ensures. Testing b.Const? instead of b == Const(0): the same error at that line's a,
  related location the forall-env ensures (Const(5) is not worth 0). Testing only b.Const?
  before Const(a.n + b.n): "destructor 'n' can only be applied to datatype values constructed
  by 'Const'" at a.n.
*/

// BEGIN SPEC
datatype Expr = Const(n: int) | Var(name: string) | Add(a: Expr, b: Expr)

function Eval(e: Expr, env: string -> int): int {
  match e
  case Const(n) => n
  case Var(x) => env(x)
  case Add(a, b) => Eval(a, env) + Eval(b, env)
}

function MkAdd(a: Expr, b: Expr): Expr
  ensures forall env :: Eval(MkAdd(a, b), env) == Eval(a, env) + Eval(b, env)
  ensures a.Const? && b.Const? ==> MkAdd(a, b) == Const(a.n + b.n)
  ensures b == Const(0) ==> MkAdd(a, b) == a
  ensures a == Const(0) ==> MkAdd(a, b) == b
// END SPEC
{
  if a.Const? && b.Const? then Const(a.n + b.n)
  else if b == Const(0) then a
  else if a == Const(0) then b
  else Add(a, b)
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The placeholder Add(a, b) already has the right value in every environment (R3). What fails
    are the three simplifying ensures: each needs its own branch (R2).
H2. A chain if … then … else if … then … else Add(a, b), as in W1, one line per simplifying
    ensures with that ensures' left-hand side as its test. Read a.n only behind a.Const? (R1).
H3. if a.Const? && b.Const? then Const(a.n + b.n) else if b == Const(0) then a
    else if a == Const(0) then b else Add(a, b)
*/
