// M091 | Constant folding | 12-20 min | match on pairs, smart constructors, structural induction, normal forms
// GOAL
//   Expr is a small arithmetic language: Const(n) is the integer n, Var(name) a variable, Add(a, b)
//   is a + b and Mul(a, b) is a * b. Eval(e, env) is its value, where env: string -> int gives every
//   variable a value. Values are unbounded ints (no overflow) and nothing can fail at run time.
//   Folded(e) says e is fully folded: no Add or Mul node has two Const children, no Add has a
//   Const(0) child, and no Mul has a Const(0) or Const(1) child (on either side). Write Fold(e)
//   and prove FoldCorrect: under every env, Fold(e) has e's value and is Folded. FoldCorrect
//   carries {:induction false}: Dafny would otherwise prove it with an empty body by automatic
//   induction, so your proof makes the recursive calls itself. Write no lemma of your own: a
//   helper lemma without {:induction false} would get that automatic induction back.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The function and the lemma below have a SKELETON: the order in which those entries are used.

/* SKELETON · Fold
  1. Two smart constructors, outside the spec regions: MkAdd(x, y) and MkMul(x, y) build one
     node from two operands that are already folded, simplifying it if they can. Each is a
     match (x, y) with constant patterns, most specific first (the first case that fits wins):  R1
       both operands Const:          one Const with the sum (the product)
       MkAdd, Const(0) on a side:    the other operand
       MkMul, Const(0) on a side:    Const(0)       (x * 0 == 0: nothing here can fail)
       MkMul, Const(1) on a side:    the other operand
       otherwise:                    Add(x, y) (Mul(x, y))
  2. Give each smart constructor two ensures (optional, but recommended): the value, for every
     env, forall env :: Eval(MkAdd(x, y), env) == Eval(x, env) + Eval(y, env), and the shape,
     Folded(x) && Folded(y) ==> Folded(MkAdd(x, y)). Dafny proves them case by case, and a
     missing case is then reported at the constructor.                                        R2
  3. Fold: match e. Const and Var are folded already. Add(a, b) and Mul(a, b): fold both
     children first, then join them with the smart constructor.                               R1
  Checkpoints. MkAdd without its case for Const(0) on the right: one error, "a postcondition
  could not be proved on this return path", at MkAdd's last case, related locations the shape
  ensures and Folded's clause b != Const(0). Without the ensures on both smart constructors
  the solution still verifies (Dafny unfolds a function that is not recursive by itself), but
  that missing case is then reported in FoldCorrect instead, at its Add case, related location
  Folded(Fold(e)). Fold with Add(a, b) => MkAdd(a, b) (children not folded): five errors of
  that kind in FoldCorrect, at its Add case, related location Folded(Fold(e)).
*/

// BEGIN SPEC
datatype Expr = Const(n: int) | Var(name: string) | Add(a: Expr, b: Expr) | Mul(a: Expr, b: Expr)

function Eval(e: Expr, env: string -> int): int
{
  match e
  case Const(n) => n
  case Var(x) => env(x)
  case Add(a, b) => Eval(a, env) + Eval(b, env)
  case Mul(a, b) => Eval(a, env) * Eval(b, env)
}

predicate Folded(e: Expr)
{
  match e
  case Const(_) => true
  case Var(_) => true
  case Add(a, b) =>
    Folded(a) && Folded(b) && !(a.Const? && b.Const?) && a != Const(0) && b != Const(0)
  case Mul(a, b) =>
    Folded(a) && Folded(b) && !(a.Const? && b.Const?)
    && a != Const(0) && b != Const(0) && a != Const(1) && b != Const(1)
}

function Fold(e: Expr): Expr
// END SPEC
{
  match e
  case Const(_) => e
  case Var(_) => e
  case Add(a, b) => MkAdd(Fold(a), Fold(b))
  case Mul(a, b) => MkMul(Fold(a), Fold(b))
}

function MkAdd(x: Expr, y: Expr): Expr
  ensures forall env :: Eval(MkAdd(x, y), env) == Eval(x, env) + Eval(y, env)
  ensures Folded(x) && Folded(y) ==> Folded(MkAdd(x, y))
{
  match (x, y)
  case (Const(m), Const(k)) => Const(m + k)
  case (Const(0), _) => y
  case (_, Const(0)) => x
  case _ => Add(x, y)
}

function MkMul(x: Expr, y: Expr): Expr
  ensures forall env :: Eval(MkMul(x, y), env) == Eval(x, env) * Eval(y, env)
  ensures Folded(x) && Folded(y) ==> Folded(MkMul(x, y))
{
  match (x, y)
  case (Const(m), Const(k)) => Const(m * k)
  // WHY: dropping the other operand is sound only because evaluating it cannot fail.
  case (Const(0), _) => Const(0)
  case (_, Const(0)) => Const(0)
  case (Const(1), _) => y
  case (_, Const(1)) => x
  case _ => Mul(x, y)
}

/* SKELETON · FoldCorrect
  1. Structural induction: match e, one case per constructor.                                R3
  2. Const and Var: nothing to do. Fold returns e itself, and it is Folded.
  3. Add(a, b) and Mul(a, b): call FoldCorrect on a and on b. Each call gives both halves of
     the ensures for that child: its value and Folded(Fold(child)). Fold(Add(a, b)) unfolds to
     MkAdd(Fold(a), Fold(b)) by itself, and the smart constructor's ensures finish.          R3, W1
  Checkpoints. An empty body: five errors, "a postcondition could not be proved on this return
  path", at the body's opening brace, related location Folded(Fold(e)) and a clause of Folded.
  In the Add case without the call on b: five errors of that kind at case Add(a, b), one on the
  value half of the ensures and four on Folded(Fold(e)). Without the call on a: the same, at
  that case.
*/

// BEGIN SPEC
lemma {:induction false} FoldCorrect(e: Expr, env: string -> int)
  ensures Eval(Fold(e), env) == Eval(e, env) && Folded(Fold(e))
// END SPEC
{
  match e
  case Const(_) =>
  case Var(_) =>
  case Add(a, b) =>
    FoldCorrect(a, env);
    FoldCorrect(b, env);
  case Mul(a, b) =>
    FoldCorrect(a, env);
    FoldCorrect(b, env);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Fold the children first, then rebuild the node with a smart constructor that simplifies
    one node at a time (R1, R2). FoldCorrect is a structural induction on e (R3).
H2. MkAdd and MkMul: a match (x, y) with constant patterns, most specific first, and two
    ensures each, one for the value and one for Folded (R2, W1). FoldCorrect: match e; in each
    binary case, call the lemma on both children.
H3. ensures Folded(x) && Folded(y) ==> Folded(MkAdd(x, y))
    MkAdd's cases: (Const(m), Const(k)) => Const(m + k), (Const(0), _) => y, (_, Const(0)) => x
    Fold:          case Add(a, b) => MkAdd(Fold(a), Fold(b))
    FoldCorrect:   case Add(a, b) => FoldCorrect(a, env); FoldCorrect(b, env);
*/
