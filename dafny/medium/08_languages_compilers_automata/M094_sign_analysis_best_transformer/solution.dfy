// M094 | Sign analysis: sound and best | 15-20 min | abstract interpretation, match on pairs, quantifier instantiation, structural induction
// GOAL
//   A sign analysis predicts the sign of an expression without running it. Sign has four abstract
//   values: Neg, Zero, Pos and Top ("any sign"). Gamma(s, n) says the integer n has sign s (Top
//   allows every n), and Leq(a, b) says a is at least as precise as b (equal, or b is Top). An
//   Expr is a constant Const(n), a variable Var(name), a sum Add(a, b), a product Mul(a, b), a
//   negation Negate(a) (the value -a) or IfPos(c, t, f) (the value of t when c > 0, else of f).
//   Eval(e, env) is its value, where env: string -> int gives every variable a value. Values are
//   unbounded ints and nothing can fail at run time. AbsEval(e, aenv) runs e on signs, where
//   aenv: string -> Sign gives every variable a sign. It uses Alpha (the sign of a constant),
//   AbsNeg, Join (the common sign of two branches, or Top) and two tables you write, AbsAdd and
//   AbsMul. Prove them sound and best. AbsEvalSound: if every variable's value has its sign in
//   aenv, then Eval(e, env) has the sign AbsEval(e, aenv). AbsAddBest: if every x + y, with x of
//   sign a and y of sign b, has sign s (Gamma(s, x + y)), then Leq(AbsAdd(a, b), s); AbsMulBest
//   says the same for x * y. AbsEvalSound carries {:induction false}: Dafny would otherwise prove
//   it with an empty body by automatic induction, so your proof makes the recursive calls itself.
//   `lemma` and `induction` are banned outside the spec regions: a helper lemma without
//   {:induction false}, or an assert marked {:induction}, would get that automatic induction
//   back. Helper functions are fine.
// BANNED: lemma, induction
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The functions and lemmas below have a SKELETON: the order in which those entries are used.

/* SKELETON · AbsAdd
  1. A table: match (a, b) with constructor patterns, most specific first (the first case that
     fits wins). For each pair of signs, ask which signs x + y can have, for x of sign a and y
     of sign b: if they all agree, that sign is the entry; if two of them differ, Top.        R1
  2. Soundness (AbsEvalSound) rejects a table that claims too much, optimality (AbsAddBest) one
     that claims too little. Exactly one table passes both.
  Checkpoints. An entry that names one sign for a pair whose sums have different signs (Pos for
  Pos + Neg): one error, "a postcondition could not be proved on this return path", in
  AbsEvalSound at its Add case, related location Gamma's clause for the sign named (n > 0 for
  Pos, n < 0 for Neg, n == 0 for Zero). Top for Pos + Zero and Neg + Zero, whose sums have one
  sign: one error of that kind at AbsAddBest's opening brace, related location Leq's
  a == b || b == Top (at ||).
*/

// BEGIN SPEC
datatype Sign = Neg | Zero | Pos | Top

predicate Gamma(s: Sign, n: int)
{
  match s
  case Neg => n < 0
  case Zero => n == 0
  case Pos => n > 0
  case Top => true
}

predicate Leq(a: Sign, b: Sign)
{
  a == b || b == Top
}

function AbsAdd(a: Sign, b: Sign): Sign
// END SPEC
{
  match (a, b)
  case (Zero, _) => b
  case (_, Zero) => a
  case (Neg, Neg) => Neg
  case (Pos, Pos) => Pos
  case _ => Top
}

/* SKELETON · AbsMul
  1. A table again, with match (a, b): ask which signs x * y can have. Some pairs fit two
     patterns, one for each operand; the first case that fits decides, so put first the
     pattern whose answer is right for every pair it catches.                                  R1
  Checkpoints. Top for a pair whose products all have one sign (Neg * Neg, or Zero * Top when
  the cases for Top come before the cases for Zero): one error, "a postcondition could not be
  proved on this return path", at AbsMulBest's opening brace, related location Leq's
  a == b || b == Top (at ||). Soundness still verifies: Top is always sound, only not best.
*/

// BEGIN SPEC
function AbsMul(a: Sign, b: Sign): Sign
// END SPEC
{
  match (a, b)
  case (Zero, _) => Zero
  case (_, Zero) => Zero
  case (Top, _) => Top
  case (_, Top) => Top
  case _ => if a == b then Pos else Neg
}

/* SKELETON · AbsEvalSound
  1. Structural induction: match e, one case per constructor (M091's R3).                    W1
  2. Const and Var: nothing to do (Var's sign comes from the requires).
  3. Every other case: call AbsEvalSound on every child. The requires does not mention e, so
     each call's requires holds as it stands. Negate has one child; IfPos has three, and the
     call on the condition c matters most: its fact says which branch Eval takes when
     AbsEval(c, aenv) is Pos, Neg or Zero.                                                    W1
  Checkpoints. An empty body: three errors, "a postcondition could not be proved on this
  return path", at the body's opening brace, related locations Gamma's clauses n < 0, n == 0
  and n > 0. In the IfPos case without the call on c: the same three errors, at that case.
  In the Add case without the call on b: the same three errors, at that case.
*/

// BEGIN SPEC
datatype Expr = Const(n: int) | Var(name: string) | Add(a: Expr, b: Expr) | Mul(a: Expr, b: Expr)
              | Negate(a: Expr) | IfPos(c: Expr, t: Expr, f: Expr)

function Eval(e: Expr, env: string -> int): int
{
  match e
  case Const(n) => n
  case Var(x) => env(x)
  case Add(a, b) => Eval(a, env) + Eval(b, env)
  case Mul(a, b) => Eval(a, env) * Eval(b, env)
  case Negate(a) => -Eval(a, env)
  case IfPos(c, t, f) => if Eval(c, env) > 0 then Eval(t, env) else Eval(f, env)
}

function Alpha(n: int): Sign
{
  if n < 0 then Neg else if n == 0 then Zero else Pos
}

function AbsNeg(a: Sign): Sign
{
  match a
  case Neg => Pos
  case Zero => Zero
  case Pos => Neg
  case Top => Top
}

function Join(a: Sign, b: Sign): Sign
{
  if a == b then a else Top
}

function AbsEval(e: Expr, aenv: string -> Sign): Sign
{
  match e
  case Const(n) => Alpha(n)
  case Var(x) => aenv(x)
  case Add(a, b) => AbsAdd(AbsEval(a, aenv), AbsEval(b, aenv))
  case Mul(a, b) => AbsMul(AbsEval(a, aenv), AbsEval(b, aenv))
  case Negate(a) => AbsNeg(AbsEval(a, aenv))
  case IfPos(c, t, f) =>
    match AbsEval(c, aenv)
    case Pos => AbsEval(t, aenv)
    case Neg => AbsEval(f, aenv)
    case Zero => AbsEval(f, aenv)
    case Top => Join(AbsEval(t, aenv), AbsEval(f, aenv))
}

lemma {:induction false} AbsEvalSound(e: Expr, aenv: string -> Sign, env: string -> int)
  requires forall x :: Gamma(aenv(x), env(x))
  ensures Gamma(AbsEval(e, aenv), Eval(e, env))
// END SPEC
{
  match e
  case Const(_) =>
  case Var(_) =>
  case Add(a, b) => AbsEvalSound(a, aenv, env); AbsEvalSound(b, aenv, env);
  case Mul(a, b) => AbsEvalSound(a, aenv, env); AbsEvalSound(b, aenv, env);
  case Negate(a) => AbsEvalSound(a, aenv, env);
  case IfPos(c, t, f) =>
    AbsEvalSound(c, aenv, env); AbsEvalSound(t, aenv, env); AbsEvalSound(f, aenv, env);
}

// Two members of every sign: the samples the optimality proofs feed to their hypothesis.
// WHY: Top needs one negative and one positive member, and Neg (or Pos) needs two, so that the
// sums of Pos + Neg have two different signs (here 1 + -2 < 0 < 2 + -1).
function Lo(s: Sign): int
{
  match s
  case Neg => -2
  case Zero => 0
  case Pos => 1
  case Top => -1
}

function Hi(s: Sign): int
{
  match s
  case Neg => -1
  case Zero => 0
  case Pos => 2
  case Top => 1
}

/* SKELETON · AbsAddBest
  1. Outside the spec regions, two helper functions Lo(s) and Hi(s) that return two members of
     each sign: Gamma(s, Lo(s)) and Gamma(s, Hi(s)) hold for every s. Put them after
     AbsEvalSound's body, before this SKELETON; Dafny ignores declaration order. Top needs
     one negative and one positive member (with 0 in place of the positive one, Top + Neg has
     only negative sums). Neg or Pos needs two different members, so that the sums of
     Pos + Neg have two different signs (1 + -2 < 0 and 1 + -1 == 0).                         R3
  2. The hypothesis is a forall: the verifier uses it only at pairs (x, y) whose terms
     Gamma(a, x) and Gamma(b, y) occur in the proof. One assert puts four pairs in: that
     Lo(a) and Hi(a) are members of a, and Lo(b) and Hi(b) members of b (four Gamma facts).
     It is true for every a and b. The verifier then splits a, b and s into their cases by
     itself and finishes; no match is needed.                                                  R2, W2
  Checkpoints. An empty body: one error, "a postcondition could not be proved on this return
  path", at the opening brace, related location Leq's a == b || b == Top (at ||). The same one
  error with only Gamma(a, Lo(a)) && Gamma(b, Lo(b)) in the assert. With Hi(Top) negative (both
  samples of Top below 0): that error here and in AbsMulBest.
*/

// BEGIN SPEC
lemma AbsAddBest(a: Sign, b: Sign, s: Sign)
  requires forall x, y :: Gamma(a, x) && Gamma(b, y) ==> Gamma(s, x + y)
  ensures Leq(AbsAdd(a, b), s)
// END SPEC
{
  assert Gamma(a, Lo(a)) && Gamma(a, Hi(a)) && Gamma(b, Lo(b)) && Gamma(b, Hi(b));
}

/* SKELETON · AbsMulBest
  1. The same assert as in AbsAddBest, with the same Lo and Hi: the samples work for x * y
     too (Top: -1 and 1 give products of both signs).                                       R2, R3
  Checkpoints. An empty body: one error, "a postcondition could not be proved on this return
  path", at the opening brace, related location Leq's a == b || b == Top (at ||). AbsMul's
  checkpoint tables give the same one error, with the assert in place.
*/

// BEGIN SPEC
lemma AbsMulBest(a: Sign, b: Sign, s: Sign)
  requires forall x, y :: Gamma(a, x) && Gamma(b, y) ==> Gamma(s, x * y)
  ensures Leq(AbsMul(a, b), s)
// END SPEC
{
  assert Gamma(a, Lo(a)) && Gamma(a, Hi(a)) && Gamma(b, Lo(b)) && Gamma(b, Hi(b));
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The tables are match (a, b) with constructor patterns, most specific first (R1). Soundness is
    M091's structural induction with one call per child, three in IfPos (W1). Optimality
    instantiates its forall hypothesis at chosen samples (R2, R3, W2).
H2. AbsAdd: Zero on a side gives the other operand (0 + y == y); Neg + Neg and Pos + Pos keep
    their sign; every other pair is Top (Pos + Neg can land on either side of 0). AbsMul: Zero on
    a side gives Zero even against Top (0 * y == 0 for every y), so the Zero cases come before the
    Top cases; then Top on a side gives Top, and two of Neg, Pos give Pos if they agree and Neg if
    they differ. AbsEvalSound: match e, and call the lemma on every child. AbsAddBest and
    AbsMulBest: write Lo(s) and Hi(s), two members of each sign, and assert that both are members
    for a and for b.
H3. AbsAdd:  case (Zero, _) => b  case (_, Zero) => a  case (Neg, Neg) => Neg  case (Pos, Pos) => Pos
             case _ => Top
    AbsMul:  case (Zero, _) => Zero  case (_, Zero) => Zero  case (Top, _) => Top  case (_, Top) => Top
             case _ => if a == b then Pos else Neg
    Samples: Lo = -2, 0, 1, -1 and Hi = -1, 0, 2, 1 for Neg, Zero, Pos, Top.
    Both optimality lemmas: assert Gamma(a, Lo(a)) && Gamma(a, Hi(a)) && Gamma(b, Lo(b)) && Gamma(b, Hi(b));
*/
