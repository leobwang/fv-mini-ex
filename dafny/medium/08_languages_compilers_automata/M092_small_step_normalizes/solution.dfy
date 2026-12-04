// M092 | Small steps reach the big-step value | 15-20 min | small-step semantics, induction on a step count, congruence lemmas, exists witnesses, assign-such-that
// GOAL
//   Prove Normalizes: every closed expression e (Const(n) is n, Add is +, Mul is *; unbounded
//   ints, nothing fails at run time) reaches Const(Eval(e)), its big-step value, in some number of
//   small steps. Step(e) is one step (left operand first, then the right one, then the node) and
//   is None exactly on a Const (Option is declared here: the checker does not load Dafny's
//   standard library). Steps(e, e2, n): exactly n steps take e to e2. {:induction false} stops
//   Dafny from assuming the statement for the children itself: your proof calls Normalizes on each.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used.

/* SKELETON · Normalizes
  Prove three helper lemmas of your own first. In the file, put them after Normalizes' body;
  Dafny ignores declaration order. Mark each {:induction false} and give it decreases n: the
  recursive call is on Step(x).value, which is not a part of x, so only the count n goes down.
                                                                                          R1, R2
  1. StepsLeft: n steps of a give n steps of Add(a, b), and n steps of Mul(a, b), with b fixed.
     Induction on n: when n > 0, call StepsLeft on Step(a).value and n - 1.               R1
  2. StepsRight: the same for the right operand, but only behind a Const on the left,
     Add(Const(m), b) and Mul(Const(m), b): Step reduces the left operand first.         R1
  3. StepsTrans: n steps from e1 to e2, then k steps from e2 to e3, are n + k steps from e1
     to e3. Induction on n, with k fixed.                                                 R2
  4. Normalizes: match e (structural induction, as in M091).
       Const: zero steps. Give the witness 0 with an assert.                              R3
       Add(a, b) and Mul(a, b): call Normalizes on a and on b, then name their step counts
       with var na: nat :| … and var nb: nat :| ….                                        R4
       Chain three stretches with StepsLeft, StepsRight and two StepsTrans calls:
         e  -na->  Add(Const(Eval(a)), b)  -nb->  Add(Const(Eval(a)), Const(Eval(b)))  -1->  Const(Eval(e))
       The last stretch, one step, is known by itself. The second StepsTrans call mentions
       the witness na + nb + 1, so the exists needs no assert.                            W1, W2
  Checkpoints. An empty body: one error, "a postcondition could not be proved on this return
  path", at the body's opening brace, related location the ensures. The Const case without its
  assert: the same error at case Const(_). The Add case without the call Normalizes(b): "cannot
  establish the existence of LHS values that satisfy the such-that predicate", at var nb. The
  Add case without its second StepsTrans call: the postcondition error at case Add(a, b).
  The Add case without its StepsRight call: "a precondition for this call could not be proved",
  at the first StepsTrans call. StepsRight stated with any a in place of Const(m): three
  postcondition errors at its if n > 0 (two on the Add ensures, one on the Mul ensures). A helper
  without decreases n: "cannot prove termination; try supplying a decreases clause", at its
  recursive call.
*/

// BEGIN SPEC
datatype Expr = Const(n: int) | Add(a: Expr, b: Expr) | Mul(a: Expr, b: Expr)

datatype Option<T> = None | Some(value: T)

function Eval(e: Expr): int
{
  match e
  case Const(n) => n
  case Add(a, b) => Eval(a) + Eval(b)
  case Mul(a, b) => Eval(a) * Eval(b)
}

function Step(e: Expr): Option<Expr>
{
  match e
  case Const(_) => None
  case Add(a, b) =>
    if !a.Const? then (match Step(a) case Some(a2) => Some(Add(a2, b)) case None => None)
    else if !b.Const? then (match Step(b) case Some(b2) => Some(Add(a, b2)) case None => None)
    else Some(Const(a.n + b.n))
  case Mul(a, b) =>
    if !a.Const? then (match Step(a) case Some(a2) => Some(Mul(a2, b)) case None => None)
    else if !b.Const? then (match Step(b) case Some(b2) => Some(Mul(a, b2)) case None => None)
    else Some(Const(a.n * b.n))
}

predicate Steps(e: Expr, e2: Expr, n: nat)
  decreases n
{
  if n == 0 then e == e2
  else Step(e).Some? && Steps(Step(e).value, e2, n - 1)
}

lemma {:induction false} Normalizes(e: Expr)
  ensures exists n: nat :: Steps(e, Const(Eval(e)), n)
// END SPEC
{
  match e
  case Const(_) =>
    assert Steps(e, Const(Eval(e)), 0);
  case Add(a, b) =>
    Normalizes(a);
    Normalizes(b);
    var na: nat :| Steps(a, Const(Eval(a)), na);
    var nb: nat :| Steps(b, Const(Eval(b)), nb);
    StepsLeft(a, Const(Eval(a)), b, na);
    StepsRight(Eval(a), b, Const(Eval(b)), nb);
    StepsTrans(e, Add(Const(Eval(a)), b), Add(Const(Eval(a)), Const(Eval(b))), na, nb);
    StepsTrans(e, Add(Const(Eval(a)), Const(Eval(b))), Const(Eval(e)), na + nb, 1);
  case Mul(a, b) =>
    Normalizes(a);
    Normalizes(b);
    var na: nat :| Steps(a, Const(Eval(a)), na);
    var nb: nat :| Steps(b, Const(Eval(b)), nb);
    StepsLeft(a, Const(Eval(a)), b, na);
    StepsRight(Eval(a), b, Const(Eval(b)), nb);
    StepsTrans(e, Mul(Const(Eval(a)), b), Mul(Const(Eval(a)), Const(Eval(b))), na, nb);
    StepsTrans(e, Mul(Const(Eval(a)), Const(Eval(b))), Const(Eval(e)), na + nb, 1);
}

lemma {:induction false} StepsLeft(a: Expr, a2: Expr, b: Expr, n: nat)
  requires Steps(a, a2, n)
  ensures Steps(Add(a, b), Add(a2, b), n) && Steps(Mul(a, b), Mul(a2, b), n)
  decreases n
{
  if n > 0 {
    StepsLeft(Step(a).value, a2, b, n - 1);
  }
}

// WHY: Const(m) on the left. Step reduces the left operand first, so Add(a, b) steps its
// right operand only once a is a Const.
lemma {:induction false} StepsRight(m: int, b: Expr, b2: Expr, n: nat)
  requires Steps(b, b2, n)
  ensures Steps(Add(Const(m), b), Add(Const(m), b2), n)
  ensures Steps(Mul(Const(m), b), Mul(Const(m), b2), n)
  decreases n
{
  if n > 0 {
    StepsRight(m, Step(b).value, b2, n - 1);
  }
}

lemma {:induction false} StepsTrans(e1: Expr, e2: Expr, e3: Expr, n: nat, k: nat)
  requires Steps(e1, e2, n) && Steps(e2, e3, k)
  ensures Steps(e1, e3, n + k)
  decreases n
{
  if n > 0 {
    StepsTrans(Step(e1).value, e2, e3, n - 1, k);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Normalizes is a structural induction (match e) whose Add and Mul cases glue three stretches
    of steps: the left operand to its value, then the right one, then the node itself. You need
    lemmas that move steps inside a node (R1) and that glue two stretches together (R2).
H2. Helpers StepsLeft(a, a2, b, n), StepsRight(m, b, b2, n) and StepsTrans(e1, e2, e3, n, k),
    each {:induction false} and decreases n, each with the body
    if n > 0 { <the same lemma on Step(x).value and n - 1> } (R1, R2). In Normalizes: the
    witness 0 for a Const (R3); for Add and Mul, the calls on a and b, :| (R4), then W2's chain
    with one more stretch on the left.
H3. lemma {:induction false} StepsLeft(a: Expr, a2: Expr, b: Expr, n: nat)
      requires Steps(a, a2, n)
      ensures Steps(Add(a, b), Add(a2, b), n) && Steps(Mul(a, b), Mul(a2, b), n)
    StepsRight(m, b, b2, n): the same with Const(m) on the left and b stepping to b2.
    StepsTrans: requires Steps(e1, e2, n) && Steps(e2, e3, k)  ensures Steps(e1, e3, n + k)
    In the Add case, after the :| lines: StepsLeft with na, StepsRight with nb, then StepsTrans
    glues the first two stretches (counts na and nb), and StepsTrans again adds the last step
    (counts na + nb and 1).
*/
