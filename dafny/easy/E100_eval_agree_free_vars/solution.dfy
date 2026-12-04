// E100 | Evaluation depends only on free variables | 2-3 min | structural induction, free-variable set, requires at a recursive call
// GOAL
//   A straight-line language: four variables Var = X | Y | Z | W; arithmetic expressions AExp
//   built from constants N(n), variables V(v), Plus(a, b) and Times(a, b); a State gives every
//   variable an unbounded int value (Get(s, v) reads it; no overflow). Eval(e, s) is the value of
//   e in s, and FV(e) is the set of variables that occur in e (its free variables). Prove
//   EvalAgree: if s1 and s2 agree on every variable in FV(e), then e has the same value in both.
//   The lemma carries {:induction false}, which stops Dafny from proving it by an induction of
//   its own (the empty body would already pass), so you write the induction yourself. Liveness
//   analysis, dead-code elimination and register allocation later in this topic use this lemma.
//
// GUIDE
//   Entries R1–R2 and W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used.

/* SKELETON · EvalAgree
  1. Eval and FV recurse on both operands of Plus and Times, so induct on e: `match e`, one case
     per constructor.                                                                         R1
  2. case N(_) and case V(_): nothing to write. A constant has the same value in every state;
     for V(x), FV(V(x)) is {x}, and the requires gives Get(s1, x) == Get(s2, x).              R1
  3. case Plus(a, b) and case Times(a, b): one call of the lemma on each operand, with the same
     s1 and s2: the induction hypotheses for a and for b.                                     R1, W1
  4. Each call's requires is a goal: s1 and s2 agree on FV(a) (on FV(b)). It holds because
     FV(e) unfolds to FV(a) + FV(b). As in W1, the verifier sees this by itself: the facts to
     prove mention Get(s1, v), which the requires is about. If a call's requires fails, R2's
     step (assert the unfolded FV(e)) supplies it.                                            R2, W1
  Checkpoints. Empty body: one error, "a postcondition could not be proved on this return
  path", on the ensures. Only the call on a in case Plus: the same error, at case Plus. The
  call EvalAgree(e, s1, s2) in a case: "cannot prove termination; try supplying a decreases
  clause". A call with the states swapped, EvalAgree(a, s2, s1): it verifies too (agreement
  is symmetric).
*/

// BEGIN SPEC
datatype Var = X | Y | Z | W

datatype AExp = N(n: int) | V(v: Var) | Plus(a: AExp, b: AExp) | Times(a: AExp, b: AExp)

datatype State = State(x: int, y: int, z: int, w: int)

function Get(s: State, v: Var): int
{
  match v
  case X => s.x
  case Y => s.y
  case Z => s.z
  case W => s.w
}

function Eval(e: AExp, s: State): int
{
  match e
  case N(n) => n
  case V(v) => Get(s, v)
  case Plus(a, b) => Eval(a, s) + Eval(b, s)
  case Times(a, b) => Eval(a, s) * Eval(b, s)
}

function FV(e: AExp): set<Var>
{
  match e
  case N(_) => {}
  case V(v) => {v}
  case Plus(a, b) => FV(a) + FV(b)
  case Times(a, b) => FV(a) + FV(b)
}

lemma {:induction false} EvalAgree(e: AExp, s1: State, s2: State)
  requires forall v :: v in FV(e) ==> Get(s1, v) == Get(s2, v)
  ensures Eval(e, s1) == Eval(e, s2)
// END SPEC
{
  match e
  case N(_) =>
  case V(_) =>
  case Plus(a, b) =>
    EvalAgree(a, s1, s2);
    EvalAgree(b, s1, s2);
  case Times(a, b) =>
    EvalAgree(a, s1, s2);
    EvalAgree(b, s1, s2);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Eval and FV recurse on both operands of Plus and Times, so induct on e with one call per
    operand, as W1 does with the two subtrees (R1).
H2. `match e`; the N and V cases are empty; in case Plus(a, b) and case Times(a, b), call the
    lemma on a and on b with the same s1, s2. Their requires hold because FV(a) and FV(b) are
    parts of FV(e) (R2, W1's second probe).
H3. case Plus(a, b) => EvalAgree(a, s1, s2); EvalAgree(b, s1, s2);     (case Times the same)
*/
