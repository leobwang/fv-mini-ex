// M097 | Liveness analysis is sound | 12-18 min | relational two-run property, generalized induction on a sequence, forall statement, quantifier instantiation
// GOAL
//   A straight-line language: four variables Var = X | Y | Z | W; arithmetic expressions AExp
//   built from constants N(n), variables V(v), Plus(a, b) and Times(a, b); a State gives every
//   variable an unbounded int value (Get(s, v) reads it, Upd(s, v, n) writes n into v; no
//   overflow, nothing can fail). Eval(e, s) is e's value in s; FV(e), its free variables, is
//   the set of variables that occur in e. A program is a sequence of assignments Asgn(x, e),
//   "x := e"; Run(code, s) runs it from the front. Live(code, out) is the backward liveness
//   analysis: a superset of the variables whose values before code can still matter for the
//   variables in out afterwards (for x := e followed by rest: what rest needs, minus x, plus
//   FV(e); x is live before x := x * 0 although its value cannot matter there).
//   Agree(s1, s2, L): s1 and s2 give every variable in L the same value. Prove LiveSound: two
//   states that agree on Live(code, out) still agree on out after running code. EvalAgree
//   (E100) is given with its proof; call it. LiveSound carries {:induction false}, so Dafny
//   does no induction of its own and you write the recursive call yourself.
//
// GUIDE
//   Entries R1–R3 and W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used.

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
// Proved for you: this is E100's exercise. Call it; there is nothing to write here.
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

/* SKELETON · LiveSound
  1. Induct on code: if |code| > 0 { … }. The empty program needs nothing (Run returns the
     state, Live returns out). Otherwise name the first instruction's parts, x := e, and the
     two states after it: t1 = Upd(s1, x, Eval(e, s1)) and t2 the same from s2. Run(code, s1)
     unfolds to Run(code[1..], t1) by itself.                                                 R1
  2. The induction hypothesis is LiveSound on code[1..] at t1 and t2 (not at s1 and s2): the
     lemma holds for EVERY pair of states, so call it at the pair the rest of the program
     starts from. Its requires is a goal at the call: t1 and t2 agree on Live(code[1..], out). R1, W1
  3. Prove that requires first, with a forall statement over v in Live(code[1..], out) that
     ensures Get(t1, v) == Get(t2, v). Two cases, as in W1:                                    R3, W1
       v == x: both sides are the new value; call EvalAgree(e, s1, s2) before the forall
               (its requires holds by itself: FV(e) is part of Live(code, out)).
       v != x: v was not killed, so it is in Live(code, out), where the requires says s1 and
               s2 agree. The verifier uses that only once the term is mentioned: one assert. R2
  Checkpoints. An empty body: one error, "a postcondition could not be proved on this return
  path", at the opening brace, related location Agree's forall. Without the EvalAgree call:
  one error, "possible violation of postcondition of forall statement", at the forall line.
  The forall with an empty body: the same error there. The assert without its if (also for
  v == x): "assertion might not hold" on it, since x need not be live before x := e. Without
  the whole forall: "a precondition for this call could not be proved" at the recursive call,
  related locations LiveSound's requires and Agree's forall. Without the recursive call: one
  postcondition error at if |code| > 0 {. The call at s1, s2 instead of t1, t2: that error
  and the precondition error at the call (two errors).
*/

// BEGIN SPEC
function Upd(s: State, v: Var, n: int): State
{
  match v
  case X => s.(x := n)
  case Y => s.(y := n)
  case Z => s.(z := n)
  case W => s.(w := n)
}

datatype Instr = Asgn(x: Var, e: AExp)

function Run(code: seq<Instr>, s: State): State
{
  if |code| == 0 then s else Run(code[1..], Upd(s, code[0].x, Eval(code[0].e, s)))
}

function Live(code: seq<Instr>, out: set<Var>): set<Var>
{
  if |code| == 0 then out else (Live(code[1..], out) - {code[0].x}) + FV(code[0].e)
}

predicate Agree(s1: State, s2: State, L: set<Var>)
{
  forall v :: v in L ==> Get(s1, v) == Get(s2, v)
}

lemma {:induction false} LiveSound(code: seq<Instr>, out: set<Var>, s1: State, s2: State)
  requires Agree(s1, s2, Live(code, out))
  ensures Agree(Run(code, s1), Run(code, s2), out)
// END SPEC
{
  if |code| > 0 {
    var x, e := code[0].x, code[0].e;
    var t1, t2 := Upd(s1, x, Eval(e, s1)), Upd(s2, x, Eval(e, s2));
    EvalAgree(e, s1, s2);
    forall v | v in Live(code[1..], out) ensures Get(t1, v) == Get(t2, v) {
      // WHY: v != x was live before x := e; mentioning that fires the requires at v.
      if v != x { assert v in Live(code, out); }
    }
    LiveSound(code[1..], out, t1, t2);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Induct on code and call the lemma on code[1..] at the two states AFTER the first
    assignment, not at s1 and s2 (R1). Its requires is the real work.
H2. Name x := e and t1, t2. Call EvalAgree(e, s1, s2) for the assigned variable, then a forall
    statement proves Get(t1, v) == Get(t2, v) for every v in Live(code[1..], out) (R3); in it,
    a variable other than x was live before the assignment too (R2, W1).
H3. With x := e the first instruction, t1, t2 the two states after it, and EvalAgree(e, s1, s2)
    already called, the key lines are
    forall v | v in Live(code[1..], out) ensures Get(t1, v) == Get(t2, v) {
      if v != x { assert v in Live(code, out); }
    }
    LiveSound(code[1..], out, t1, t2);
*/
