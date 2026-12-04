// M096 | More fuel never changes a result | 10-15 min | fuel interpreter, Option, lexicographic decreases, induction on fuel
// GOAL
//   Exec(c, s, fuel) runs the IMP command c from state s: Some(s2) if it finishes in state s2,
//   None if the fuel is too small (IMP, fuel: cheatsheet, Words). Prove Mono: a run that finishes
//   with fuel f finishes in the same state with any fuel g >= f. Mono has {:induction false}
//   (automatic induction would close the If case alone); write its decreases, and no lemma of yours.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
datatype Option<T> = None | Some(value: T)

datatype Var = X | Y | R | I

datatype State = State(x: int, y: int, r: int, i: int)

function Get(s: State, v: Var): int
{
  match v
  case X => s.x
  case Y => s.y
  case R => s.r
  case I => s.i
}

function Upd(s: State, v: Var, n: int): State
{
  match v
  case X => s.(x := n)
  case Y => s.(y := n)
  case R => s.(r := n)
  case I => s.(i := n)
}

datatype AExp = N(n: int) | V(v: Var) | Plus(a: AExp, b: AExp) | Times(a: AExp, b: AExp)

function Eval(e: AExp, s: State): int
{
  match e
  case N(n) => n
  case V(v) => Get(s, v)
  case Plus(a, b) => Eval(a, s) + Eval(b, s)
  case Times(a, b) => Eval(a, s) * Eval(b, s)
}

datatype BExp = BConst(t: bool) | Less(a: AExp, b: AExp) | Not(p: BExp) | And(p: BExp, q: BExp)

function BEval(b: BExp, s: State): bool
{
  match b
  case BConst(t) => t
  case Less(x, y) => Eval(x, s) < Eval(y, s)
  case Not(p) => !BEval(p, s)
  case And(p, q) => BEval(p, s) && BEval(q, s)
}

datatype Com =
  | Skip
  | Assign(x: Var, e: AExp)
  | Seq(c1: Com, c2: Com)
  | If(b: BExp, c1: Com, c2: Com)
  | While(b: BExp, inv: State -> bool, body: Com)

function Exec(c: Com, s: State, fuel: nat): Option<State>
  decreases fuel, c
{
  match c
  case Skip => Some(s)
  case Assign(x, e) => Some(Upd(s, x, Eval(e, s)))
  case Seq(c1, c2) =>
    var r := Exec(c1, s, fuel);
    if r.None? then None else Exec(c2, r.value, fuel)
  case If(b, c1, c2) =>
    if BEval(b, s) then Exec(c1, s, fuel) else Exec(c2, s, fuel)
  case While(b, _, body) =>
    if !BEval(b, s) then Some(s)
    else if fuel == 0 then None
    else
      var r := Exec(body, s, fuel - 1);
      if r.None? then None else Exec(c, r.value, fuel - 1)
}
// END SPEC

/* SKELETON · Mono
  1. Termination. Mono calls itself on a smaller command with the same fuel (Seq, If) and on
     the SAME While with one unit less fuel, from a new state. Write a decreases clause with
     the fuel and the command (fuel first, as on Exec) on a line of its own between
     `// END SPEC` and the opening brace. Only a decreases clause goes there: MonoAll, frozen
     below Mono's body, calls Mono knowing nothing but Mono's own requires, so a requires you
     add on that line gives a precondition error at MonoAll's call.                        R2
  2. match c, one case per constructor. Skip and Assign use no fuel: nothing to do.
  3. Seq(c1, c2): the f-run of c1 finished, or the whole run would be None. Its final state
     is Exec(c1, s, f).value (name it with a var). Call Mono on c1 with that state, then on
     c2 from that state.                                                                     R1, R2
  4. If(b, c1, c2): split on BEval(b, s) and call Mono on the branch the run took; the call's
     requires holds only there.                                                              R3
  5. While(b, _, body) with BEval(b, s) true: the run finished, so f > 0, and g >= f gives
     g > 0. Call Mono on body with f - 1 and g - 1, then on c itself from the body's final
     state, again with f - 1 and g - 1. With BEval(b, s) false the loop stops at once and
     nothing is needed.                                                                      R3, W1
  Checkpoints. Everything but the decreases line: one error, "cannot prove termination; try
  supplying a decreases clause", at the call on c itself in the While case. With `decreases f`
  alone: three errors, "decreases clause might not decrease", at the call on c1 in the Seq case
  and at both calls of the If case (the Seq call on c2 keeps f too; Dafny reports it only once
  the c1 call is gone). A requires added on the decreases line: one error, "a precondition for
  this call could not be proved", at MonoAll's call, related location your requires. Leaving out any one of the four calls of the Seq and While
  cases, or passing g instead of g - 1: one error, "a postcondition could not be proved on this
  return path", at `case Seq(c1, c2) =>` (Seq) or at the `if BEval(b, s) {` of the While case,
  related location the ensures. In the If case, one call outside an if: two errors, that
  postcondition error at `case If(b, c1, c2) =>` and "a precondition for this call could not
  be proved" at the call, related location Mono's requires.
*/

// BEGIN SPEC
lemma {:induction false} Mono(c: Com, s: State, f: nat, g: nat, s2: State)
  requires f <= g && Exec(c, s, f) == Some(s2)
  ensures Exec(c, s, g) == Some(s2)
// END SPEC
  // WHY: the default measure is the parameters in order, c, s, f, ...; the call on the same While
  // from a new state s1 does not lower it. The fuel does, and Seq's and If's calls lower c.
  decreases f, c
{
  match c
  case Skip =>
  case Assign(_, _) =>
  case Seq(c1, c2) =>
    var s1 := Exec(c1, s, f).value;
    Mono(c1, s, f, g, s1);
    Mono(c2, s1, f, g, s2);
  case If(b, c1, c2) =>
    if BEval(b, s) {
      Mono(c1, s, f, g, s2);
    } else {
      Mono(c2, s, f, g, s2);
    }
  case While(b, _, body) =>
    if BEval(b, s) {
      // WHY: a finished run with a true test spent fuel, so f > 0; then g > 0 too.
      var s1 := Exec(body, s, f - 1).value;
      Mono(body, s, f - 1, g - 1, s1);
      Mono(c, s1, f - 1, g - 1, s2);
    }
}

// BEGIN SPEC
lemma MonoAll(c: Com, s: State, f: nat, s2: State)
  requires Exec(c, s, f) == Some(s2)
  ensures forall g: nat :: f <= g ==> Exec(c, s, g) == Some(s2)
{
  forall g: nat | f <= g
    ensures Exec(c, s, g) == Some(s2)
  {
    Mono(c, s, f, g, s2);
  }
}
// END SPEC

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Induction on the run: match c, and in each case call Mono on the sub-runs the case makes
    (R2). The calls need a measure: the fuel, then the command (R2's decreases).
H2. Seq: name the middle state Exec(c1, s, f).value (R1); call Mono on c1, then on c2 from that
    state. If: split on BEval(b, s) first (R3). While with a true test: both runs go on with one
    unit less fuel, for the body and the rest of the loop alike, so the calls use f - 1 and
    g - 1 (R3, W1).
H3. decreases f, c   (after END SPEC, before the brace)
    case Seq(c1, c2) => var s1 := Exec(c1, s, f).value; Mono(c1, s, f, g, s1); Mono(c2, s1, f, g, s2);
    case While(b, _, body) =>
      if BEval(b, s) { var s1 := Exec(body, s, f - 1).value;
                       Mono(body, s, f - 1, g - 1, s1); Mono(c, s1, f - 1, g - 1, s2); }
*/
