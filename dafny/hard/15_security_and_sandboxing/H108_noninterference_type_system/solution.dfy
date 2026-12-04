// H108 | Noninterference for a security type system | 45-90 min | structural induction, fuel-indexed big-step semantics, Option destructuring, confinement lemma, two-run relation, default decreases, type system, information flow [R53]
// GOAL
//   Why a Volpano-Smith-Irvine security type system stops a program from leaking secrets into
//   public variables, directly (l := h) or through a branch (if h then l := 1 else l := 0).
//   Levels: Low (public) and High (secret). Join(a, b) is High when either is; Flows(a, b) says
//   data at level a may go to level b (all but High to Low). G gives each variable its level, and
//   a Store gives each variable an int (Store = string -> int). An Exp is a constant N(k), a
//   variable V(x), Plus(a, b) or Lt(a, b) (1 if a < b, else 0); Eval(e, s) is its value in s, and
//   Lv(G, e) is the Join of the levels of its variables (Low for a constant). A Cmd is Skip,
//   Assign(x, e), Seq(c1, c2), If(b, c1, c2) (c1 when b is nonzero) or While(b, body) (repeat
//   body while b is nonzero). Exec(c, s, fuel) runs c from s, and Exec(...) == Some(t) means the
//   run finished in t. Fuel is not a shared budget: each While pass costs one unit, and the body
//   and the rest of that loop run with fuel - 1; both parts of a Seq and the branch of an If get
//   the same fuel as the whole. A run whose loops need more passes returns None.
//   Typed(G, pc, c): c is well typed when the guards that decide whether it runs
//   at all are at most pc. An assignment x := e needs Join(pc, Lv(G, e)) to flow to G(x), and
//   the branches of an If and the body of a While are typed at Join(pc, level of the guard).
//   LowEq(G, s1, s2): the two stores agree on every Low variable. Prove Noninterference: a
//   command typed at pc = Low, run with the same fuel from two low-equivalent stores, ends in
//   low-equivalent stores whenever both runs finish. The attacker picks the High variables of
//   both starting stores (any values; the Low ones agree) and reads the Low variables at the end.
//   It is termination-insensitive: a run that returns None is not compared, so a leak through
//   (non)termination is not ruled out. Everything is ghost: you write proofs only, and may add
//   helper lemmas outside the spec. The milestones below are optional. EvalLow carries
//   {:induction false}: Dafny would prove it by itself, and the attribute leaves the induction
//   to you.
//
// GUIDE
//   Entries R1–R4 and W1: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used.

/* SKELETON · Noninterference
  1. EvalLow (milestone): a Low expression has the same value in two low-equivalent stores.
     Structural induction: match on the expression, one call per subexpression.               R1
  2. Confine (milestone): a command typed at High leaves every Low variable as it was (its
     start and end stores are low-equivalent). Induction on the command and the fuel: match
     on the command. Seq: the middle store is the first part's result (its .val); call Confine
     on both parts. If: call it on the branch the guard picks. While with a nonzero guard: call
     it on the body's run and on the rest of the loop, both with one unit less fuel. No
     decreases clause is needed: the stores are functions, which Dafny's default measure
     leaves out, so the measure is the command, then the fuel.                      R2, R3, W1
  3. NIHigh (milestone): two runs of a command typed at High end low-equivalent. Confine on
     each run, then the verifier chains the three LowEq facts by itself.                  R4, W1
  4. Noninterference, by the same induction as Confine with two runs (its frozen signature
     has no decreases; the default measure of step 2 is what it gets): match on the command.
       Assign: call EvalLow only when the target variable is Low (that is when its requires
       holds); a High target needs nothing.
       Seq: name both middle stores, one per run; call Noninterference on both parts.         R2
       If and While: test the guard's level FIRST.
         High: the two runs may take different branches, so no recursive call relates
         them. A milestone about High-typed code applies to the whole command: it, not
         only its branches, is typed at High (the verifier sees that by itself).           W1
         Low: EvalLow on the guard BEFORE any recursive call, so that both runs take the same
         branch; then as in Confine, with two runs.                                     R1, R2
  Checkpoints, each a step deleted from the solution. The empty body: "a postcondition could
  not be proved on this return path" at its opening brace, related location the ensures (and
  inside LowEq). An empty Assign case: the same error at that case. EvalLow on the
  assignment without the level test: "a precondition for this call could not be proved",
  related location EvalLow's requires.
  If with a Low guard, without the EvalLow call or with it after the recursive calls: "a
  precondition for this call could not be proved" at both recursive calls, related location
  the requires about the second run's Exec.
  While with a Low guard, without the EvalLow call: three errors. "a postcondition could not
  be proved on this return path" at the if on the guard; "destructor 'val' can only be
  applied to datatype values constructed by 'Some'" at the line naming the two middle stores;
  and the precondition error (related location the second run's Exec) at the call on the
  rest of the loop only. With EvalLow after the calls: the last two of these.
  A High guard handled like a Low one (recursive calls on the branches or the body): "a
  precondition for this call could not be proved" at the first recursive call only (the If's
  call on c1, the While's call on the body), several times, related locations the Typed
  requires with a proposition inside Typed's cases (in the If, once more with the second
  run's Exec); in the While also the destructor error at the line naming the middle stores.
  A While with a Low guard and no call on the body: the precondition error at the call on the
  rest of the loop, related location the LowEq requires; no call on the rest: the
  postcondition error at the if. Seq with only the call on the second part: the precondition
  error there, related location the LowEq requires.
  In Confine: `decreases c` gives "decreases clause might not decrease" at the call on the
  rest of the loop, and `decreases fuel` the same at the call on Seq's first part and at both
  If calls; an If that calls Confine on both branches gives "a precondition for this call
  could not be proved" at both calls. In EvalLow, one call missing: the postcondition error at
  that case. NIHigh with only one Confine call: the postcondition error at its opening brace.
  (Measured with dafny verify; ./check may print fewer errors than it counts.)
*/

// BEGIN SPEC
datatype Option<T> = None | Some(val: T)

datatype Level = Low | High

ghost function Join(a: Level, b: Level): Level
{
  if a == High || b == High then High else Low
}

ghost predicate Flows(a: Level, b: Level)
{
  a == Low || b == High
}

type Store = string -> int

datatype Exp = N(k: int) | V(x: string) | Plus(a: Exp, b: Exp) | Lt(a: Exp, b: Exp)

datatype Cmd =
  | Skip
  | Assign(x: string, e: Exp)
  | Seq(c1: Cmd, c2: Cmd)
  | If(b: Exp, c1: Cmd, c2: Cmd)
  | While(b: Exp, body: Cmd)

ghost function Eval(e: Exp, s: Store): int
{
  match e
  case N(k) => k
  case V(x) => s(x)
  case Plus(a, b) => Eval(a, s) + Eval(b, s)
  case Lt(a, b) => if Eval(a, s) < Eval(b, s) then 1 else 0
}

ghost function Upd(s: Store, x: string, v: int): Store
{
  y => if y == x then v else s(y)
}

ghost function Exec(c: Cmd, s: Store, fuel: nat): Option<Store>
  decreases fuel, c
{
  match c
  case Skip => Some(s)
  case Assign(x, e) => Some(Upd(s, x, Eval(e, s)))
  case Seq(c1, c2) =>
    (match Exec(c1, s, fuel)
     case None => None
     case Some(u) => Exec(c2, u, fuel))
  case If(b, c1, c2) => if Eval(b, s) != 0 then Exec(c1, s, fuel) else Exec(c2, s, fuel)
  case While(b, body) =>
    if Eval(b, s) == 0 then Some(s)
    else if fuel == 0 then None
    else
      (match Exec(body, s, fuel - 1)
       case None => None
       case Some(u) => Exec(While(b, body), u, fuel - 1))
}

ghost function Lv(G: string -> Level, e: Exp): Level
  decreases e
{
  match e
  case N(_) => Low
  case V(x) => G(x)
  case Plus(a, b) => Join(Lv(G, a), Lv(G, b))
  case Lt(a, b) => Join(Lv(G, a), Lv(G, b))
}

ghost predicate Typed(G: string -> Level, pc: Level, c: Cmd)
  decreases c
{
  match c
  case Skip => true
  case Assign(x, e) => Flows(Join(pc, Lv(G, e)), G(x))
  case Seq(c1, c2) => Typed(G, pc, c1) && Typed(G, pc, c2)
  case If(b, c1, c2) => Typed(G, Join(pc, Lv(G, b)), c1) && Typed(G, Join(pc, Lv(G, b)), c2)
  case While(b, body) => Typed(G, Join(pc, Lv(G, b)), body)
}

ghost predicate LowEq(G: string -> Level, s1: Store, s2: Store)
{
  forall x :: G(x) == Low ==> s1(x) == s2(x)
}

lemma Noninterference(G: string -> Level, c: Cmd, s1: Store, s2: Store, fuel: nat, t1: Store, t2: Store)
  requires Typed(G, Low, c) && LowEq(G, s1, s2)
  requires Exec(c, s1, fuel) == Some(t1) && Exec(c, s2, fuel) == Some(t2)
  ensures LowEq(G, t1, t2)
// END SPEC
{
  match c
  case Skip =>
  case Assign(x, e) =>
    if G(x) == Low { EvalLow(G, e, s1, s2); }
  case Seq(c1, c2) =>
    var u1, u2 := Exec(c1, s1, fuel).val, Exec(c1, s2, fuel).val;
    Noninterference(G, c1, s1, s2, fuel, u1, u2);
    Noninterference(G, c2, u1, u2, fuel, t1, t2);
  case If(b, c1, c2) =>
    if Lv(G, b) == High {
      // WHY: the runs may take different branches; c itself is typed at High, so both are confined
      NIHigh(G, c, s1, s2, fuel, t1, t2);
    } else {
      // WHY: before the calls: with the guard equal in both runs, both take the same branch
      EvalLow(G, b, s1, s2);
      if Eval(b, s1) != 0 {
        Noninterference(G, c1, s1, s2, fuel, t1, t2);
      } else {
        Noninterference(G, c2, s1, s2, fuel, t1, t2);
      }
    }
  case While(b, body) =>
    if Lv(G, b) == High {
      NIHigh(G, c, s1, s2, fuel, t1, t2);
    } else {
      EvalLow(G, b, s1, s2);
      if Eval(b, s1) != 0 {
        var u1, u2 := Exec(body, s1, fuel - 1).val, Exec(body, s2, fuel - 1).val;
        Noninterference(G, body, s1, s2, fuel - 1, u1, u2);
        Noninterference(G, c, u1, u2, fuel - 1, t1, t2);
      }
    }
}

// MILESTONE (optional: change or delete)
// A Low expression reads only Low variables, so two low-equivalent stores give it one value.
// match e; one call per subexpression of Plus and Lt.
lemma {:induction false} EvalLow(G: string -> Level, e: Exp, s1: Store, s2: Store)
  requires LowEq(G, s1, s2) && Lv(G, e) == Low
  ensures Eval(e, s1) == Eval(e, s2)
{
  match e
  case N(_) =>
  case V(_) =>
  case Plus(a, b) =>
    EvalLow(G, a, s1, s2);
    EvalLow(G, b, s1, s2);
  case Lt(a, b) =>
    EvalLow(G, a, s1, s2);
    EvalLow(G, b, s1, s2);
}

// MILESTONE (optional: change or delete)
// Confinement: code typed at High (it runs under a secret guard) writes no Low variable.
// match c; name each intermediate store with .val; calls on the parts, on the branch taken,
// and on the loop's body and rest.
lemma Confine(G: string -> Level, c: Cmd, s: Store, fuel: nat, t: Store)
  requires Typed(G, High, c) && Exec(c, s, fuel) == Some(t)
  ensures LowEq(G, s, t)
{
  match c
  case Skip =>
  case Assign(_, _) =>
  case Seq(c1, c2) =>
    var u := Exec(c1, s, fuel).val;
    Confine(G, c1, s, fuel, u);
    Confine(G, c2, u, fuel, t);
  case If(b, c1, c2) =>
    if Eval(b, s) != 0 {
      Confine(G, c1, s, fuel, t);
    } else {
      Confine(G, c2, s, fuel, t);
    }
  case While(b, body) =>
    if Eval(b, s) != 0 {
      var u := Exec(body, s, fuel - 1).val;
      Confine(G, body, s, fuel - 1, u);
      Confine(G, c, u, fuel - 1, t);
    }
}

// MILESTONE (optional: change or delete)
// Two runs of High-typed code end low-equivalent: each run keeps its start's Low variables.
lemma NIHigh(G: string -> Level, c: Cmd, s1: Store, s2: Store, fuel: nat, t1: Store, t2: Store)
  requires Typed(G, High, c) && LowEq(G, s1, s2)
  requires Exec(c, s1, fuel) == Some(t1) && Exec(c, s2, fuel) == Some(t2)
  ensures LowEq(G, t1, t2)
{
  Confine(G, c, s1, fuel, t1);
  Confine(G, c, s2, fuel, t2);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. A secret guard can send the two runs down different branches, so no induction hypothesis
    relates them there. Instead show that code under a secret guard writes no Low variable at
    all (Confine, W1's Keep), and use it on both runs (R4). Everywhere else the two runs move
    in lockstep, and the proof is an induction on the command and the fuel (R2, R3).
H2. EvalLow: match e, calls on a and b (R1). Confine: match c; Seq calls on c1 from s and on
    c2 from the middle store Exec(c1, s, fuel).val (R2); While: on body and on c itself with
    fuel - 1. NIHigh: Confine on each run. Noninterference: as W1's Same, but If and While
    first test Lv(G, b) == High (then NIHigh on c itself); otherwise EvalLow(G, b, s1, s2) and
    the recursive calls.
H3. Noninterference, the While case:
      if Lv(G, b) == High { NIHigh(G, c, s1, s2, fuel, t1, t2); }
      else {
        EvalLow(G, b, s1, s2);
        if Eval(b, s1) != 0 {
          var u1, u2 := Exec(body, s1, fuel - 1).val, Exec(body, s2, fuel - 1).val;
          Noninterference(G, body, s1, s2, fuel - 1, u1, u2);
          Noninterference(G, c, u1, u2, fuel - 1, t1, t2);
        } }
    Assign:  if G(x) == Low { EvalLow(G, e, s1, s2); }
*/
