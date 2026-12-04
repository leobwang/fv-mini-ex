// H057 | Verification-condition generator | 45-90 min | predicate transformers, lambdas, ghost predicates over states, induction on fuel and command, loop invariants
// GOAL
//   IMP is the language of M096: four int variables X, Y, R, I in a State (Get reads one, Upd(s,
//   v, n) sets one to n), arithmetic and boolean expressions (Eval, BEval), commands Com, and the
//   fuel interpreter Exec(c, s, fuel): Some(s2) = the run finished in s2, None = out of fuel.
//   Option is declared here (no standard library); values are unbounded ints. An assertion Assn
//   is a condition on states, State -> bool. Each While carries its loop invariant inv.
//   Wp(c, Q) is the precondition computed from the invariants (the weakest precondition for
//   loop-free code): a start state meeting it ends in a state meeting Q when c finishes, if
//   every loop invariant is right. It works backwards (Assign puts the new state into Q) and
//   stops at a loop: Wp of a While is its invariant, which is enough but need not be weakest.
//   VC(c, Q) is the verification condition: for every loop, for every state, inv with a true
//   test gives Wp(body, inv) (the body keeps inv), and inv with a false test gives the loop's
//   postcondition. VC is a ghost predicate because it quantifies over all states.
//   Prove (1) Sound: VC(c, Q), Wp(c, Q) at the start and a finished run give Q at the end
//   (partial correctness: nothing about runs that do not finish). Sound carries
//   {:induction false}: Dafny's automatic induction would otherwise close some cases (the If
//   case) by itself, so your proof makes every recursive call. Write no lemma of your own for
//   Sound; its termination measure (decreases) is yours to write. (2) MulProg(inv) is
//   r := 0; i := 0; while i < x (invariant inv) { r := r + y; i := i + 1 }, and Post(x0, y0)
//   says r == x0 * y0. Write MulInv(x0, y0), an invariant that works for every start state with
//   x == x0 >= 0 and y == y0: MulVerified checks it (VC holds, and Wp holds at every such start),
//   and MulCorrect concludes that every finished run multiplies.
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each spec region below with a hole has a SKELETON: the order in which those entries are used.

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

type Assn = State -> bool

function Wp(c: Com, Q: Assn): Assn
{
  match c
  case Skip => Q
  case Assign(x, e) => (s: State) => Q(Upd(s, x, Eval(e, s)))
  case Seq(c1, c2) => Wp(c1, Wp(c2, Q))
  case If(b, c1, c2) => (s: State) => if BEval(b, s) then Wp(c1, Q)(s) else Wp(c2, Q)(s)
  case While(_, inv, _) => inv
}

ghost predicate VC(c: Com, Q: Assn)
{
  match c
  case Skip => true
  case Assign(_, _) => true
  case Seq(c1, c2) => VC(c1, Wp(c2, Q)) && VC(c2, Q)
  case If(_, c1, c2) => VC(c1, Q) && VC(c2, Q)
  case While(b, inv, body) =>
    VC(body, inv)
    && (forall s: State :: inv(s) && BEval(b, s) ==> Wp(body, inv)(s))
    && (forall s: State :: inv(s) && !BEval(b, s) ==> Q(s))
}

const MulBody: Com := Seq(Assign(R, Plus(V(R), V(Y))), Assign(I, Plus(V(I), N(1))))

function MulProg(inv: Assn): Com
{
  Seq(Assign(R, N(0)), Seq(Assign(I, N(0)), While(Less(V(I), V(X)), inv, MulBody)))
}

function Post(x0: int, y0: int): Assn
{
  (s: State) => s.r == x0 * y0
}
// END SPEC

/* SKELETON · Sound
  The same induction as M096's Mono, over the run: the new part is the assertion each recursive
  call is made for. Q is a parameter, and each call chooses it (R2).
  1. Termination: write `decreases fuel, c` on a line of its own between `// END SPEC` and the
     opening brace (M096).
  2. match c, one case per constructor. Skip and Assign need nothing: Wp(c, Q)(s) unfolds to
     Q at the final state by itself (R1).
  3. Seq(c1, c2): name the middle state Exec(c1, s, fuel).value. The first part must establish
     what the second needs, Wp(c2, Q): call Sound on c1 for that assertion, then on c2 for Q
     from the middle state.                                                                  R2
  4. If(b, c1, c2): split on BEval(b, s) and call Sound on the branch the run took, for Q.
  5. While(b, inv, body) with a true test: the run took one pass with fuel - 1. Wp of the loop
     is inv, and VC's first forall turns inv into Wp(body, inv) at s by itself (R3). So the
     body's call is for inv (not Q), from s to its final state; then the call on c itself, for
     Q, from that state. With a false test the run stopped at s, and VC's second forall gives
     Q(s) with no call.                                                                       R2, R3
  Checkpoints. Everything but the decreases line: one error, "cannot prove termination; try
  supplying a decreases clause", at the call on c in the While case. Leaving out the call on c2,
  or the call on c: one error, "a postcondition could not be proved on this return path", at
  `case Seq(c1, c2) =>` or at the `if BEval(b, s) {` of the While case, related location the
  ensures. Leaving out the call on c1, or the body's call: one error, "a precondition for this
  call could not be proved", at the next call, related location `Wp(c, Q)(s)` in the requires.
  Calling c1 for Q instead of Wp(c2, Q) (or the body for Q instead of inv): five errors, all
  "a precondition for this call could not be proved", at that call and the next one.
*/

// BEGIN SPEC
lemma {:induction false} Sound(c: Com, Q: Assn, s: State, fuel: nat, s2: State)
  requires VC(c, Q) && Wp(c, Q)(s) && Exec(c, s, fuel) == Some(s2)
  ensures Q(s2)
// END SPEC
  // WHY: the call on the same While from a new state lowers only the fuel (as in M096).
  decreases fuel, c
{
  match c
  case Skip =>
  case Assign(_, _) =>
  case Seq(c1, c2) =>
    var s1 := Exec(c1, s, fuel).value;
    // WHY: c1 must establish what c2 needs, so its postcondition is Wp(c2, Q), not Q.
    Sound(c1, Wp(c2, Q), s, fuel, s1);
    Sound(c2, Q, s1, fuel, s2);
  case If(b, c1, c2) =>
    if BEval(b, s) {
      Sound(c1, Q, s, fuel, s2);
    } else {
      Sound(c2, Q, s, fuel, s2);
    }
  case While(b, inv, body) =>
    if BEval(b, s) {
      var s1 := Exec(body, s, fuel - 1).value;
      Sound(body, inv, s, fuel - 1, s1);
      Sound(c, Q, s1, fuel - 1, s2);
    }
}

/* SKELETON · MulInv
  An assertion is a lambda: (t: State) => <a condition on t>. Write it as conjuncts, each with
  a job (W1):
    the start values:  the loop never changes x and y, but Post speaks of x0 and y0, so the
                       invariant must say that x and y still ARE x0 and y0;
    the bound:         i does not pass x, so a false test i < x means i == x;
    the progress:      r is what the loop has added so far, in terms of i and y.
  At the exit the bound and the progress give r == x * y, and the start values turn that into
  Post. Test the invariant with MulVerified: a missing or wrong conjunct shows up there.
  Checkpoints. With the solution's MulVerified and milestones, leaving out any one of the
  start-value, bound or progress conjuncts: one error, "a postcondition could not be proved on
  this return path", at MulVerified's opening brace, related location its VC ensures and the
  proposition `VC(c2, Q)` of VC's Seq case (the error does not say which loop clause failed).
  The stub's `true` gives the same error.
*/

// BEGIN SPEC
function MulInv(x0: int, y0: int): Assn
// END SPEC
{
  (t: State) =>
    && t.x == x0
    && t.y == y0
    && t.i <= t.x
    && t.r == t.i * t.y
}

/* SKELETON · MulVerified
  The two ensures are two facts about every state; prove the hard parts as the milestones below
  and collect them with forall statements (R5, W2).
  1. BodyOk: from MulInv and a true test, Wp(MulBody, MulInv(x0, y0)) at t. Wp unfolds through
     the two assignments by itself (R1), but the state after r := r + y must be named: assert
     that the Upd term Wp builds, Upd(t, R, Eval(…, t)), equals t.(r := t.r + t.y). The
     multiplication step (i + 1) * y == i * y + y needs nothing.                             R4, W1
  2. InitOk: from x == x0 >= 0 and y == y0, Wp(MulProg(…), Post(…)) at s. Two assignments
     before the loop: name both states, the second at the state the first built (W3).        R4, W3
  3. MulVerified: a forall statement over t with MulInv and a true test, calling BodyOk, gives
     VC's body clause; VC's exit clause follows with no step. A forall statement over s with
     x == x0 and y == y0, calling InitOk, gives the second ensures.                          R5, W2
  Checkpoints. Without the BodyOk forall statement: one error, "a postcondition could not be
  proved on this return path", at MulVerified's opening brace, related location the VC ensures
  and `VC(c2, Q)` in VC's Seq case. Without the InitOk forall statement: the same error, related
  location the forall ensures. BodyOk without its assert, or InitOk without either of its two:
  that error at the milestone's own opening brace, related location its ensures. These two
  checkpoints need the finished MulInv: with the stub's `true`, every Wp is true, and BodyOk and
  InitOk already verify with empty bodies (the stub reports errors only at Sound, MulVerified
  and MulCorrect). An empty milestone that passes is not done until MulInv is.
*/

// BEGIN SPEC
lemma MulVerified(x0: int, y0: int)
  requires x0 >= 0
  ensures VC(MulProg(MulInv(x0, y0)), Post(x0, y0))
  ensures forall s: State :: s.x == x0 && s.y == y0 ==> Wp(MulProg(MulInv(x0, y0)), Post(x0, y0))(s)
// END SPEC
{
  forall t: State | MulInv(x0, y0)(t) && BEval(Less(V(I), V(X)), t)
    ensures Wp(MulBody, MulInv(x0, y0))(t)
  {
    BodyOk(x0, y0, t);
  }
  forall s: State | s.x == x0 && s.y == y0
    ensures Wp(MulProg(MulInv(x0, y0)), Post(x0, y0))(s)
  {
    InitOk(x0, y0, s);
  }
}

// MILESTONE (optional: change or delete)
lemma BodyOk(x0: int, y0: int, t: State)
  requires MulInv(x0, y0)(t) && BEval(Less(V(I), V(X)), t)
  ensures Wp(MulBody, MulInv(x0, y0))(t)
{
  // WHY: Wp's lambda reads the invariant at the Upd term; naming it lets the fields be computed.
  assert Upd(t, R, Eval(Plus(V(R), V(Y)), t)) == t.(r := t.r + t.y);
}

// MILESTONE (optional: change or delete)
lemma InitOk(x0: int, y0: int, s: State)
  requires x0 >= 0 && s.x == x0 && s.y == y0
  ensures Wp(MulProg(MulInv(x0, y0)), Post(x0, y0))(s)
{
  assert Upd(s, R, Eval(N(0), s)) == s.(r := 0);
  assert Upd(s.(r := 0), I, Eval(N(0), s.(r := 0))) == s.(r := 0, i := 0);
}

/* SKELETON · MulCorrect
  The payoff: the generic theorem applied to the checked program.
  1. MulVerified at the start values s.x and s.y gives VC and Wp at s.
  2. Sound for MulProg(MulInv(s.x, s.y)) and Post(s.x, s.y) gives Post at s2, which is the
     ensures.
  Checkpoints. Without the MulVerified call: two errors, both "a precondition for this call
  could not be proved", at the Sound call, related locations `VC(c, Q)` and `Wp(c, Q)(s)` in
  Sound's requires; the first also points at the proposition `VC(c2, Q)` of VC's Seq case.
  Without the Sound call: "a postcondition could not be proved on this return path", related
  location the ensures.
*/

// BEGIN SPEC
lemma MulCorrect(s: State, fuel: nat, s2: State)
  requires s.x >= 0 && Exec(MulProg(MulInv(s.x, s.y)), s, fuel) == Some(s2)
  ensures s2.r == s.x * s.y
// END SPEC
{
  MulVerified(s.x, s.y);
  Sound(MulProg(MulInv(s.x, s.y)), Post(s.x, s.y), s, fuel, s2);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Sound is M096's induction over the run with one new idea: the assertion is a parameter,
    and each call picks the one its sub-run must establish (R2). MulInv is a lambda; it must
    remember the start values x0 and y0 (W1). The Wp facts need one naming assert per
    assignment (R4), collected over all states with forall statements (R5).
H2. Sound: decreases fuel, c. Seq: Sound on c1 for Wp(c2, Q), then on c2 for Q from the middle
    state. While with a true test: Sound on body for inv, then on c for Q from the body's final
    state (both at fuel - 1). MulInv: x and y are still x0 and y0, i <= x, and r == i * y.
    BodyOk: assert Upd(t, R, Eval(Plus(V(R), V(Y)), t)) == t.(r := t.r + t.y);
H3. Sound, While case:
      if BEval(b, s) { var s1 := Exec(body, s, fuel - 1).value;
                       Sound(body, inv, s, fuel - 1, s1); Sound(c, Q, s1, fuel - 1, s2); }
    MulInv: (t: State) => t.x == x0 && t.y == y0 && t.i <= t.x && t.r == t.i * t.y
    InitOk: assert Upd(s, R, Eval(N(0), s)) == s.(r := 0);
            assert Upd(s.(r := 0), I, Eval(N(0), s.(r := 0))) == s.(r := 0, i := 0);
    MulCorrect: MulVerified(s.x, s.y); then Sound on the program, Post(s.x, s.y), s, fuel, s2.
*/
