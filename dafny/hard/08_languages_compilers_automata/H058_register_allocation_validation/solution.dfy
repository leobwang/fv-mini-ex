// H058 | Validating a register allocation | 50-80 min | translation validation, simulation through a renaming, compiled bounded quantifier, witness with :|, index shifting, forall statement
// GOAL
//   A straight-line language (as in M097 and M098): four variables Var = X | Y | Z | W;
//   expressions AExp built from constants N(n), variables V(v), Plus(a, b) and Times(a, b); a
//   State gives every variable an unbounded int (Get(s, v) reads it, Upd(s, v, n) writes n into
//   v; no overflow, nothing can fail). Eval(e, s) is e's value in s and FV(e) its variables;
//   EvalAgree (E100) is given, proved. A program is a seq<Instr> of assignments Asgn(x, e),
//   "x := e", run from the front by Run(code, s). Live(code, out) is the backward liveness
//   analysis: the variables whose values before code can matter for the variables in out after
//   it. The machine has two registers Reg = R0 | R1 and a register state RState(r0, r1) (RGet
//   reads a register, RUpd writes one); RExp, REval, RInstr = RAsgn(dst, e) and RRun copy AExp,
//   Eval, Instr and Run with registers in place of variables. A register allocation
//   alloc: Var -> Reg puts each variable in a register (several may share one); Rename(code,
//   alloc) is the compiled program, every variable v replaced by alloc(v). Two ways to go wrong.
//   Shares(code, out, alloc, k, u, v): two different variables u, v, both live at point k
//   (before instruction k; point |code| is the end), sit in one register, which cannot hold
//   both values. Clobbers(code, out, alloc, i, v): instruction i writes the register of a
//   variable v other than its own target while v is still live after it, so v's value is lost.
//   NoClash: neither ever happens. Write Check(code, out, alloc), a validator that can run: its
//   Verdict is Ok when alloc is clash-free, otherwise Shared(k) or Clobber(i) naming a point or
//   an instruction where it fails. Prove CheckCorrect (each answer means what it says) and
//   AllocSound: under NoClash, if the register state p holds every variable live at the start
//   (RegAgree(s, p, alloc, L): RGet(p, alloc(v)) == Get(s, v) for every v in L), then after both
//   programs it holds every variable of out. No Shares at point 0 is what lets such a p exist
//   for every s (with X and Y, both live at the start, in one register, p could hold both only
//   when s.x == s.y). Shares, Clobbers and NoClash are ghost: Check cannot call them. Every
//   lemma here carries {:induction false}, so Dafny does no induction of its own and you write
//   each recursive call; give any lemma you add the attribute too.
//
// GUIDE
//   Entries R1–R4, W1 and W2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each spec region below with a hole has a SKELETON: the order in which those entries are used.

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
// Given (E100's proof), not a hole. Its shape is the model for the milestone EvalRename.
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

/* SKELETON · Check
  1. First the point before code: are two different variables u, v of Live(code, out) kept in
     one register (alloc(u) == alloc(v))? Check must run, so the test cannot call Shares
     (ghost). Write the quantifier yourself, bounded by the set:
       exists u, v | u in Live(code, out) && v in Live(code, out) :: …
     If so: Shared(0). This test comes before the empty case: the end is a point too.          R1
  2. Then the empty program has nothing left to check: Ok.
  3. Otherwise test the first instruction x := e (x is code[0].x): is a variable v live after
     it (in Live(code[1..], out)), other than x, kept in x's register (alloc(v) == alloc(x))?
     The same kind of quantifier, exists v | v in Live(code[1..], out) :: …. If so: Clobber(0).  R1, W1
  4. If not, Check the rest and shift its answer by one: Ok stays Ok, Shared(k) becomes
     Shared(k + 1), Clobber(i) becomes Clobber(i + 1), by a match on the recursive result as in
     FirstNeg.                                                                                 W1
  5. Optional test, after Check's body (Dafny ignores declaration order). X := 3; Y := 4;
     Z := X + Y; W := Z * Y with out = {W} fits in two registers:
       lemma Test()
         ensures Check([Asgn(X, N(3)), Asgn(Y, N(4)), Asgn(Z, Plus(V(X), V(Y))),
                        Asgn(W, Times(V(Z), V(Y)))], {W}, v => if v == Y then R1 else R0) == Ok
         ensures Check([Asgn(X, N(3)), Asgn(Y, N(4)), Asgn(Z, Plus(V(X), V(Y))),
                        Asgn(W, Times(V(Z), V(Y)))], {W}, v => if v == X then R0 else R1) == Clobber(2)
         ensures Check([Asgn(Z, Plus(V(X), V(Y)))], {Z}, v => if v == Z then R1 else R0) == Shared(0)
       {
         var code := [Asgn(X, N(3)), Asgn(Y, N(4)), Asgn(Z, Plus(V(X), V(Y))), Asgn(W, Times(V(Z), V(Y)))];
         assert Live(code[3..], {W}) == {Z, Y};
         assert Live(code[2..], {W}) == {X, Y};
         assert Live(code[1..], {W}) == {X};
         assert Live(code, {W}) == {};
         assert Live([Asgn(Z, Plus(V(X), V(Y)))], {Z}) == {X, Y};
       }
     The second allocation fails at Z := X + Y, which writes R1 while Y, also in R1, is still
     live. The third puts X and Y, both live at the start, in R0: the compiled R1 := R0 + R0
     would compute 2 * x. With an empty body the verifier runs out of resources (and the
     third ensures alone fails); the live sets, asserted as above, let it evaluate Check
     (measured with the solution's Check). This test is not part of the spec.
  Checkpoints. The test of step 3 written as exists v :: Clobbers(code, out, alloc, 0, v):
  rejected before verification, "a call to a ghost predicate is allowed only in specification
  contexts". Clobber(i) instead of Clobber(i + 1): with the solution's CheckCorrect, one error,
  "a postcondition could not be proved on this return path", at `case Clobber(j) =>` in
  CheckCorrect, related location its third ensures; the Test above fails as well. Shared(k)
  instead of Shared(k + 1): the same at `case Shared(k) =>`, related location the second ensures.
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

datatype Reg = R0 | R1

datatype RExp = RN(n: int) | RV(r: Reg) | RPlus(a: RExp, b: RExp) | RTimes(a: RExp, b: RExp)

datatype RState = RState(r0: int, r1: int)

function RGet(p: RState, r: Reg): int
{
  match r
  case R0 => p.r0
  case R1 => p.r1
}

function RUpd(p: RState, r: Reg, n: int): RState
{
  match r
  case R0 => p.(r0 := n)
  case R1 => p.(r1 := n)
}

function REval(e: RExp, p: RState): int
{
  match e
  case RN(n) => n
  case RV(r) => RGet(p, r)
  case RPlus(a, b) => REval(a, p) + REval(b, p)
  case RTimes(a, b) => REval(a, p) * REval(b, p)
}

datatype RInstr = RAsgn(dst: Reg, e: RExp)

function RRun(code: seq<RInstr>, p: RState): RState
{
  if |code| == 0 then p else RRun(code[1..], RUpd(p, code[0].dst, REval(code[0].e, p)))
}

function RenameE(e: AExp, alloc: Var -> Reg): RExp
{
  match e
  case N(n) => RN(n)
  case V(v) => RV(alloc(v))
  case Plus(a, b) => RPlus(RenameE(a, alloc), RenameE(b, alloc))
  case Times(a, b) => RTimes(RenameE(a, alloc), RenameE(b, alloc))
}

function Rename(code: seq<Instr>, alloc: Var -> Reg): seq<RInstr>
{
  if |code| == 0 then [] else [RAsgn(alloc(code[0].x), RenameE(code[0].e, alloc))] + Rename(code[1..], alloc)
}

ghost predicate Clobbers(code: seq<Instr>, out: set<Var>, alloc: Var -> Reg, i: int, v: Var)
{
  0 <= i < |code| && v in Live(code[i + 1..], out) && v != code[i].x && alloc(v) == alloc(code[i].x)
}

ghost predicate Shares(code: seq<Instr>, out: set<Var>, alloc: Var -> Reg, k: int, u: Var, v: Var)
{
  0 <= k <= |code| && u in Live(code[k..], out) && v in Live(code[k..], out) && u != v && alloc(u) == alloc(v)
}

ghost predicate NoClash(code: seq<Instr>, out: set<Var>, alloc: Var -> Reg)
{
  (forall k, u, v :: !Shares(code, out, alloc, k, u, v)) && (forall i, v :: !Clobbers(code, out, alloc, i, v))
}

datatype Verdict = Ok | Shared(at: nat) | Clobber(at: nat)

function Check(code: seq<Instr>, out: set<Var>, alloc: Var -> Reg): Verdict
// END SPEC
{
  if exists u, v | u in Live(code, out) && v in Live(code, out) :: u != v && alloc(u) == alloc(v) then Shared(0)
  else if |code| == 0 then Ok
  else if exists v | v in Live(code[1..], out) :: v != code[0].x && alloc(v) == alloc(code[0].x) then Clobber(0)
  else match Check(code[1..], out, alloc)
       case Ok => Ok
       case Shared(k) => Shared(k + 1)
       case Clobber(i) => Clobber(i + 1)
}

/* SKELETON · CheckCorrect
  1. Split exactly as Check does, with the same tests as ifs. First
       if exists u, v | u in Live(code, out) && v in Live(code, out) :: u != v && alloc(u) == alloc(v)
     Test true: Check returned Shared(0). Name the pair the test found, var u, v :| …, and
     assert the witness, Shares(code, out, alloc, 0, u, v).                                    R2
  2. Otherwise, under if |code| > 0 (the empty program needs no step), call CheckCorrect on
     code[1..] first (M097's shape). The three ensures then hold for the rest.                 W1
  3. The instruction test, as an if:
       if exists v | v in Live(code[1..], out) :: v != code[0].x && alloc(v) == alloc(code[0].x)
     Test true: Check returned Clobber(0). var v :| …, then assert Clobbers(code, out, alloc, 0, v). R2, W1
  4. Test false: match Check(code[1..], out, alloc).
       Ok:         NoClash(code, out, alloc) by two forall statements, over k, u, v and over
                   i, v, whose bodies mention the instance about code[1..] at k - 1 and at i - 1
                   (point k of code is point k - 1 of code[1..]). No case split: point 0 and
                   instruction 0 are ruled out by the failed tests, and index -1 is false.     R3, W1
       Shared(k):  take the pair the recursive call promises, var u, v :| Shares(code[1..], out,
                   alloc, k, u, v);, then assert the instance about code at k + 1.             R2, R3, W1
       Clobber(j): the same with var v :| Clobbers(code[1..], out, alloc, j, v); and j + 1.    R2, R3, W1
  Checkpoints. An empty body: four errors, "a postcondition could not be proved on this return
  path", at the opening brace: two for the first ensures (related locations NoClash's two
  halves, `(forall k, u, v` at column 3 and `(forall i, v` at column 61), one for each other
  ensures. Without the witness assert of step 1: one such error at the first `if exists` line,
  related location the second ensures; without the one of step 3, the same at the second
  `if exists` line, related location the third ensures. Without either mention in the Ok case:
  one error, "possible violation of postcondition of forall statement", at that forall.
  Without the assert in the Shared or the Clobber case: the postcondition error at that `case`.
  Without the recursive call: five errors, among them "cannot establish the existence of LHS
  values that satisfy the such-that predicate" at the Shared case's var u, v :| line.
*/

// BEGIN SPEC
lemma {:induction false} CheckCorrect(code: seq<Instr>, out: set<Var>, alloc: Var -> Reg)
  ensures Check(code, out, alloc) == Ok ==> NoClash(code, out, alloc)
  ensures Check(code, out, alloc).Shared? ==> exists u, v :: Shares(code, out, alloc, Check(code, out, alloc).at, u, v)
  ensures Check(code, out, alloc).Clobber? ==> exists v :: Clobbers(code, out, alloc, Check(code, out, alloc).at, v)
// END SPEC
{
  if exists u, v | u in Live(code, out) && v in Live(code, out) :: u != v && alloc(u) == alloc(v) {
    var u, v :| u in Live(code, out) && v in Live(code, out) && u != v && alloc(u) == alloc(v);
    assert Shares(code, out, alloc, 0, u, v);
  } else if |code| > 0 {
    CheckCorrect(code[1..], out, alloc);
    if exists v | v in Live(code[1..], out) :: v != code[0].x && alloc(v) == alloc(code[0].x) {
      var v :| v in Live(code[1..], out) && v != code[0].x && alloc(v) == alloc(code[0].x);
      assert Clobbers(code, out, alloc, 0, v);
    } else {
      match Check(code[1..], out, alloc)
      case Ok =>
        forall k, u, v ensures !Shares(code, out, alloc, k, u, v) {
          assert !Shares(code[1..], out, alloc, k - 1, u, v);
        }
        forall i, v ensures !Clobbers(code, out, alloc, i, v) {
          assert !Clobbers(code[1..], out, alloc, i - 1, v);
        }
      case Shared(k) =>
        var u, v :| Shares(code[1..], out, alloc, k, u, v);
        assert Shares(code, out, alloc, k + 1, u, v);
      case Clobber(j) =>
        var v :| Clobbers(code[1..], out, alloc, j, v);
        assert Clobbers(code, out, alloc, j + 1, v);
    }
  }
}

/* SKELETON · AllocSound
  Prove the milestones first; they sit after AllocSound's body.
  1. EvalRename: e has the same value in s as its renamed copy in p, when p holds every variable
     of e. The shape of EvalAgree's given proof: match e, two recursive calls in Plus and Times. E100
  2. NoClashTail: no clash in code gives no clash in code[1..]. Two forall statements, one per
     half of NoClash, whose bodies mention the instance about code at k + 1 and at i + 1.      R3
  3. StepSim: one instruction keeps the simulation. Name x := e; the states after it are
     Upd(s, x, Eval(e, s)) and RUpd(p, alloc(x), REval(RenameE(e, alloc), p)). Call EvalRename
     on e (its requires holds by itself: FV(e) is part of Live(code, out)). Then a forall
     statement over v in Live(code[1..], out) with the RGet/Get equation at v as its ensures:
       v == x: both sides are the new value, equal by EvalRename;
       v != x: writing alloc(x) leaves alloc(v) alone only if alloc(v) != alloc(x) (R4), and
               that fact sits inside NoClash. Mention !Clobbers(code, out, alloc, 0, v): for
               v != x it gives alloc(v) != alloc(x). (That v is in Live(code, out), so that
               the requires about p applies to v, the verifier finds by itself.) The mention
               is harmless for v == x, so it needs no if.                                      R4, W2
  4. AllocSound: induction on code. Under if |code| > 0, StepSim and NoClashTail give the two
     requires of the call on code[1..] at the two new states (not at s and p). RRun(Rename(code,
     alloc), p) unfolds to the renamed rest from the new register state by itself.            W2
  Checkpoints. An empty AllocSound: one error, "a postcondition could not be proved on this
  return path", at the opening brace, related location RegAgree's forall. Without the StepSim
  call: one error, "a precondition for this call could not be proved", at the recursive call,
  related location the requires with RegAgree; without the NoClashTail call, two such errors,
  related location the requires with NoClash and one half of NoClash each. The call at s and
  p: two errors, the precondition error about RegAgree and the postcondition error at
  `if |code| > 0 {`. In StepSim, without the EvalRename call or without the mention: one error,
  "possible violation of postcondition of forall statement", at the `==` of the forall's
  ensures. With if v != x { assert v in Live(code, out); } in place of the mention, that
  assert passes and the same error stays; if v != x { assert alloc(v) != alloc(x); } fails,
  "assertion might not hold". In NoClashTail, a mention at k or i in place of k + 1 or i + 1:
  that error at its forall line.
*/

// BEGIN SPEC
predicate RegAgree(s: State, p: RState, alloc: Var -> Reg, L: set<Var>)
{
  forall v :: v in L ==> RGet(p, alloc(v)) == Get(s, v)
}

lemma {:induction false} AllocSound(code: seq<Instr>, out: set<Var>, alloc: Var -> Reg, s: State, p: RState)
  requires NoClash(code, out, alloc)
  requires RegAgree(s, p, alloc, Live(code, out))
  ensures RegAgree(Run(code, s), RRun(Rename(code, alloc), p), alloc, out)
// END SPEC
{
  if |code| > 0 {
    var x, e := code[0].x, code[0].e;
    StepSim(code, out, alloc, s, p);
    NoClashTail(code, out, alloc);
    AllocSound(code[1..], out, alloc, Upd(s, x, Eval(e, s)), RUpd(p, alloc(x), REval(RenameE(e, alloc), p)));
  }
}

// MILESTONE (optional: change or delete)
lemma {:induction false} EvalRename(e: AExp, alloc: Var -> Reg, s: State, p: RState)
  requires RegAgree(s, p, alloc, FV(e))
  ensures REval(RenameE(e, alloc), p) == Eval(e, s)
{
  match e
  case N(_) =>
  case V(_) =>
  case Plus(a, b) =>
    EvalRename(a, alloc, s, p);
    EvalRename(b, alloc, s, p);
  case Times(a, b) =>
    EvalRename(a, alloc, s, p);
    EvalRename(b, alloc, s, p);
}

// MILESTONE (optional: change or delete)
lemma {:induction false} NoClashTail(code: seq<Instr>, out: set<Var>, alloc: Var -> Reg)
  requires |code| > 0 && NoClash(code, out, alloc)
  ensures NoClash(code[1..], out, alloc)
{
  forall k, u, v ensures !Shares(code[1..], out, alloc, k, u, v) {
    assert !Shares(code, out, alloc, k + 1, u, v);
  }
  forall i, v ensures !Clobbers(code[1..], out, alloc, i, v) {
    assert !Clobbers(code, out, alloc, i + 1, v);
  }
}

// MILESTONE (optional: change or delete)
lemma {:induction false} StepSim(code: seq<Instr>, out: set<Var>, alloc: Var -> Reg, s: State, p: RState)
  requires |code| > 0 && NoClash(code, out, alloc) && RegAgree(s, p, alloc, Live(code, out))
  ensures RegAgree(Upd(s, code[0].x, Eval(code[0].e, s)),
                   RUpd(p, alloc(code[0].x), REval(RenameE(code[0].e, alloc), p)), alloc, Live(code[1..], out))
{
  var x, e := code[0].x, code[0].e;
  EvalRename(e, alloc, s, p);
  forall v | v in Live(code[1..], out)
    ensures RGet(RUpd(p, alloc(x), REval(RenameE(e, alloc), p)), alloc(v)) == Get(Upd(s, x, Eval(e, s)), v)
  {
    assert !Clobbers(code, out, alloc, 0, v);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Check tests the point before code, then code[0], each with a compiled exists over a live set
    (R1), and otherwise recurses and shifts the answer (W1). CheckCorrect follows Check's case
    split (W1): a witness with :| plus an assert (R2), and the hypothesis about code[1..] at a
    shifted index (R3).
H2. AllocSound is an induction on code, with the call at the two states after the first
    instruction. Its requires there are the milestones: NoClashTail (R3, once per half of
    NoClash), and StepSim, a forall statement over Live(code[1..], out) with EvalRename for the
    new value and the Clobbers instance at (0, v) for every other variable (R4, W2). EvalRename
    has EvalAgree's shape.
H3. Check:       if exists u, v | u in Live(code, out) && v in Live(code, out) :: u != v && alloc(u) == alloc(v)
                 then Shared(0)
                 else if |code| == 0 then Ok
                 else if exists v | v in Live(code[1..], out) :: v != code[0].x && alloc(v) == alloc(code[0].x)
                 then Clobber(0)
                 else match Check(code[1..], out, alloc)
                      case Ok => Ok case Shared(k) => Shared(k + 1) case Clobber(i) => Clobber(i + 1)
    CheckCorrect, point 0:   var u, v :| …; assert Shares(code, out, alloc, 0, u, v);
                  Ok:        forall k, u, v ensures !Shares(code, out, alloc, k, u, v) {
                               assert !Shares(code[1..], out, alloc, k - 1, u, v); }
                             and the same for Clobbers at i - 1
                  Shared(k): var u, v :| Shares(code[1..], out, alloc, k, u, v);
                             assert Shares(code, out, alloc, k + 1, u, v);
    NoClashTail:  forall k, u, v ensures !Shares(code[1..], out, alloc, k, u, v) {
                    assert !Shares(code, out, alloc, k + 1, u, v); }
                  and the same for Clobbers at i + 1
    StepSim:      EvalRename(e, alloc, s, p); and in the forall's body
                  assert !Clobbers(code, out, alloc, 0, v);
    AllocSound:   StepSim(code, out, alloc, s, p); NoClashTail(code, out, alloc);
                  AllocSound(code[1..], out, alloc, Upd(s, x, Eval(e, s)),
                             RUpd(p, alloc(x), REval(RenameE(e, alloc), p)));
*/
