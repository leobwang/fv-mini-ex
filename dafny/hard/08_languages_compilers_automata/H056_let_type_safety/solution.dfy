// H056 | Type safety with let-bindings | 45-90 min | Option, small-step semantics, type checker, type safety, substitution lemma, map update, generalized induction, induction on a step count
// GOAL
//   A small typed language with let-bindings. A type Ty is TInt or TBool. A term Tm is Num(n),
//   the integer n; Bool(bv), the boolean bv; Var(name), a variable; Add(a, b), a + b; Lt(a, b),
//   a < b; If(c, thn, els), "if c then thn else els"; or Let(y, e1, e2), "let y = e1 in e2".
//   A context Ctx is a map from variable names to types; map[] is the empty context, so a term
//   typed in map[] is closed. TypeOf(g, t) is the type checker: Some(the type of t in context g),
//   or None when t is ill-typed there. It types Let's body e2 in g[y := T1]: g with y given e1's
//   type T1. IsValue(t): t is a Num or a Bool. Subst(t, x, v) replaces every free Var(x) in t
//   by v. Under a Let that rebinds x it substitutes in e1 only: the inner x shadows the outer
//   one. Values are closed constants, so substituting one never captures a variable.
//   Step(t) is one call-by-value step, left to right: Some(the next term), or None when t is a
//   value or stuck (a variable, Add on a boolean, If on an integer). Let(y, v, e2) with v a value
//   steps to Subst(e2, y, v). Reduce(t, n) takes n steps, or stops early where Step gives None.
//   Option is declared here: the checker runs with no standard library.
//   Prove type safety for closed terms: Progress (a well-typed term that is not a value can
//   step), Preservation (a step keeps the type) and Safety (after any number of steps the term
//   still has its type and is a value or can step: a well-typed term never gets stuck).
//   The three lemmas and the milestones carry {:induction false}: Dafny would otherwise prove
//   Progress with an empty body by automatic induction, so your proofs make every recursive call
//   themselves. Give any lemma of your own {:induction false} too. That is a REVIEW RULE:
//   ./check does not enforce it (a copy of Progress without the attribute, with an empty body,
//   passes ./check), and a solution that breaks it is wrong even when ./check prints PASS.
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each lemma below has a SKELETON: the order in which those entries are used.

/* SKELETON · Progress
  1. Structural induction: match t, one case per constructor. Num and Bool are values; Var has
     no type in map[] (the empty context holds no variable). Nothing to do in the three.
  2. Add(a, b) and Lt(a, b): Step works in a until a is a value, then in b. So: if a is not a
     value, call Progress(a); else if b is not a value, call Progress(b). Each call's requires
     comes from TypeOf(map[], t) unfolding by itself. When both are values, their type TInt
     makes them Nums, and Dafny sees that by itself.                                          R1
  3. If(c, thn, els): only c is stepped in place, so call Progress(c) when c is not a value.
     Let(y, e1, e2): the same with e1. Once e1 is a value the Let steps by substitution
     whatever e2 is, so e2 needs no call (it is not even closed).                             R1
  Checkpoints. An empty body: one error, "a postcondition could not be proved on this return
  path", at the body's opening brace, related location ensures Step(t).Some?. The Add case
  without the call Progress(a): the same error at the empty branch { } of if !IsValue(a). The
  Let case without its call: the same error at its empty branch.
*/

// BEGIN SPEC
datatype Option<T> = None | Some(value: T)

datatype Ty = TInt | TBool

datatype Tm =
  | Num(n: int)
  | Bool(bv: bool)
  | Var(name: string)
  | Add(a: Tm, b: Tm)
  | Lt(a: Tm, b: Tm)
  | If(c: Tm, thn: Tm, els: Tm)
  | Let(y: string, e1: Tm, e2: Tm)

type Ctx = map<string, Ty>

function TypeOf(g: Ctx, t: Tm): Option<Ty>
  decreases t
{
  match t
  case Num(_) => Some(TInt)
  case Bool(_) => Some(TBool)
  case Var(x) => if x in g then Some(g[x]) else None
  case Add(a, b) =>
    if TypeOf(g, a) == Some(TInt) && TypeOf(g, b) == Some(TInt) then Some(TInt) else None
  case Lt(a, b) =>
    if TypeOf(g, a) == Some(TInt) && TypeOf(g, b) == Some(TInt) then Some(TBool) else None
  case If(c, thn, els) =>
    if TypeOf(g, c) == Some(TBool) && TypeOf(g, thn) == TypeOf(g, els) then TypeOf(g, thn) else None
  case Let(y, e1, e2) =>
    match TypeOf(g, e1)
    case None => None
    case Some(T1) => TypeOf(g[y := T1], e2)
}

predicate IsValue(t: Tm)
{
  t.Num? || t.Bool?
}

function Subst(t: Tm, x: string, v: Tm): Tm
{
  match t
  case Num(_) => t
  case Bool(_) => t
  case Var(z) => if z == x then v else t
  case Add(a, b) => Add(Subst(a, x, v), Subst(b, x, v))
  case Lt(a, b) => Lt(Subst(a, x, v), Subst(b, x, v))
  case If(c, thn, els) => If(Subst(c, x, v), Subst(thn, x, v), Subst(els, x, v))
  case Let(y, e1, e2) => Let(y, Subst(e1, x, v), if y == x then e2 else Subst(e2, x, v))
}

function Step(t: Tm): Option<Tm>
{
  match t
  case Num(_) => None
  case Bool(_) => None
  case Var(_) => None
  case Add(a, b) =>
    if !IsValue(a) then (match Step(a) case Some(a2) => Some(Add(a2, b)) case None => None)
    else if !IsValue(b) then (match Step(b) case Some(b2) => Some(Add(a, b2)) case None => None)
    else if a.Num? && b.Num? then Some(Num(a.n + b.n))
    else None
  case Lt(a, b) =>
    if !IsValue(a) then (match Step(a) case Some(a2) => Some(Lt(a2, b)) case None => None)
    else if !IsValue(b) then (match Step(b) case Some(b2) => Some(Lt(a, b2)) case None => None)
    else if a.Num? && b.Num? then Some(Bool(a.n < b.n))
    else None
  case If(c, thn, els) =>
    if !IsValue(c) then (match Step(c) case Some(c2) => Some(If(c2, thn, els)) case None => None)
    else if c.Bool? then Some(if c.bv then thn else els)
    else None
  case Let(y, e1, e2) =>
    if !IsValue(e1) then (match Step(e1) case Some(e3) => Some(Let(y, e3, e2)) case None => None)
    else Some(Subst(e2, y, e1))
}

function Reduce(t: Tm, n: nat): Tm
  decreases n
{
  if n == 0 then t
  else match Step(t)
    case None => t
    case Some(t2) => Reduce(t2, n - 1)
}

lemma {:induction false} Progress(t: Tm)
  requires TypeOf(map[], t).Some?
  requires !IsValue(t)
  ensures Step(t).Some?
// END SPEC
{
  match t
  case Num(_) =>
  case Bool(_) =>
  case Var(_) =>
  case Add(a, b) =>
    if !IsValue(a) { Progress(a); } else if !IsValue(b) { Progress(b); }
  case Lt(a, b) =>
    if !IsValue(a) { Progress(a); } else if !IsValue(b) { Progress(b); }
  case If(c, thn, els) =>
    if !IsValue(c) { Progress(c); }
  case Let(y, e1, e2) =>
    if !IsValue(e1) { Progress(e1); }
}

/* SKELETON · Preservation
  Prove the milestone SubstTyping first (below Preservation's body): the Let case needs it.
  1. match t. Num, Bool and Var have no step, so the requires Step(t) == Some(t2) is false
     there: nothing to do.
  2. Add, Lt and If: the same branches as Step. Where a child steps, t2 is t with that child
     replaced by its step, and the call is Preservation(a, Step(a).value, TInt): the child's
     type, TInt (TBool for If's c), is the one TypeOf's rule requires of it. Where everything
     is a value, t2 is a Num or a Bool of the right type, or If's branch: nothing to do.     R2
  3. Let(y, e1, e2): name e1's type, var T1 := TypeOf(map[], e1).value;. If e1 steps, call
     Preservation on it at T1. If e1 is a value, t2 is Subst(e2, y, e1): call
     SubstTyping(map[], y, e1, T1, e2), which says t2 has e2's type in map[][y := T1].        R2
  MILESTONE SubstTyping: substituting a value v of type T for x gives the type that t has
  when x is given type T. It is stated for EVERY context g, not just map[]: below a Let the
  context grows, and the induction hypothesis is needed there (R4).
  4. match t. Num, Bool: nothing. Var(z): nothing either. When z == x the result is v,
     whose type is the same in every context.
  5. Add, Lt, If: one call per child, at the same g.                                          R1
  6. Let(y, e1, e2): a call on e1 at g. Then, if TypeOf(g, Subst(e1, x, v)) is Some, name its
     value T1 and split on y == x:
       y == x: Subst leaves e2 alone, and the right side types e2 in g[x := T][x := T1].
               The R3 shadow step turns that context into g[x := T1].                         R3
       y != x: the call on e2 at the context g[y := T1] (R4), then the R3 swap step
               g[y := T1][x := T] == g[x := T][y := T1].                                       R3, W1
     Keep the milestone's decreases t: at the e2 call the first argument, the context, is not
     smaller (R4).
  Checkpoints. Each of these gives one error. Preservation's Let case without the
  SubstTyping call: "a postcondition could not be proved on this return path", at the empty
  else { }, related location ensures TypeOf(map[], t2) == Some(T). The Add case without
  Preservation(a, …): the same error at the empty branch { } of if !IsValue(a). In
  SubstTyping, the same error with related location the milestone's ensures: without the
  call on e1, or without the shadow step, at if y == x; without the swap step, or without
  the call on e2, or with that call at g in place of g[y := T1], at } else {. Without
  decreases t: "cannot prove termination; try supplying a decreases clause", at the call on e2.
*/

// BEGIN SPEC
lemma {:induction false} Preservation(t: Tm, t2: Tm, T: Ty)
  requires TypeOf(map[], t) == Some(T)
  requires Step(t) == Some(t2)
  ensures TypeOf(map[], t2) == Some(T)
// END SPEC
{
  match t
  case Num(_) =>
  case Bool(_) =>
  case Var(_) =>
  case Add(a, b) =>
    if !IsValue(a) { Preservation(a, Step(a).value, TInt); }
    else if !IsValue(b) { Preservation(b, Step(b).value, TInt); }
  case Lt(a, b) =>
    if !IsValue(a) { Preservation(a, Step(a).value, TInt); }
    else if !IsValue(b) { Preservation(b, Step(b).value, TInt); }
  case If(c, thn, els) =>
    if !IsValue(c) { Preservation(c, Step(c).value, TBool); }
  case Let(y, e1, e2) =>
    var T1 := TypeOf(map[], e1).value;
    if !IsValue(e1) { Preservation(e1, Step(e1).value, T1); }
    else { SubstTyping(map[], y, e1, T1, e2); }
}

// MILESTONE (optional: change or delete)
lemma {:induction false} SubstTyping(g: Ctx, x: string, v: Tm, T: Ty, t: Tm)
  requires IsValue(v) && TypeOf(map[], v) == Some(T)
  ensures TypeOf(g, Subst(t, x, v)) == TypeOf(g[x := T], t)
  decreases t
{
  match t
  case Num(_) =>
  case Bool(_) =>
  case Var(z) =>
  case Add(a, b) =>
    SubstTyping(g, x, v, T, a); SubstTyping(g, x, v, T, b);
  case Lt(a, b) =>
    SubstTyping(g, x, v, T, a); SubstTyping(g, x, v, T, b);
  case If(c, thn, els) =>
    SubstTyping(g, x, v, T, c); SubstTyping(g, x, v, T, thn); SubstTyping(g, x, v, T, els);
  case Let(y, e1, e2) =>
    SubstTyping(g, x, v, T, e1);
    if TypeOf(g, Subst(e1, x, v)).Some? {
      var T1 := TypeOf(g, Subst(e1, x, v)).value;
      if y == x {
        // WHY: the Let rebinds x, so its body sees T1, not T: the two contexts are equal maps.
        assert g[x := T][x := T1] == g[x := T1];
      } else {
        SubstTyping(g[y := T1], x, v, T, e2);
        // WHY: the hypothesis is about g[y := T1][x := T]; the goal's context is the other order.
        assert g[y := T1][x := T] == g[x := T][y := T1];
      }
    }
}

/* SKELETON · Safety
  MILESTONE ReducePreserves: Reduce keeps the type, by induction on the step count n (R5, W2).
  1. If n > 0 and Step(t) is Some: call Preservation at that step, then ReducePreserves on
     Step(t).value and n - 1. Otherwise Reduce(t, n) is t.                                    R5, W2
  2. decreases n: the term argument is not smaller after a step, only n is.                  R5
  3. Safety: ReducePreserves gives the first ensures. For the second, when Reduce(t, n) is not
     a value, call Progress on it.
  Checkpoints. Safety without the ReducePreserves call: two errors, both on the line of the
  Progress call: "a postcondition could not be proved on this return path", related location
  the first ensures, and "a precondition for this call could not be proved", related location
  Progress's requires TypeOf(map[], t).Some?. Without the Progress call: one error, the
  postcondition one, at the body's opening brace, related location the second ensures. In
  ReducePreserves, one error each: without the Preservation call, "a precondition for this
  call could not be proved" at the recursive call, related location the requires; without the
  recursive call, the postcondition error at if n > 0 && Step(t).Some?; without decreases n,
  "cannot prove termination; try supplying a decreases clause" at the recursive call.
*/

// BEGIN SPEC
lemma {:induction false} Safety(t: Tm, T: Ty, n: nat)
  requires TypeOf(map[], t) == Some(T)
  ensures TypeOf(map[], Reduce(t, n)) == Some(T)
  ensures IsValue(Reduce(t, n)) || Step(Reduce(t, n)).Some?
// END SPEC
{
  ReducePreserves(t, T, n);
  if !IsValue(Reduce(t, n)) { Progress(Reduce(t, n)); }
}

// MILESTONE (optional: change or delete)
lemma {:induction false} ReducePreserves(t: Tm, T: Ty, n: nat)
  requires TypeOf(map[], t) == Some(T)
  ensures TypeOf(map[], Reduce(t, n)) == Some(T)
  decreases n
{
  if n > 0 && Step(t).Some? {
    Preservation(t, Step(t).value, T);
    ReducePreserves(Step(t).value, T, n - 1);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Every lemma is an induction with explicit calls: on the child that steps (R1, R2), on every
    child at an updated context (R4), or on the step count (R5). The Let case of Preservation is
    the milestone SubstTyping, whose own Let case needs the map steps of R3 (W1).
H2. Progress and Preservation follow Step's branches: if !IsValue(a) { … } else if !IsValue(b)
    { … }. Preservation names the stepped child with Step(a).value and passes the child's type.
    SubstTyping: one call per child at g, except Let's e2, called at g[y := T1] when y != x;
    then one map equality: shadowing when y == x, swapping when y != x.
H3. Preservation, Let:  var T1 := TypeOf(map[], e1).value;
                        if !IsValue(e1) { Preservation(e1, Step(e1).value, T1); }
                        else { SubstTyping(map[], y, e1, T1, e2); }
    SubstTyping, Let:   SubstTyping(g, x, v, T, e1);
                        if TypeOf(g, Subst(e1, x, v)).Some? {
                          var T1 := TypeOf(g, Subst(e1, x, v)).value;
                          if y == x { assert g[x := T][x := T1] == g[x := T1]; }
                          else { SubstTyping(g[y := T1], x, v, T, e2);
                                 assert g[y := T1][x := T] == g[x := T][y := T1]; } }
    Safety:             ReducePreserves(t, T, n); if !IsValue(Reduce(t, n)) { Progress(Reduce(t, n)); }
*/
