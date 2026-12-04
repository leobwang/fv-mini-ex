// M093 | Type checker: sound and complete, well-typed never errs | 12-18 min | Option, type checker, declarative typing rules, exists witness, :| elimination, type soundness, structural induction
// GOAL
//   A small typed language. A type Ty is TInt or TBool. An Expr is N(n), the integer n; B(bv), the
//   boolean bv; Add(a, b), a + b; Eq(a, b), a == b; or If(c, thn, els), "if c then thn else els".
//   Eval(e) runs e and returns a Val: VInt(i), VBool(p), or VErr, the run-time error for a type
//   mismatch (Add on a boolean, Eq of an int and a boolean, If on an int). If runs only the branch
//   it takes. HasTy(e, t), "e has type t", is the type system written as rules; its Eq rule says
//   "a and b have SOME common type s". ValHasTy(v, t) says v is a value of type t (VErr has no
//   type). Option is declared here: the checker runs with no standard library.
//   Write Check(e), a type checker returning Some(t) or None. Prove it sound (CheckSound:
//   Some(t) means HasTy(e, t)) and complete (CheckComplete: HasTy(e, t) means Some(t)); a checker
//   that answers None to everything is sound, so both are needed. Then prove type safety
//   (WellTypedNeverErrs): a well-typed e never errs, and its value has e's type.
//   The three lemmas carry {:induction false}: Dafny would otherwise prove each with an empty body
//   by automatic induction, so your proofs make the recursive calls themselves. A lemma of your
//   own without the attribute would get that automatic induction back, so the word lemma is
//   banned outside the spec regions (helper functions are allowed).
//   B's field is bv, not n: a field name shared by two constructors must have one type.
// BANNED: lemma
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//   W1 then combines R2 and R3 in one proof, on the guide's own objects. The guide's proofs are
//   ghost methods, not lemmas (the ban covers it too): same statements, and no automatic induction.
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The function and the lemmas below have a SKELETON: the order in which those entries are used.

/* SKELETON · Check
  1. match e, one case per constructor. N and B: their type. Add: Some(TInt) when both children
     check as Some(TInt), else None.
  2. Eq: Some(TBool) when the two children check to the SAME type. Check(a) == Check(b) alone
     is not enough: it also holds when both are None, two ill-typed children. Add the guard
     Check(a).Some?.                                                                           R1
  3. If: the condition checks as Some(TBool) and the two branches check to the same result,
     which is the result. Here Check(thn) == Check(els) needs no guard: if both are None, the
     result is None anyway.
  Checkpoints (with CheckSound written as its SKELETON says). Eq without the R1 guard: one error,
  "destructor 'value' can only be applied to datatype values constructed by 'Some'", in
  CheckSound's Eq case, at Check(a).value. If without the condition test: one error, "a
  precondition for this call could not be proved", at CheckSound(c, TBool), related location
  CheckSound's requires Check(e) == Some(t).
*/

// BEGIN SPEC
datatype Option<T> = None | Some(value: T)

datatype Ty = TInt | TBool

datatype Expr =
  | N(n: int)
  | B(bv: bool)
  | Add(a: Expr, b: Expr)
  | Eq(a: Expr, b: Expr)
  | If(c: Expr, thn: Expr, els: Expr)

datatype Val = VInt(i: int) | VBool(p: bool) | VErr

function Eval(e: Expr): Val
{
  match e
  case N(n) => VInt(n)
  case B(x) => VBool(x)
  case Add(a, b) =>
    (match (Eval(a), Eval(b))
     case (VInt(x), VInt(y)) => VInt(x + y)
     case _ => VErr)
  case Eq(a, b) =>
    (match (Eval(a), Eval(b))
     case (VInt(x), VInt(y)) => VBool(x == y)
     case (VBool(x), VBool(y)) => VBool(x == y)
     case _ => VErr)
  case If(c, thn, els) =>
    (match Eval(c)
     case VBool(x) => if x then Eval(thn) else Eval(els)
     case _ => VErr)
}

ghost predicate HasTy(e: Expr, t: Ty)
{
  match e
  case N(_) => t == TInt
  case B(_) => t == TBool
  case Add(a, b) => t == TInt && HasTy(a, TInt) && HasTy(b, TInt)
  case Eq(a, b) => t == TBool && exists s: Ty :: HasTy(a, s) && HasTy(b, s)
  case If(c, thn, els) => HasTy(c, TBool) && HasTy(thn, t) && HasTy(els, t)
}

predicate ValHasTy(v: Val, t: Ty)
{
  match v
  case VInt(_) => t == TInt
  case VBool(_) => t == TBool
  case VErr => false
}

function Check(e: Expr): Option<Ty>
// END SPEC
{
  match e
  case N(_) => Some(TInt)
  case B(_) => Some(TBool)
  case Add(a, b) =>
    if Check(a) == Some(TInt) && Check(b) == Some(TInt) then Some(TInt) else None
  case Eq(a, b) =>
    // WHY: Check(a) == Check(b) alone also holds when both are None.
    if Check(a).Some? && Check(a) == Check(b) then Some(TBool) else None
  case If(c, thn, els) =>
    if Check(c) == Some(TBool) && Check(thn) == Check(els) then Check(thn) else None
}

/* SKELETON · CheckSound
  1. Structural induction (as in M091): match e, one case per constructor. N and B: nothing
     to do.
  2. Add(a, b): the requires Check(e) == Some(t) unfolds by itself to t == TInt and both
     children checking as Some(TInt). Call CheckSound on each child at TInt: the calls'
     requires are exactly those facts.                                                        R2
  3. If(c, thn, els): the same, at TBool for c and at t for both branches.
  4. Eq(a, b): the goal HasTy(e, TBool) asks for an exists. Name the common type,
     var s := Check(a).value;, and call CheckSound(a, s) and CheckSound(b, s). The calls put
     HasTy(a, s) and HasTy(b, s) into the proof: s is the witness.                            R2
  Checkpoints. An empty body: five errors, "a postcondition could not be proved on this return
  path", at the body's opening brace, related location ensures HasTy(e, t) and a clause of
  HasTy: Add's HasTy(a, TInt), Eq's exists, and each of If's three clauses. In the Eq case with
  the call on a only: one error of that kind at case Eq(a, b), related location Eq's exists.
*/

// BEGIN SPEC
lemma {:induction false} CheckSound(e: Expr, t: Ty)
  requires Check(e) == Some(t)
  ensures HasTy(e, t)
// END SPEC
{
  match e
  case N(_) =>
  case B(_) =>
  case Add(a, b) =>
    CheckSound(a, TInt);
    CheckSound(b, TInt);
  case Eq(a, b) =>
    var s := Check(a).value;
    CheckSound(a, s);
    CheckSound(b, s);
  case If(c, thn, els) =>
    CheckSound(c, TBool);
    CheckSound(thn, t);
    CheckSound(els, t);
}

/* SKELETON · CheckComplete
  1. match e. N and B: nothing to do.
  2. Add and If: as in CheckSound, the other way round. The requires HasTy(e, t) unfolds and
     gives the children's types; call CheckComplete on each child at its type.
  3. Eq(a, b): the requires gives only "there is some s". Name it,
     var s :| HasTy(a, s) && HasTy(b, s);, then call CheckComplete(a, s) and (b, s).         R3
  Checkpoints. An empty body: one error, "a postcondition could not be proved on this return
  path", at the body's opening brace, related location ensures Check(e) == Some(t). In the Eq
  case, CheckComplete(a, TInt); CheckComplete(b, TInt); in place of step 3: five errors, "a
  precondition for this call could not be proved", one at the call on a and four at the call on
  b, related locations the requires HasTy(e, t) and a clause of HasTy that fails at TInt (B's
  t == TBool, for one): the common type s may be TBool. With step 3 but the call on a only: one
  error, "a postcondition could not be proved on this return path", at case Eq(a, b), related
  location ensures Check(e) == Some(t).
*/

// BEGIN SPEC
lemma {:induction false} CheckComplete(e: Expr, t: Ty)
  requires HasTy(e, t)
  ensures Check(e) == Some(t)
// END SPEC
{
  match e
  case N(_) =>
  case B(_) =>
  case Add(a, b) =>
    CheckComplete(a, TInt);
    CheckComplete(b, TInt);
  case Eq(a, b) =>
    var s :| HasTy(a, s) && HasTy(b, s);
    CheckComplete(a, s);
    CheckComplete(b, s);
  case If(c, thn, els) =>
    CheckComplete(c, TBool);
    CheckComplete(thn, t);
    CheckComplete(els, t);
}

/* SKELETON · WellTypedNeverErrs
  1. The same induction as CheckComplete, case by case (Eq: var s :| …), with
     WellTypedNeverErrs for the calls.                                                       R3
  2. After the calls Dafny knows each child's value has the child's type (a VInt, a VBool), so
     Eval's inner match takes its non-error case by itself. Nothing else is needed.
  3. If(c, thn, els): three calls. Eval runs only one branch, but the proof does not know which,
     so it needs both branches' facts, and c's to rule out VErr.
  Checkpoints. If without the call on c: one error, "a postcondition could not be proved on
  this return path", at case If(c, thn, els), related location Eval(e) != VErr. Without the call
  on thn: three errors of that kind at that case, one on Eval(e) != VErr and two on
  ValHasTy(Eval(e), t). Eq with the call on a only: one error at case Eq(a, b), on
  Eval(e) != VErr.
*/

// BEGIN SPEC
lemma {:induction false} WellTypedNeverErrs(e: Expr, t: Ty)
  requires HasTy(e, t)
  ensures Eval(e) != VErr && ValHasTy(Eval(e), t)
// END SPEC
{
  match e
  case N(_) =>
  case B(_) =>
  case Add(a, b) =>
    WellTypedNeverErrs(a, TInt);
    WellTypedNeverErrs(b, TInt);
  case Eq(a, b) =>
    var s :| HasTy(a, s) && HasTy(b, s);
    WellTypedNeverErrs(a, s);
    WellTypedNeverErrs(b, s);
  case If(c, thn, els) =>
    WellTypedNeverErrs(c, TBool);
    WellTypedNeverErrs(thn, t);
    WellTypedNeverErrs(els, t);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Check compares the children's results; two equal Options may both be None (R1). Each lemma is
    a structural induction, match e, with a call on every child at that child's type (M091).
H2. Eq is the only rule with an exists. Proving HasTy (CheckSound) you supply the witness,
    Check(a).value (R2). Starting from HasTy (CheckComplete, WellTypedNeverErrs) you name it
    with :| (R3). If(c, thn, els) needs three calls: c at TBool, both branches at t.
H3. Check:          case Eq(a, b) => if Check(a).Some? && Check(a) == Check(b) then Some(TBool) else None
    CheckSound:     case Eq(a, b) => var s := Check(a).value; CheckSound(a, s); CheckSound(b, s);
    CheckComplete:  case Eq(a, b) => var s :| HasTy(a, s) && HasTy(b, s); CheckComplete(a, s); CheckComplete(b, s);
    every lemma:    case If(c, thn, els) => L(c, TBool); L(thn, t); L(els, t);
*/
