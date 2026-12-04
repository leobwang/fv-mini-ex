/* Guide for M091 (Constant folding).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/08_languages_compilers_automata/M091_constant_folding/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M091` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (subtraction, not + and *).
Assumed: Dafny basics (functions, lemmas, `requires`/`ensures`, datatypes and `match`).
*/
module M091Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A subtraction language: Lit(k) is the integer k, Name(s) a variable, Sub(l, r) is l - r.
  // Val(t, env) is its value; env gives every variable name a value.
  datatype T = Lit(k: int) | Name(s: string) | Sub(l: T, r: T)

  function Val(t: T, env: string -> int): int
  {
    match t
    case Lit(k) => k
    case Name(s) => env(s)
    case Sub(l, r) => Val(l, env) - Val(r, env)
  }

  // Tidy(t): no Sub node has two Lit children, and none subtracts Lit(0). (0 - x is not x, so a
  // Lit(0) on the LEFT is allowed: an identity may hold on one side only.)
  predicate Tidy(t: T)
  {
    match t
    case Lit(_) => true
    case Name(_) => true
    case Sub(l, r) => Tidy(l) && Tidy(r) && !(l.Lit? && r.Lit?) && r != Lit(0)
  }

  // ==== Part R ===============================================================================

  // R1 · `match (x, y)` with constant patterns changes the CONTEXT of each case. The cases are
  // tried top to bottom and the first that fits wins; a pattern may name a field (Lit(m)), fix
  // it to a literal (Lit(0)) or ignore it (_). In a case the verifier knows that case's pattern
  // AND that every case above it did not fit. So in `case _` below it knows y is not Lit(0), but
  // nothing about x on its own: x may still be a Lit when y is a Name.
  function R1_Kind(x: T, y: T): int
  {
    match (x, y)
    case (Lit(m), Lit(n)) => 0
    case (_, Lit(0)) => 1
    case _ =>
      // ? assert y != Lit(0);
      // ? assert !x.Lit?;
      // ? assert !(x.Lit? && y.Lit?);
      2
  }

  // R2 · a smart constructor's `ensures` changes the GOAL LIST: the body is proved against it
  // once, case by case, and every use of the constructor then knows it. A case that leaves a
  // pattern unsimplified is reported AT THE CONSTRUCTOR, on the case that builds the bad node,
  // with a related location pointing into Tidy at the clause it breaks. The ensures are not
  // required: without them Dafny unfolds R2_MkSub at each use (it is not recursive) and W1
  // still verifies, but the same mistake is then reported inside W1_SimpOk.
  function R2_MkSub(x: T, y: T): T
    ensures forall env :: Val(R2_MkSub(x, y), env) == Val(x, env) - Val(y, env)
    ensures Tidy(x) && Tidy(y) ==> Tidy(R2_MkSub(x, y))
  {
    match (x, y)
    case (Lit(m), Lit(n)) => Lit(m - n)   // ◀ R2
    case (_, Lit(0)) => x                 // ◀ R2
    case _ => Sub(x, y)
  }

  // R3 · in a lemma marked {:induction false}, `match t` plus a call of the lemma on each child
  // changes the CONTEXT: the call is the induction hypothesis, the lemma's ensures for that
  // child. Nothing else supplies it: {:induction false} switches off the induction Dafny would
  // otherwise do by itself. In a case `Sub(l, r)` the verifier knows t == Sub(l, r), so a
  // function defined by `match t` unfolds one level by itself (the first probe).
  // Neg(t) negates the value: every Lit k becomes Lit(-k), every Name s becomes 0 - s.
  function Neg(t: T): T
  {
    match t
    case Lit(k) => Lit(-k)
    case Name(s) => Sub(Lit(0), Name(s))
    case Sub(l, r) => Sub(Neg(l), Neg(r))
  }

  lemma {:induction false} R3_NegVal(t: T, env: string -> int)
    ensures Val(Neg(t), env) == -Val(t, env)
  {
    match t
    case Lit(_) =>
    case Name(_) =>
    case Sub(l, r) =>
      // ? assert Neg(t) == Sub(Neg(l), Neg(r));
      // ? assert Val(Neg(l), env) == -Val(l, env);
      R3_NegVal(l, env);   // ◀ R3
      R3_NegVal(r, env);   // ◀ R3
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: a tidier for the subtraction language. Simp rebuilds every Sub node with
  // the smart constructor of R2, after tidying both children. The lemma proves both halves at
  // once: the value is kept AND the result is Tidy. The two calls give both halves for each child;
  // Simp(Sub(l, r)) unfolds to R2_MkSub(Simp(l), Simp(r)) by itself, and R2's ensures finish.
  function Simp(t: T): T
  {
    match t
    case Lit(_) => t
    case Name(_) => t
    case Sub(l, r) => R2_MkSub(Simp(l), Simp(r))
  }

  lemma {:induction false} W1_SimpOk(t: T, env: string -> int)
    ensures Val(Simp(t), env) == Val(t, env) && Tidy(Simp(t))
  {
    match t
    case Lit(_) =>
    case Name(_) =>
    case Sub(l, r) =>
      W1_SimpOk(l, env);   // ◀ W1
      W1_SimpOk(r, env);   // ◀ W1
      // ? assert Tidy(Simp(l)) && Tidy(Simp(r));
  }
}
