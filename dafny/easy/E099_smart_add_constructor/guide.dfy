/* Guide for E099 (Smart constructor for addition).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E099_smart_add_constructor/guide.dfy` verifies the
    file as it stands; `tools/guide_sync.py -v dafny E099` runs every experiment and prints what it
    says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entries combined, on objects that are not the exercise's (a smart negation).
Assumed: Dafny basics (functions with `requires`/`ensures`, `if-then-else` expressions, `match`
on a datatype, `forall` in specifications).
*/
module E099Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Term: the guide's own expression language. A term is a literal Lit(k), a variable Ref(x)
  // named by a string, or a negation Neg(t).
  datatype Term = Lit(k: int) | Ref(x: string) | Neg(t: Term)

  // Val(t, env): the value of t when every variable name x has the value env(x).
  function Val(t: Term, env: string -> int): int {
    match t
    case Lit(k) => k
    case Ref(x) => env(x)
    case Neg(u) => -Val(u, env)
  }

  // ==== Part R ===============================================================================

  // R1 · `t.Lit?` (discriminator) and `t.k` (destructor) change the CONTEXT / the GOAL. t.Lit?
  // is true exactly when t was built by Lit; every term is built by exactly one constructor, so
  // ruling out two decides the third. t.k reads Lit's field and adds the goal t.Lit?: put it
  // behind a test (`t.Lit? ==> …`, `if t.Lit? …`, `t.Lit? && …`). Comparing with a constructor
  // value, t == Lit(0), tests the constructor and the field at once: it means t.Lit? && t.k == 0.
  lemma R1_read(t: Term)
    requires t.Lit? ==> t.k > 0
  {
    // ? assert t.k > 0;
    // ? if t.Lit? { assert t.k > 0; }
    // ? assert !t.Lit? && !t.Ref? ==> t.Neg?;
  }

  lemma R1_equal(t: Term)
    requires t == Lit(0)                  // ◀ R1
    ensures t.Lit? && t.k == 0
  {
    // ? assert t.Lit? && t.k == 0 ==> t == Lit(0);
  }

  // R2 · `ensures` on a function returning a datatype changes the GOAL LIST: every ensures is a
  // goal on every branch of the body. In `if c then e1 else e2` the branch e1 is checked with c
  // known and e2 with !c known. A clause `P ==> F(t) == e` is a real goal only on the branches
  // where P can hold, so each such clause usually gets its own branch with P as its test.
  // R2_Strip(t) = t without one outer Neg.
  function R2_Strip(t: Term): Term
    ensures t.Neg? ==> R2_Strip(t) == t.t
    ensures !t.Neg? ==> R2_Strip(t) == t
  {
    if t.Neg? then t.t else               // ◀ R2
    // ? if t.Lit? then Lit(0) else
    t
  }

  // R3 · `ensures forall env :: …` changes the GOAL: the body is proved for an ARBITRARY
  // environment env, by unfolding Val one level on the result the branch builds. Callers then
  // know the fact at every environment they mention. Being worth the same everywhere is weaker
  // than being the same term: Neg(Neg(t)) and t agree in every env, yet they are different trees.
  // R3_Twice(t) = t negated twice.
  function R3_Twice(t: Term): Term
    ensures forall env :: Val(R3_Twice(t), env) == Val(t, env)
  {
    Neg(Neg(t))
  }

  lemma R3_probe(t: Term, e0: string -> int) {
    // ? assert Val(R3_Twice(t), e0) == Val(t, e0);
    // ? assert R3_Twice(t) == t;
  }

  lemma R3_use(u: Term, e0: string -> int)
    requires forall env :: Val(u, env) == 0   // ◀ R3
    ensures Val(Neg(u), e0) == 0
  {
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: a smart negation. It builds a term worth -t in every environment, and
  // simplifies: a literal becomes the negated literal, and a double negation cancels. One line per
  // simplifying ensures, with that ensures' left-hand side as its test (R2); fields are read only
  // behind their test (R1); the plain node Neg(t) comes last. The forall-env ensures needs no step
  // (R3), but a wrong shortcut breaks it: the probe returns a variable unnegated.
  function W1_MkNeg(t: Term): Term
    ensures forall env :: Val(W1_MkNeg(t), env) == -Val(t, env)
    ensures t.Lit? ==> W1_MkNeg(t) == Lit(-t.k)
    ensures t.Neg? ==> W1_MkNeg(t) == t.t
  {
    if t.Lit? then Lit(-t.k) else         // ◀ W1
    if t.Neg? then t.t else               // ◀ W1
    // ? if t.Ref? then t else
    Neg(t)
  }
}
