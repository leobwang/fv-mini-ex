/* Guide for M094 (Sign analysis: sound and best).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/08_languages_compilers_automata/M094_sign_analysis_best_transformer/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M094` runs every experiment and prints what it says.
    tools/check-file takes only the repo's own problem, solution and guide files. To verify a
    scratch copy elsewhere, call Dafny directly from the repo root:
    `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 1 <file>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (parity, not sign; one
subtraction operator, not + and *; no conditional).
Assumed: Dafny basics (functions, lemmas, `requires`/`ensures`, datatypes and `match`) and M091's
structural induction under {:induction false}.
The proofs below are methods, not lemmas: the exercise bans the words `lemma` and `induction`
outside its spec regions, and the guide follows the same rule. A method's requires, ensures and
body are checked as a lemma's are, and Dafny never applies automatic induction to a method, so
W1 needs no {:induction false}. In the exercise, write the same bodies inside its lemmas.
*/
module M094Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A parity analysis. Par has three abstract values: Even, Odd and AnyP ("either parity").
  // In(p, n) says the integer n has parity p (AnyP allows every n); Below(p, q) says p is at least
  // as precise as q. (% is Euclidean in Dafny: n % 2 is 0 or 1, also for negative n.)
  datatype Par = Even | Odd | AnyP

  predicate In(p: Par, n: int)
  {
    match p
    case Even => n % 2 == 0
    case Odd => n % 2 == 1
    case AnyP => true
  }

  predicate Below(p: Par, q: Par)
  {
    p == q || q == AnyP
  }

  // A subtraction language (M091's): Lit(k) is k, Name(s) a variable, Sub(l, r) is l - r.
  datatype T = Lit(k: int) | Name(s: string) | Sub(l: T, r: T)

  function Val(t: T, env: string -> int): int
  {
    match t
    case Lit(k) => k
    case Name(s) => env(s)
    case Sub(l, r) => Val(l, env) - Val(r, env)
  }

  // ==== Part R ===============================================================================

  // R1 · `match (p, q)` over two values of an enumeration changes the CONTEXT of each case: the
  // case's own pattern, and that no case above it fit. A table for an abstract operator is such a
  // match. Here the soundness `ensures` (every x - y with x in p and y in q lies in the result)
  // is proved case by case. The default case knows neither operand is AnyP only because the two
  // cases above it ran first: without the first one, AnyP - Even falls to the default and is
  // called Odd, which is false for 0 - 0.
  function R1_ParSub(p: Par, q: Par): Par
    ensures forall x, y :: In(p, x) && In(q, y) ==> In(R1_ParSub(p, q), x - y)
  {
    match (p, q)
    case (AnyP, _) => AnyP                // ◀ R1
    case (_, AnyP) => AnyP
    case _ =>
      // ? assert p != AnyP && q != AnyP;
      // ? assert p == q;
      if p == q then Even else Odd
  }

  // R2 · a `forall` in the requires changes the CONTEXT only where it is instantiated. The
  // verifier uses `forall x, y :: In(p, x) && In(q, y) ==> …` at a pair (x, y) only when the terms
  // In(p, x) and In(q, y) both occur in the proof. An `assert` of those two facts at chosen
  // values (here 1 and 0) puts them in; then the conclusion at that pair is known.
  method R2_Pick(p: Par, q: Par, r: Par)
    requires p == Odd && q == Even
    requires forall x, y :: In(p, x) && In(q, y) ==> In(r, x - y)
    ensures r != Even
  {
    // ? assert In(r, 1);
    assert In(p, 1) && In(q, 0);          // ◀ R2
    // ? assert In(r, 1 - 0);
  }

  // R3 · a sample function changes the CONTEXT for a symbolic value. Sm(p) and Bg(p) return two
  // members of p (AnyP gets one even and one odd), so `In(p, Sm(p)) && In(p, Bg(p))` holds for
  // EVERY p and can be asserted when p is unknown. It instantiates the hypothesis at the samples;
  // the verifier then splits p and q into their finitely many cases by itself. No match is needed.
  function Sm(p: Par): int
  {
    match p
    case Even => 0
    case Odd => 1
    case AnyP => 0
  }

  function Bg(p: Par): int
  {
    match p
    case Even => 2
    case Odd => 3
    case AnyP => 1
  }

  method R3_Below(p: Par, q: Par)
    requires forall x :: In(p, x) ==> In(q, x)
    ensures Below(p, q)
  {
    // ? assert In(p, 0);
    // ? assert In(p, Sm(p));
    assert In(p, Sm(p)) && In(p, Bg(p));  // ◀ R3
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + structural induction (M091's R3): the parity of a whole expression. AbsVal runs t on
  // parities, with aenv giving every variable a parity, and R1's table for Sub. Soundness is an
  // induction on t: a call per child. The requires about aenv and env does not mention t, so it
  // holds at each call as it stands. (A method: no automatic induction, so the calls are needed.)
  function AbsVal(t: T, aenv: string -> Par): Par
  {
    match t
    case Lit(k) => if k % 2 == 0 then Even else Odd
    case Name(s) => aenv(s)
    case Sub(l, r) => R1_ParSub(AbsVal(l, aenv), AbsVal(r, aenv))
  }

  method W1_AbsValSound(t: T, aenv: string -> Par, env: string -> int)
    requires forall s :: In(aenv(s), env(s))
    ensures In(AbsVal(t, aenv), Val(t, env))
  {
    match t
    case Lit(_) =>
    case Name(_) =>
    case Sub(l, r) =>
      // ? assert In(AbsVal(l, aenv), Val(l, env));
      W1_AbsValSound(l, aenv, env);       // ◀ W1
      W1_AbsValSound(r, aenv, env);       // ◀ W1
  }

  // W2 · R2 + R3: the best abstract operator for doubling (one operand). Twice(p) is the parity of
  // 2 * x for x in p: always Even. Optimality: any r that holds for every 2 * x with x in p is
  // at least as coarse as Twice(p). The samples of p, asserted for a symbolic p, instantiate the
  // hypothesis; the verifier splits p and r.
  function Twice(p: Par): Par
  {
    Even
  }

  method W2_TwiceBest(p: Par, r: Par)
    requires forall x :: In(p, x) ==> In(r, 2 * x)
    ensures Below(Twice(p), r)
  {
    assert In(p, Sm(p)) && In(p, Bg(p));  // ◀ W2
  }
}
