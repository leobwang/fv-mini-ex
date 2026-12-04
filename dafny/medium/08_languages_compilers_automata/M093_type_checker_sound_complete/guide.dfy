/* Guide for M093 (Type checker: sound and complete, well-typed never errs).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet). A probe that is a
    call asks whether the call's requires is known there.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/08_languages_compilers_automata/M093_type_checker_sound_complete/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M093` runs every experiment and
    prints what it says.
  - `tools/check-file` accepts only files inside a problem folder. To verify a scratch copy
    anywhere else with the checker's learner flags:
    `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 1 <path>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a relation with two witnesses,
and a proof that both uses an exists and proves one).
The proofs here are ghost methods, not lemmas: the problem bans the word lemma outside its spec
regions, and the ban covers this file. A ghost method states and proves its contract exactly as a
lemma under {:induction false} does: Dafny never applies automatic induction to it. (A lemma may
call only lemmas, so a ghost method cannot stand in for a helper lemma in the exercise.)
Assumed: Dafny basics (functions, lemmas, `requires`/`ensures`, datatypes and `match`), and
M091's structural induction under {:induction false}.
*/
module M093Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Option, as in the exercise (there is no standard library).
  datatype Option<A> =
    | None | Some(value: A)

  // A subtraction language: Lit(k) is the integer k, Name(s) a variable, Sub(l, r) is l - r.
  // Value(t, env) is its value, as a function; env gives every variable name a value.
  datatype T = Lit(k: int) | Name(s: string) | Sub(l: T, r: T)

  function Value(t: T, env: string -> int): int
  {
    match t
    case Lit(k) => k
    case Name(s) => env(s)
    case Sub(l, r) => Value(l, env) - Value(r, env)
  }

  // Evals(t, env, v), "t evaluates to v", is the same meaning written as rules. Its Sub rule
  // says "l evaluates to SOME x and r to SOME y, and v == x - y": an exists, like the exercise's
  // Eq rule. It is ghost: a specification, never run.
  ghost predicate Evals(t: T, env: string -> int, v: int)
  {
    match t
    case Lit(k) => v == k
    case Name(s) => v == env(s)
    case Sub(l, r) => exists x, y :: Evals(l, env, x) && Evals(r, env, y) && v == x - y
  }

  // ==== Part R ===============================================================================

  // R1 · `x == y` on two Options changes the CONTEXT only by what it says: the two are equal, and
  // that includes both being None. So "both results are known and agree" needs x.Some? as well.
  // Here the ensures asks that agreement means a known result; without the step, R1_Agree(None,
  // None) holds and the ensures fails. The probes ask about literal arguments.
  predicate R1_Agree(x: Option<int>, y: Option<int>)
    ensures R1_Agree(x, y) ==> x.Some?
  {
    x == y
    && x.Some?   // ◀ R1
  }

  ghost method R1_Probes()
  {
    // ? assert R1_Agree(Some(2), Some(2));
    // ? assert !R1_Agree(None, None);
    // ? assert R1_Agree(None, None);
  }

  // R2 · a goal `exists x :: P(x)` changes the GOAL: the verifier must find a witness, and it
  // tries only terms already in the proof. A recursive call on a child at the value you mean puts
  // the term in: R2_ValueEvals(l, env) gives Evals(l, env, Value(l, env)), so Value(l, env) is
  // the witness x.
  // Before the calls the fact about l is unknown (the probe), even though Evals(t, …) unfolds.
  ghost method R2_ValueEvals(t: T, env: string -> int)
    ensures Evals(t, env, Value(t, env))
  {
    match t
    case Lit(_) =>
    case Name(_) =>
    case Sub(l, r) =>
      // ? assert Evals(l, env, Value(l, env));
      R2_ValueEvals(l, env);   // ◀ R2
      R2_ValueEvals(r, env);   // ◀ R2
  }

  // R3 · `var x, y :| P(x, y);` changes the CONTEXT: it needs `exists x, y :: P(x, y)` to be known
  // (here the requires, unfolded in the case), and then names a witness: P(x, y) is known about
  // the new x and y, and nothing else. The induction calls use those names. Calling at a value you
  // chose instead (Value(l, env)) fails its requires: nothing says l evaluates to that.
  ghost method R3_EvalsValue(t: T, env: string -> int, v: int)
    requires Evals(t, env, v)
    ensures v == Value(t, env)
  {
    match t
    case Lit(_) =>
    case Name(_) =>
    case Sub(l, r) =>
      // ? assert exists x, y :: Evals(l, env, x) && Evals(r, env, y) && v == x - y;
      // ? R3_EvalsValue(l, env, Value(l, env));
      var x, y :| Evals(l, env, x) && Evals(r, env, y) && v == x - y;
      R3_EvalsValue(l, env, x);   // ◀ R3
      R3_EvalsValue(r, env, y);   // ◀ R3
  }

  // ==== Part W ===============================================================================

  // W1 · R3 + R2: one proof that uses an exists (the requires) and proves one (the ensures).
  // Neg(t) negates the value: every Lit k becomes Lit(-k), every Name s becomes 0 - s.
  // In the Sub case, R3's `:|` names the children's values and the calls give
  // Evals(Neg(l), env, -x) and Evals(Neg(r), env, -y): -x and -y are the witnesses of the goal.
  // In the Name case the goal is Evals(Sub(Lit(0), Name(s)), env, -v), whose witnesses are 0 and
  // v; v is in the proof already, but no term mentions Lit(0) evaluating to 0, so an assert
  // supplies it (R2 with an assert in place of a call).
  function Neg(t: T): T
  {
    match t
    case Lit(k) => Lit(-k)
    case Name(s) => Sub(Lit(0), Name(s))
    case Sub(l, r) => Sub(Neg(l), Neg(r))
  }

  ghost method W1_NegEvals(t: T, env: string -> int, v: int)
    requires Evals(t, env, v)
    ensures Evals(Neg(t), env, -v)
  {
    match t
    case Lit(_) =>
    case Name(_) =>
      assert Evals(Lit(0), env, 0);   // ◀ W1
    case Sub(l, r) =>
      var x, y :| Evals(l, env, x) && Evals(r, env, y) && v == x - y;
      W1_NegEvals(l, env, x);   // ◀ W1
      W1_NegEvals(r, env, y);   // ◀ W1
      // ? assert Evals(Neg(l), env, -x) && Evals(Neg(r), env, -y);
  }
}
