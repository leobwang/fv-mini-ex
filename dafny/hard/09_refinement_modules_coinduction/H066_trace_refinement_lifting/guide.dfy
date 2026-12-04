/* Guide for H066 (Lifting step refinement to infinite traces).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet). A probe that is a
    whole declaration shows an alternative on purpose, broken or not.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/09_refinement_modules_coinduction/H066_trace_refinement_lifting/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H066` runs every experiment and prints what it says.
    To try an idea on a scratch copy outside the repository:
    `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 1 <file>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a parity bit, a light switch,
a stream of even numbers; no counter, no CPUs).
Assumed: E102 and M111 (abstract module, refines, bodiless functions and lemmas, redeclaring
with the same parameter names), M112 (greatest predicate, greatest lemma, {:induction false}),
M113 (induction on a cycle index, forall statement), M115 (an inductive invariant as the
requires of a greatest lemma), M041 (var x :| P(x);) and Dafny basics.
*/
module H066Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // IS holds the guide's stream type, so that the abstract module SwitchSpec (W1) can import it.
  // IStream<T>: an infinite sequence SCons(hd, tl); At(xs, k) is its element at position k.
  module IS {
    codatatype IStream<T> = SCons(hd: T, tl: IStream<T>)

    function At<T>(xs: IStream<T>, k: nat): T
    {
      if k == 0 then xs.hd else At(xs.tl, k - 1)
    }
  }
  import opened IS

  // Steps2(t): every element of t is the one before it plus 2 (a run of a "+2" machine).
  // AllEven(t): every element of t is even.
  greatest predicate Steps2(t: IStream<int>) { t.tl.hd == t.hd + 2 && Steps2(t.tl) }

  greatest predicate AllEven(t: IStream<int>) { t.hd % 2 == 0 && AllEven(t.tl) }

  // Ones(s): how many elements of s are true. It peels off the FIRST element.
  function Ones(s: seq<bool>): nat
  {
    if |s| == 0 then 0 else (if s[0] then 1 else 0) + Ones(s[1..])
  }

  // ==== Part R ===============================================================================

  // R1 · a lemma WITH a body in an abstract module, proved by calling its bodiless lemmas,
  // changes the GOAL LIST: it is proved once, from the contracts alone, and every module that
  // refines the abstract one gets it as a fact. Each call adds its ensures to the CONTEXT and its
  // requires to the goals: TickFlips(Tick(p)) needs Inv(Tick(p)), which only the first call
  // gives, so the calls go in order. The refinement (NatParity) gives the bodiless lemma a body,
  // checked against the inherited contract; its Inv is what makes that body hold. An error in
  // the generic body is reported once, at the abstract module's text.
  abstract module ParitySpec {
    type P

    ghost predicate Inv(p: P)

    function Even(p: P): bool

    function Tick(p: P): P

    lemma TickFlips(p: P)
      requires Inv(p)
      ensures Inv(Tick(p)) && Even(Tick(p)) == !Even(p)

    lemma TwoTicks(p: P)
      requires Inv(p)
      ensures Even(Tick(Tick(p))) == Even(p)
    {
      // ? assert Even(Tick(p)) == !Even(p);
      TickFlips(p);                              // ◀ R1
      TickFlips(Tick(p));                        // ◀ R1
    }
  }

  module NatParity refines ParitySpec {
    type P = nat

    ghost predicate Inv(p: P)
    {
      true
      && p < 2                                   // ◀ R1
    }

    function Even(p: P): bool { p % 2 == 0 }

    function Tick(p: P): P { if p == 0 then 1 else 0 }

    lemma TickFlips(p: P) { }
  }

  // R2 · coinduction over an INPUT stream changes the GOAL LIST of the recursive call: it must
  // prove the greatest lemma's requires at t.tl. A greatest predicate on the input (Steps2(t))
  // unfolds to give its own tail; a fact about the current element must be re-established at the
  // next one. "t.hd == 0" (a start condition) holds at position 0 only, so a lemma with that
  // requires cannot call itself (the probe below it); "t.hd is even" (an invariant) holds again
  // at t.tl, from the step. The start-condition lemma is then one call of the invariant one.
  greatest lemma {:induction false} R2_even(t: IStream<int>)
    requires t.hd % 2 == 0                       // ◀ R2
    requires Steps2(t)
    ensures AllEven(t)
  {
    // ? assert t.tl.hd % 2 == 0;
    // ? assert Steps2(t.tl);
    R2_even(t.tl);                               // ◀ R2
  }
  // ? greatest lemma {:induction false} R2_from_zero(t: IStream<int>) requires t.hd == 0 && Steps2(t) ensures AllEven(t) { R2_from_zero(t.tl); }

  lemma R2_zero(t: IStream<int>)
    requires t.hd == 0 && Steps2(t)
    ensures AllEven(t)
  {
    R2_even(t);                                  // ◀ R2
  }

  // R3 · a recursive function applied to a LITERAL changes the CONTEXT: the verifier evaluates
  // it all the way, `Ones([true, false, true]) == 2`. Applied to a variable it unfolds about two
  // levels only, even when the variable is known to equal that literal: three elements need four
  // unfoldings (the probe, a whole lemma without the step, fails). After the assert, s == the
  // literal carries the value over to Ones(s).
  lemma R3_literal(s: seq<bool>)
    requires s == [true, false, true]
    ensures Ones(s) == 2
  {
    assert Ones([true, false, true]) == 2;       // ◀ R3
  }
  // ? lemma R3_variable(s: seq<bool>) requires s == [true, false, true] ensures Ones(s) == 2 { }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: a generic theorem about runs, in an abstract module. A switch has states S, an
  // invariant Ok, an output On and a step relation Flip; FlipOk is the bodiless obligation (a
  // step keeps Ok and turns the output over). Flips(t): every two neighbouring states of t are a
  // Flip. Lights(t) is the output at every position, and Blinks(b) says it alternates forever.
  // The greatest lemma needs Ok again at t.tl.hd (R2), and only the obligation gives it (R1):
  // call FlipOk at the first two states, then the lemma at t.tl. Lights unfolds by itself.
  abstract module SwitchSpec {
    import opened IS

    type S

    ghost predicate Ok(s: S)

    function On(s: S): bool

    ghost predicate Flip(s: S, s': S)

    lemma FlipOk(s: S, s': S)
      requires Ok(s) && Flip(s, s')
      ensures Ok(s') && On(s') == !On(s)

    greatest predicate Flips(t: IStream<S>) { Flip(t.hd, t.tl.hd) && Flips(t.tl) }

    ghost function Lights(t: IStream<S>): IStream<bool> { SCons(On(t.hd), Lights(t.tl)) }

    greatest predicate Blinks(b: IStream<bool>) { b.tl.hd == !b.hd && Blinks(b.tl) }

    greatest lemma {:induction false} W1_blinks(t: IStream<S>)
      requires Ok(t.hd) && Flips(t)
      ensures Blinks(Lights(t))
    {
      // ? assert Lights(t).tl.hd == On(t.tl.hd);
      // ? assert Flip(t.hd, t.tl.hd);
      FlipOk(t.hd, t.tl.hd);                     // ◀ W1
      W1_blinks(t.tl);                           // ◀ W1
    }
  }

  module BoolSwitch refines SwitchSpec {
    type S = bool

    ghost predicate Ok(s: S) { true }

    function On(s: S): bool { s }

    ghost predicate Flip(s: S, s': S) { s' == !s }

    lemma FlipOk(s: S, s': S) { }
  }

  // W2 · R2 + M113: from a greatest predicate to a fact at every position. W2_at is an induction
  // on n: at n > 0 the call is at (t.tl, n - 1), and its requires AllEven(t.tl) unfolds from the
  // known AllEven(t). W2_all first gets the greatest predicate (R2_zero), then a forall
  // statement collects W2_at for every n.
  lemma {:induction false} W2_at(t: IStream<int>, n: nat)
    requires AllEven(t)
    ensures At(t, n) % 2 == 0
  {
    if n > 0 {
      W2_at(t.tl, n - 1);                        // ◀ W2
    }
  }

  lemma W2_all(t: IStream<int>)
    requires t.hd == 0 && Steps2(t)
    ensures forall n: nat :: At(t, n) % 2 == 0
  {
    R2_zero(t);                                  // ◀ W2
    forall n: nat
      ensures At(t, n) % 2 == 0
    {
      W2_at(t, n);                               // ◀ W2
    }
  }
}
