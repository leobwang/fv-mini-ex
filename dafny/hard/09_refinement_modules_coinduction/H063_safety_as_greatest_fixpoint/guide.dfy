/* Guide for H063 (Safety is a greatest fixpoint).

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
  - From a terminal: `tools/check-file dafny/hard/09_refinement_modules_coinduction/H063_safety_as_greatest_fixpoint/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H063` runs every experiment and prints what it says.
    To try an idea on a scratch copy outside the repo:
    `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 1 <file>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a hopping counter and a parity
counter, no spinlock and no runs of an abstract system).
Assumed: M112 (a greatest predicate on a stream, a greatest lemma with `{:induction false}` and a
recursive call at the next state), E102 (an abstract module and a module that refines it) and
Dafny basics (lemmas, `requires`/`ensures`, sequences, `forall` statements, `var x :| P(x)`).
*/
module H063Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A hopping counter: from x it may hop to x + 1 or to x + 3 (two possible next values: the
  // step is a relation, not a function). Above(x): x is >= 0, and so is every value reachable
  // from x by hops, forever. A chain is a finite hop path: a seq with at least one element and a
  // hop between neighbours. EndsUp(x): every chain that starts at x ends at a value >= 0.
  ghost predicate Hop(x: int, y: int) { y == x + 1 || y == x + 3 }

  greatest predicate Above(x: int) { 0 <= x && forall y :: Hop(x, y) ==> Above(y) }

  ghost predicate Chain(xs: seq<int>)
  {
    |xs| >= 1 && forall i :: 0 <= i < |xs| - 1 ==> Hop(xs[i], xs[i + 1])
  }

  ghost predicate EndsUp(x: int)
  {
    forall xs :: Chain(xs) && xs[0] == x ==> 0 <= xs[|xs| - 1]
  }

  // Tri(n) = 0 + 1 + ... + n (0 for n <= 0). Iter is an induction principle with a FUNCTION
  // parameter J: any property of integers that holds at 0 and is kept by +1 holds at every n.
  function Tri(n: int): int { if n <= 0 then 0 else Tri(n - 1) + n }

  ghost predicate TriNonNeg(k: int) { Tri(k) >= 0 }

  lemma {:induction false} Iter(J: int -> bool, n: nat)
    requires J(0)
    requires forall k :: J(k) ==> J(k + 1)
    ensures J(n)
  {
    if n > 0 { Iter(J, n - 1); }
  }

  // Clear(xs, ys, i): ys is xs with position i set to -1. SomeNeg(ys): ys has a negative element.
  ghost predicate Clear(xs: seq<int>, ys: seq<int>, i: nat) { i < |xs| && ys == xs[i := -1] }

  ghost predicate SomeNeg(ys: seq<int>) { exists k :: 0 <= k < |ys| && ys[k] < 0 }

  // ==== Part R ===============================================================================

  // R1 · `greatest predicate P(x) { Here(x) && forall y :: Step(x, y) ==> P(y) }` changes the
  // CONTEXT where P(x) is known and the GOAL where it must be proved. P(x) means "Here holds at x
  // and at every value reachable from x, forever": the greatest solution of the equation. Known
  // P(x) unfolds ONE level by itself: Here(x), and P(y) for each y with Step(x, y) (here Above at
  // x + 1 and x + 3), but not two hops on (x + 4). As a goal, even at a number, P is an infinite
  // claim that no finite unfolding closes (the last probe): that takes a greatest lemma (R2).
  lemma R1_known(x: int)
    requires Above(x)                             // ◀ R1
    ensures 0 <= x
  {
    // ? assert Above(x + 3);
    // ? assert Above(x + 4);
  }

  lemma R1_goal()
  {
    // ? assert Above(5);
  }

  // R2 · a `forall` statement with a co-call inside changes the GOAL LIST of a greatest lemma.
  // The goal P(x) unfolds to Here(x) and "P(y) for EVERY y with Step(x, y)". When the next values
  // can be listed (Hop has two), one call per next value works (second probe); when they cannot
  // (a step relation with no body, or with an exists inside), write
  //   forall y | Step(x, y) ensures P(y) { L(y); }
  // which proves P(y) for an arbitrary next value y, with the co-call at that y. The form without
  // `ensures`, whose body is the one call, works too (third probe). One call at one next value
  // proves P there only (first probe).
  greatest lemma {:induction false} R2_above(x: int)
    requires 0 <= x
    ensures Above(x)
  {
    forall y | Hop(x, y) ensures Above(y) {
      R2_above(y);                                // ◀ R2
    }
  }
  // ? greatest lemma {:induction false} R2_one(x: int) requires 0 <= x ensures Above(x) { R2_one(x + 1); }
  // ? greatest lemma {:induction false} R2_both(x: int) requires 0 <= x ensures Above(x) { R2_both(x + 1); R2_both(x + 3); }
  // ? greatest lemma {:induction false} R2_short(x: int) requires 0 <= x ensures Above(x) { forall y | Hop(x, y) { R2_short(y); } }

  // R3 · a function-valued parameter `J: T -> bool` changes the GOAL LIST of the call. A lemma
  // can take a property as an argument and state requires about J(x). At the call site pass a
  // lambda `k => Tri(k) >= 0` (or the name of a predicate, first probe): every J(t) in the
  // requires and ensures becomes the lambda's body at t, so the requires are ordinary goals about
  // Tri, and the ensures gives Tri(n) >= 0. A wrong property fails at the requires it breaks
  // (second probe: J(0) is Tri(0) >= 1).
  lemma {:induction false} R3_lambda(n: nat)
    ensures Tri(n) >= 0
  {
    Iter(k => Tri(k) >= 0, n);                    // ◀ R3
  }
  // ? lemma {:induction false} R3_named(n: nat) ensures Tri(n) >= 0 { Iter(TriNonNeg, n); }
  // ? lemma {:induction false} R3_bad(n: nat) ensures Tri(n) >= 1 { Iter(k => Tri(k) >= 1, n); }

  // R4 · induction along a chain: a recursive call at `xs[1..]` changes the CONTEXT. When
  // |xs| > 1, the chain without its first value is a chain by itself (first probe), and the hop
  // xs[0] -> xs[1] is one instance of Chain's forall (second probe), so the call's requires hold
  // and it gives the ensures for xs[1..], indices 1 .. |xs| - 1 of xs. No decreases: xs[1..] is
  // smaller. `{:induction false}` keeps the call necessary.
  lemma {:induction false} R4_chain(xs: seq<int>)
    requires Chain(xs) && 0 <= xs[0]
    ensures forall i :: 0 <= i < |xs| ==> 0 <= xs[i]
  {
    if |xs| > 1 {
      // ? assert Chain(xs[1..]);
      // ? assert Hop(xs[0], xs[1]);
      R4_chain(xs[1..]);                          // ◀ R4
    }
  }

  // R5 · `assert Chain([x]);` changes the CONTEXT: a known `forall xs :: Chain(xs) && … ==> …`
  // (EndsUp(x)) is used only at a sequence the proof mentions. Asserting that the one-element
  // sequence [x] is a chain puts it in, and EndsUp(x) at [x] says its last value, x, is >= 0.
  // To see what is known without the step, comment the step out: an `assert 0 <= x;` written
  // ABOVE the step verifies too, because the step's term [x] is in the same lemma.
  lemma R5_single(x: int)
    requires EndsUp(x)
    ensures 0 <= x
  {
    assert Chain([x]);                            // ◀ R5
  }

  // R6 · prepending changes the CONTEXT: [x] + xs is a chain when xs is one and Hop(x, xs[0]),
  // and index i + 1 of [x] + xs is index i of xs. To prove a `forall xs` fact (EndsUp(y)), write
  // a forall statement over the chains from y; in its body assert that x in front of the chain
  // is a chain from x, so the known EndsUp(x) applies to it. Its last value is the chain's last
  // value (the probe). A statement about EVERY index of [x] + xs needs the shift for every index
  // at once: the second lemma's step.
  lemma R6_prepend(x: int, y: int)
    requires EndsUp(x) && Hop(x, y)
    ensures EndsUp(y)
  {
    forall xs | Chain(xs) && xs[0] == y ensures 0 <= xs[|xs| - 1] {
      // ? assert ([x] + xs)[|xs|] == xs[|xs| - 1];
      assert Chain([x] + xs);                     // ◀ R6
    }
  }

  lemma R6_shift(x: int, xs: seq<int>)
    requires forall i :: 0 <= i < |xs| + 1 ==> 0 <= ([x] + xs)[i]
    ensures forall i :: 0 <= i < |xs| ==> 0 <= xs[i]
  {
    assert forall i :: 0 <= i < |xs| ==> ([x] + xs)[i + 1] == xs[i];   // ◀ R6
  }

  // R7 · a generic lemma in an abstract module changes the CONTEXT of every module that refines
  // it. ParitySpec's Start, Tick and Even have no bodies, so inside ParitySpec nothing is known
  // about them (first probe); EvenForever is proved there from its requires alone. NatParity
  // refines ParitySpec, gives the bodies and inherits EvenForever, already proved: calling it
  // there turns its requires into goals about NatParity's own bodies, true by themselves here
  // (0 is even, + 2 keeps evenness; second probe), and gives the ensures. Without the call, the
  // verifier cannot do the induction on n by itself.
  abstract module ParitySpec {
    type C(!new)

    function Start(): C

    function Tick(c: C): C

    ghost predicate Even(c: C)

    function Run(c: C, n: nat): C { if n == 0 then c else Run(Tick(c), n - 1) }

    lemma {:induction false} EvenForever(c: C, n: nat)
      requires Even(c)
      requires forall x :: Even(x) ==> Even(Tick(x))
      ensures Even(Run(c, n))
    {
      if n > 0 { EvenForever(Tick(c), n - 1); }
    }

    lemma {:induction false} Keep(J: C -> bool, c: C, n: nat)
      requires J(c)
      requires forall x :: J(x) ==> J(Tick(x))
      ensures J(Run(c, n))
    {
      if n > 0 { Keep(J, Tick(c), n - 1); }
    }

    lemma R7_abstract()
    {
      // ? assert Even(Start());
    }
  }

  module NatParity refines ParitySpec {
    type C = nat

    function Start(): C { 0 }

    function Tick(c: C): C { c + 2 }

    ghost predicate Even(c: C) { c % 2 == 0 }

    lemma R7_inherited(n: nat)
      ensures Run(Start(), n) % 2 == 0
    {
      // ? assert Even(Tick(Start()));
      EvenForever(Start(), n);                    // ◀ R7
    }

    // ==== Part W (W1) =========================================================================

    // W1 · R3 + R7: an inherited generic lemma with a function parameter, called from the refining
    // module with a lambda. Keep says: a property that holds at c and is kept by Tick holds after
    // n ticks. Here the property is x >= 5 and the start is 5.
    lemma W1_keep(n: nat)
      ensures Run(5, n) >= 5
    {
      Keep(x => x >= 5, 5, n);                    // ◀ W1
    }
  }

  // R8 · `var i: nat :| Clear(xs, ys, i);` changes the CONTEXT: a known `exists i :: …` gets a
  // name, and then `assert ys[i] < 0;` gives the goal `exists k :: … ys[k] < 0` (SomeNeg) its
  // witness. The verifier never invents a witness for an exists GOAL; it only tries terms the
  // proof mentions. Without the name there is no term to mention (the probe).
  lemma R8_witness(xs: seq<int>, ys: seq<int>)
    requires exists i: nat :: Clear(xs, ys, i)
    ensures SomeNeg(ys)
  {
    var i: nat :| Clear(xs, ys, i);
    assert ys[i] < 0;                             // ◀ R8
  }
  // ? lemma R8_no_name(xs: seq<int>, ys: seq<int>) requires exists i: nat :: Clear(xs, ys, i) ensures SomeNeg(ys) { }

  // ==== Part W (W2) ===========================================================================

  // W2 · R2 + R5 + R6: the converse of a finite-chain property. If every chain from x ends at a
  // value >= 0, then Above(x). Above(x) unfolds to 0 <= x (R5) and Above at every hop y (R2); the
  // co-call at y needs EndsUp(y), which R6 gives.
  greatest lemma {:induction false} W2_converse(x: int)
    requires EndsUp(x)
    ensures Above(x)
  {
    R5_single(x);                                 // ◀ W2
    forall y | Hop(x, y) ensures Above(y) {
      R6_prepend(x, y);                           // ◀ W2
      W2_converse(y);                             // ◀ W2
    }
  }
}
