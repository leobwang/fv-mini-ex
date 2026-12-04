/* Guide for M115 (Railroad crossing: safe forever).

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
  - From a terminal: `tools/check-file dafny/medium/09_refinement_modules_coinduction/M115_railroad_crossing_always_safe/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M115` runs every experiment and prints what it says.
    To try an idea on a scratch copy outside the repo:
    `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 1 <file>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a delay line, no crossing).
Assumed: M112 (a greatest predicate on a stream, a greatest lemma that calls itself at the next
state, `{:induction false}`) and Dafny basics (datatypes, functions, lemmas, `requires`/`ensures`).
*/
module M115Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A machine with two integer registers. Pair(x, y) is its state, and one clock cycle maps it to
  // Step(p): the registers become (y, x + y), as in a Fibonacci generator. The state is an
  // ordinary datatype, not a stream: the machine's run is p, Step(p), Step(Step(p)), …
  // Good(p) is the property we want at every cycle: register x is not negative.
  // Forever(p): Good holds at p and at every state the run from p reaches.
  datatype Pair = Pair(x: int, y: int)

  function Step(p: Pair): Pair { Pair(p.y, p.x + p.y) }

  predicate Good(p: Pair)
  {
    p.x >= 0
  }

  greatest predicate Forever(p: Pair)
  {
    Good(p) && Forever(Step(p))
  }

  // ==== Part R ===============================================================================

  // R1 · `greatest predicate P(s) { Here(s) && P(Next(s)) }` over a STATE (a datatype, not a
  // stream) changes the CONTEXT where P(s) is known and the GOAL where it must be proved. P(s)
  // means "Here holds at s and at every state the run from s reaches": the run is s, Next(s),
  // Next(Next(s)), …, never written down as a stream. Known P(s) unfolds two levels by itself:
  // Here(s), P(Next(s)), Here(Next(s)) and P(Next(Next(s))), but not P three steps on (the fourth
  // probe). As a goal it is an infinite claim: even on a concrete state, and even on a state that
  // never changes (Pair(0, 0) steps to itself), a plain `assert` or lemma cannot prove it (the
  // last probes). That takes a greatest lemma (R3).
  lemma R1_known(p: Pair)
    requires Forever(p)                           // ◀ R1
    ensures Good(Step(p))
  {
    // ? assert Good(p);
    // ? assert Forever(Step(p));
    // ? assert Forever(Step(Step(p)));
    // ? assert Forever(Step(Step(Step(p))));
  }

  lemma R1_goal()
  {
    // ? assert Good(Pair(1, 1)) && Good(Step(Pair(1, 1)));
    // ? assert Forever(Pair(1, 1));
    // ? assert Forever(Pair(0, 0));
  }

  // R2 · an inductive invariant changes the GOAL LIST: one claim about infinitely many cycles
  // becomes three claims about ONE cycle each. Inv holds at the start, Inv is kept by one step
  // (Inv(p) ==> Inv(Step(p))), and Inv implies Good. Good itself is usually not inductive: some
  // Good state steps to a bad one, a counterexample to induction (the probes: Pair(0, -1) is Good,
  // its successor Pair(-1, -1) is not). Strengthen the invariant with a conjunct that rules that
  // state out, here "y is not negative either", because y is what x becomes. Then check the step
  // again: a new conjunct must itself be kept (y becomes x + y, which the two conjuncts give).
  // The conjuncts are written one per line with a leading `&&`, so a line can be commented out.
  ghost predicate Both(p: Pair)
  {
    && p.x >= 0
    && p.y >= 0                                   // ◀ R2
  }

  lemma R2_start() ensures Both(Pair(0, 1)) {}

  lemma R2_kept(p: Pair) requires Both(p) ensures Both(Step(p)) {}

  lemma R2_good(p: Pair) requires Both(p) ensures Good(p) {}

  lemma R2_cti()
  {
    // ? assert Good(Pair(0, -1)) && !Good(Step(Pair(0, -1)));
  }
  // ? lemma R2_good_alone(p: Pair) requires Good(p) ensures Good(Step(p)) {}

  // R3 · the coinduction principle, `greatest lemma {:induction false} L(s) requires I(s)
  // ensures P(s) { L(Next(s)); }`, changes the GOAL LIST. As in M112, it proves P up to a hidden
  // depth, for every depth at once. The goal unfolds to Here(s), which the requires gives, and P
  // of the NEXT state one level shallower, which the recursive call at Next(s) gives. That call
  // has its own goal: the requires at Next(s), which is the invariant's step obligation. So
  // "I holds at the start, is kept, and implies Here" proves P from every state where I holds,
  // and the theorem about one start state is a single call. Here I is written inline as the
  // requires. A call at the same state gives P(s) again, not P(Next(s)) (first declaration
  // probe). Without `{:induction false}` Dafny tries the coinduction by itself, and on this
  // lemma it succeeds with an empty body (second declaration probe).
  greatest lemma {:induction false} R3_forever(p: Pair)
    requires p.x >= 0 && p.y >= 0                 // ◀ R3
    ensures Forever(p)
  {
    R3_forever(Step(p));                          // ◀ R3
  }
  // ? greatest lemma {:induction false} R3_same(p: Pair) requires p.x >= 0 && p.y >= 0 ensures Forever(p) { R3_same(p); }
  // ? greatest lemma R3_auto(p: Pair) requires p.x >= 0 && p.y >= 0 ensures Forever(p) { }

  lemma R3_from_start()
    ensures Forever(Pair(0, 1))
  {
    R3_forever(Pair(0, 1));                       // ◀ R3
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: a 3-stage delay line. Line(a, b, c) holds three registers; each cycle the
  // values move one stage to the front and c + 1 enters at the back: Move(t) = (b, c, c + 1).
  // FrontOk(t): the front register a is never negative, at any cycle. "a >= 0" alone is not
  // inductive: a becomes b. Adding "b >= 0" is not inductive either: b becomes c. Each round of
  // strengthening adds the condition one stage further back, and "c >= 0" closes it (c + 1 >= 0).
  // The lemma W1_forever is R3 with the invariant as its requires; its recursive call needs
  // LineInv(Move(t)), so a missing conjunct shows up at the call as well as in W1_kept.
  datatype Line = Line(a: int, b: int, c: int)

  function Move(t: Line): Line { Line(t.b, t.c, t.c + 1) }

  greatest predicate FrontOk(t: Line)
  {
    t.a >= 0 && FrontOk(Move(t))
  }

  ghost predicate LineInv(t: Line)
  {
    && t.a >= 0
    && t.b >= 0                                   // ◀ W1
    && t.c >= 0                                   // ◀ W1
  }

  lemma W1_kept(t: Line) requires LineInv(t) ensures LineInv(Move(t)) {}

  greatest lemma {:induction false} W1_forever(t: Line)
    requires LineInv(t)
    ensures FrontOk(t)
  {
    W1_forever(Move(t));                          // ◀ W1
  }

  lemma W1_from(n: nat)
    ensures FrontOk(Line(n, n, n))
  {
    W1_forever(Line(n, n, n));                    // ◀ W1
  }
}
