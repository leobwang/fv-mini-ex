/* Guide for E051 (Explicit trigger).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E051_explicit_trigger/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E051` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a chain of two instances).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, `assert`, `forall` in a formula).
*/
module E051Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Tag(k) is the identity on int. It does nothing; it exists only to be a trigger term.
  function Tag(k: int): int { k }

  // Next(k) is k + 1, used as the trigger of a step rule in W1.
  function Next(k: int): int { k + 1 }

  // Marked(k): a predicate with no body. The verifier knows nothing about it except what a
  // `requires` says about it.
  ghost predicate Marked(k: int)

  // ==== Part R ===============================================================================

  // R1 · `forall k {:trigger T(k)} :: P(k)` in the context. The verifier does not use a known
  // forall at every value: it uses it at a value v only when a term matching the trigger, here
  // Tag(v), appears in the proof (in an assert, a call, an ensures, any expression). Then P(v)
  // joins the CONTEXT. Mentioning the conclusion Marked(3) does not count: it does not match Tag(k).
  lemma R1_fire()
    requires forall k {:trigger Tag(k)} :: Marked(k)
    ensures Marked(3)
  {
    // ? assert Marked(3);
    // ? assert Marked(Tag(3));
    assert Tag(3) == 3;    // ◀ R1
    // ? assert Marked(4);
  }

  // ==== Part W ===============================================================================

  // W1 · R1 twice: a step rule "Marked(k) implies Marked(k + 1)", triggered on Next(k). From
  // Marked(0), reaching Marked(2) takes two instances, k = 0 and k = 1, so the terms Next(0) and
  // Next(1) must both appear. Each instance is one link of the chain.
  lemma W1_chain()
    requires Marked(0)
    requires forall k {:trigger Next(k)} :: Marked(k) ==> Marked(Next(k))
    ensures Marked(2)
  {
    assert Next(0) == 1;   // ◀ W1
    // ? assert Marked(1);
    // ? assert Marked(2);
    assert Next(1) == 2;   // ◀ W1
  }
}
