/* Guide for E077 (Lemma call inside an expression).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E077_lemma_call_in_expression/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E077` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no powers of two).
Assumed: Dafny basics (functions, lemmas, `requires`/`ensures`, calling a lemma from a method or
lemma body).
*/
module E077Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Den(n) = n + 1, the size of a group. It is `opaque`: outside a `reveal Den();` the verifier
  // does not see its body, so it does NOT know Den(n) > 0 by itself. The two lemmas below are the
  // only way to learn facts about Den, just as a fact proved by induction is known only through
  // its lemma.
  opaque function Den(n: nat): nat { n + 1 }

  lemma DenPos(n: nat)
    ensures Den(n) > 0
  { reveal Den(); }

  lemma DenAbove(n: nat)
    ensures Den(n) > n
  { reveal Den(); }

  // Quot(x, d) = x / d, rounded down, with the obligation d > 0 written as a `requires`, so that a
  // missing fact shows up as a precondition error at the call.
  function Quot(x: nat, d: nat): nat
    requires d > 0
  { x / d }

  // ==== Part R ===============================================================================

  // R1 · a lemma call `L(a);` written before the expression of a function body changes the
  // CONTEXT of that expression: `L`'s `requires` at `a` become goals, and its `ensures` at `a` are
  // known while the rest of the body is checked. A function body is one expression, not a block
  // of statements, so this prefix form `L(a); e` is how a lemma's fact gets into a function.
  // `assert P; e` is allowed in the same place.
  function R1_PerHead(x: nat, n: nat): nat {
    // ? assert Den(n) > 0;
    DenPos(n);                                    // ◀ R1
    // ? assert Den(n) >= 1;
    Quot(x, Den(n))
  }

  // R2 · a division `x / d` changes the GOAL LIST: the verifier must prove d != 0 at that point,
  // from what it knows there. If it cannot, the message is "possible division by zero", pointing
  // at the `/`. Here the lemma call (R1) comes first, so the division after it is fine; the probe
  // before the call fails with exactly that message.
  function R2_Divide(x: nat, n: nat): nat {
    // ? assert x / Den(n) >= 0;
    DenPos(n);
    // ? assert x / Den(n) == Quot(x, Den(n));
    x / Den(n)
  }

  // R3 · `assert P by { L(a); }` written before the expression changes the CONTEXT too, but only
  // by P: the facts inside the braces (here all of DenAbove's ensures) stay inside them. Use it to
  // say which fact the expression needs. A bare `assert P;` without the block must be proved from
  // what is known already.
  function R3_ByBlock(x: nat, n: nat): nat {
    // ? assert Den(n) > 0 by { }
    assert Den(n) > 0 by { DenAbove(n); }         // ◀ R3
    // ? assert Den(n) > n;
    Quot(x, Den(n))
  }

  // ==== Part W ===============================================================================

  // W1 · R1 twice: a lemma call gives its fact only for the argument it is called with. Two
  // groups, of sizes Den(a) and Den(b), need two calls, one per argument, both before the
  // expression.
  function W1_TwoShares(x: nat, a: nat, b: nat): nat {
    DenPos(a);                                    // ◀ W1
    DenPos(b);                                    // ◀ W1
    Quot(x, Den(a))
    + Quot(x, Den(b))
  }
}
