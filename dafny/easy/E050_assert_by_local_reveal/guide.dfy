/* Guide for E050 (Reveal inside assert-by).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E050_assert_by_local_reveal/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E050` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no Clamp).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, `assert`), an `opaque function` and the
`reveal F();` statement (E049), and a lemma call `L(x);`.
*/
module E050Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Grade(score) = 1 for a pass (score at least 50), 0 for a fail. `opaque`: its body is hidden
  // until a `reveal Grade();`.
  opaque function Grade(score: int): int { if score >= 50 then 1 else 0 }

  // PassFrom50: every score of at least 50 passes. Its own proof reveals Grade at top level; a
  // caller learns only its ensures.
  lemma PassFrom50(score: int)
    requires score >= 50
    ensures Grade(score) == 1
  {
    reveal Grade();
  }

  // ==== Part R ===============================================================================

  // R1 · `assert P by { … }` changes the GOAL: P is proved with the block's statements, and only
  // P comes out. Inside the block the reveal makes Grade's body known; after the closing brace
  // the body is hidden again, and the CONTEXT has gained P alone.
  lemma R1_assert_by()
    ensures Grade(70) == 1
  {
    // ? assert Grade(70) == 1;
    assert Grade(70) == 1 by {
      reveal Grade();                  // ◀ R1
      // ? assert Grade(20) == 0;
    }
    // ? assert Grade(30) == 0;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 versus a top-level reveal. `reveal Grade();` as a statement of its own also proves
  // the ensures, but from that line to the end of the lemma Grade's body is known for every
  // argument: the definition leaks into everything after it.
  lemma W1_top_level_reveal()
    ensures Grade(80) == 1
  {
    reveal Grade();                    // ◀ W1
    // ? assert Grade(10) == 0;
  }

  // W2 · R1 + a lemma call. The block may hold any proof, here a lemma call, and it sees the
  // outer context (the requires). The call's ensures, like a reveal, stays inside the block;
  // only the asserted fact comes out.
  lemma W2_lemma_in_block(s: int)
    requires s >= 60
    ensures Grade(s - 10) == 1
  {
    assert Grade(s - 10) == 1 by {
      // ? assert s - 10 >= 50;
      PassFrom50(s - 10);              // ◀ W2
    }
  }
}
