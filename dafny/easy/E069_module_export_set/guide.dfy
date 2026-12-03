/* Guide for E069 (Use only what is exported).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E069_module_export_set/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E069` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no counter, no Next).
Assumed: Dafny basics (functions, lemmas with `requires`/`ensures`, lemma calls).
*/
module E069Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Grid is a library module. Its export set says what other modules may use:
  //   Side   is REVEALED: other modules see its signature and its body (3);
  //   Width, Area and AreaPos are PROVIDED: other modules see the signature and the
  //          requires/ensures, but not the body (Width is 4 and Area(s) is s * s only in here);
  //   Hidden is not in the export set: other modules cannot even name it.
  // Inside Grid every body is known, so AreaPos is proved with an empty body.
  module Grid {
    export provides Area, AreaPos, Width reveals Side

    function Side(): int { 3 }
    function Width(): int { 4 }
    function Area(s: int): int { s * s }
    lemma AreaPos(s: int) requires s > 0 ensures Area(s) > 0 {}
    function Hidden(): int { 7 }
  }

  // ==== Part R ===============================================================================

  // R1 · `export provides F reveals G` in a module M, and `import X = M` in another module.
  // The import makes M's exported names usable as X.F, X.G. It changes the CONTEXT: for a
  // revealed G the body is known, as for a local function; for a provided F only the signature
  // and the contract are known, so a fact about F's value comes from a provided lemma, whose
  // call adds its ensures (and makes its requires a goal). `reveal X.F();` does not help: it is
  // accepted but reveals nothing.
  module R1_client {
    import G = Grid

    lemma R1_provides()
      ensures G.Area(G.Side()) > 0
    {
      // ? assert G.Side() == 3;
      // ? assert G.Area(3) == 9;
      // ? reveal G.Area(); assert G.Area(3) == 9;
      // ? G.AreaPos(G.Width());
      G.AreaPos(G.Side());     // ◀ R1
      // ? assert G.Area(G.Side()) == 9;
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 twice, nested: a provided function applied to its own result. Each application needs
  // its own lemma call, inner one first: the first call's ensures (Area(Side()) > 0) is the second
  // call's requires.
  module W1_client {
    import G = Grid

    lemma W1_chain()
      ensures G.Area(G.Area(G.Side())) > 0
    {
      G.AreaPos(G.Side());              // ◀ W1
      G.AreaPos(G.Area(G.Side()));      // ◀ W1
      // ? assert G.Area(G.Area(G.Side())) > G.Area(G.Side());
    }
  }
}
