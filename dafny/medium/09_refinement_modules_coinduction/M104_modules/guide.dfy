/* Guide for M104 (Modules).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/09_refinement_modules_coinduction/M104_modules/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M104` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (Max and Min, no absolute value).
Assumed: Dafny basics (functions, lemmas and lemma calls, methods, `requires`/`ensures`).
*/
module M104Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Lib is a small library: Max with two lemmas about it, and Min. The modules after it are its
  // clients. Lib's export set (R1, R2) decides what a client sees of each name.
  module Lib {
    export
      provides Max, MaxUpper, MaxIsOne, Min
      reveals Min                                   // ◀ R2

    function Max(x: int, y: int): int { if x < y then y else x }

    // Inside Lib every body is visible: the verifier unfolds Max here, so `{}` proves both lemmas.
    lemma MaxUpper(x: int, y: int) ensures x <= Max(x, y) && y <= Max(x, y)
    {
      // ? assert Max(2, 1) == 2;
    }

    lemma MaxIsOne(x: int, y: int) ensures Max(x, y) == x || Max(x, y) == y {}

    function Min(x: int, y: int): int { if x < y then x else y }
  }

  // ==== Part R ===============================================================================

  module OpenedClient {
    import opened Lib

    // R1 · `export provides F, L` changes the CONTEXT of every module that imports Lib: there F
    // and L exist, with their signatures and `ensures`, but F's body is hidden. The verifier
    // cannot unfold Max here, so every fact about it must come from calling an exported lemma.
    method R1_provides(x: int, y: int) returns (m: int)
      ensures x <= m
    {
      // ? assert Max(1, 2) == 2;
      MaxUpper(x, y);                               // ◀ R1
      m := Max(x, y);
    }

    // R2 · `reveals G` in the export set changes the CONTEXT of importers: G's body is exported
    // too, so a client can unfold G as if it were its own. Min is revealed (the ◀ R2 line in Lib);
    // Max is only provided.
    method R2_reveals()
    {
      assert Min(3, 5) == 3;
      // ? assert Max(3, 5) == 5;
    }

    // R3 · `import opened Lib` changes the NAMES in scope: Lib's exported names can be written
    // unqualified (Max, MaxIsOne); the qualified form Lib.Max still works and is the same function.
    lemma R3_opened(x: int)
      ensures Max(x, x) == x
    {
      // ? assert Lib.Max(x, x) == Max(x, x);
      MaxIsOne(x, x);                               // ◀ R3
    }
  }

  module AliasClient {
    import L = Lib

    // R4 · `import L = Lib` changes the NAMES in scope: Lib's names are reachable only through the
    // alias, as L.Max and L.MaxUpper (plain Max is an unresolved identifier). The export set still
    // applies: L.Max's body stays hidden.
    lemma R4_alias(x: int, y: int)
      ensures y <= L.Max(x, y)
    {
      // ? assert L.Max(1, 2) == 2;
      L.MaxUpper(x, y);                             // ◀ R4
    }
  }

  // ==== Part W ===============================================================================

  module W1Client {
    import opened Lib

    // W1 · R1 + R3: a method whose two postconditions need two different exported lemmas. Each
    // call supplies one fact about Max(x, y); the assignment then makes m that value.
    method W1_larger(x: int, y: int) returns (m: int)
      ensures y <= m
      ensures m == x || m == y
    {
      MaxUpper(x, y);                               // ◀ W1
      MaxIsOne(x, y);                               // ◀ W1
      m := Max(x, y);
    }
  }

  module W2Client {
    import L = Lib

    // W2 · R4 + choosing the lemma's arguments: a fact about a nested Max. The verifier does not
    // instantiate an exported lemma by itself; call it at exactly the arguments the goal mentions,
    // even compound ones. Argument arithmetic is fine: L.Max(x - y + y, z) is L.Max(x, z) to it.
    lemma W2_chain(x: int, y: int, z: int)
      ensures x <= L.Max(L.Max(x, y), z)
    {
      // ? assert L.Max(x - y + y, z) == L.Max(x, z);
      L.MaxUpper(x, y);                             // ◀ W2
      L.MaxUpper(L.Max(x, y), z);                   // ◀ W2
    }
  }
}
