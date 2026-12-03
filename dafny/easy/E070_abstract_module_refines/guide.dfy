/* Guide for E070 (Refine an abstract max).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E070_abstract_module_refines/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E070` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no max, no comparison).
Assumed: Dafny basics (functions, methods and lemmas with `requires`/`ensures`, `if … then … else`).
Modules here are nested inside E070Guide; at the top level of a file they work the same way.
*/
module E070Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Bigger(x) = some integer bigger than x. R1_Spec declares it with a contract and no body;
  // R1_Impl gives it the body x + 1. W1 does the same with a method Halve(x) (x divided by 2).

  // ==== Part R ===============================================================================

  // R1 · `abstract module A { function F(..): T ensures Q }`, `module B refines A { function F(..): T
  // { body } }`, and the abstract import `import S : A` with its instantiation `import S = B`.
  // Inside A, F has no body: the CONTEXT holds only its ensures (the contract), and lemmas in A
  // are proved from the contract alone. `refines` copies A into B; B repeats F's signature (same
  // parameter names) and gives a body, which adds a GOAL: the body must meet the inherited ensures,
  // and the errors point back at A's ensures lines. In B the body is known. `import S : A` means
  // "some module that refines A": through S only the contract is known. A concrete module that
  // refines the client fills S in with `import S = B`, and there S.F has B's body.
  abstract module R1_Spec {
    function Bigger(x: int): int
      ensures Bigger(x) > x                 // ◀ R1

    lemma TwoSteps(x: int)
      ensures Bigger(Bigger(x)) > x + 1
    {
      // ? assert Bigger(3) > 3;
      // ? assert Bigger(3) == 4;
    }
  }

  module R1_Impl refines R1_Spec {
    function Bigger(x: int): int {
      x
      + 1                                   // ◀ R1
    }

    lemma SeeBody()
    {
      // ? assert Bigger(5) == 6;
    }
  }

  abstract module R1_Client {
    import S : R1_Spec

    lemma Pos()
      ensures S.Bigger(0) > 0
    {
      // ? assert S.Bigger(0) == 1;
    }
  }

  module R1_Concrete refines R1_Client {
    import S = R1_Impl

    lemma SeeImpl()
    {
      // ? assert S.Bigger(1) == 2;
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 on a method. An abstract module may also declare a method with no body. The refining
  // module repeats the signature and writes the body, which must meet the inherited ensures (the
  // requires is inherited too, and B may not add one). A client that imports the abstract module
  // calls the method and knows only its ensures, which here pin the result down.
  abstract module W1_Spec {
    method Halve(x: int) returns (r: int)
      requires x >= 0
      ensures 2 * r <= x < 2 * r + 2
  }

  module W1_Impl refines W1_Spec {
    method Halve(x: int) returns (r: int)
    {
      r := 0;
      r := x / 2;                           // ◀ W1
    }
  }

  abstract module W1_Client {
    import H : W1_Spec

    method Quarter(x: int) returns (q: int)
      requires x >= 0
      ensures 4 * q <= x
    {
      var h := H.Halve(x);
      // ? assert h == x / 2;
      q := H.Halve(h);
    }
  }
}
