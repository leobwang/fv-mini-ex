/* Guide for E078 (Hide and reveal statements).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E078_hide_and_reveal/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E078` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no Sq, no Dbl).
Assumed: Dafny basics (functions, lemmas, `requires`/`ensures`, `assert`).
*/
module E078Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Two ordinary (non-recursive) functions, and one with a postcondition (`ensures`) of its own.
  function Triple(x: int): int { 3 * x }

  function Inc(x: int): int { x + 1 }

  function Halve(n: nat): nat
    ensures Halve(n) <= n
  { n / 2 }

  // ==== Part R ===============================================================================

  // R1 · `hide *;` changes the CONTEXT. Normally the verifier knows the body of every
  // non-recursive function: Triple(x) is 3 * x. From the statement `hide *;` on, it knows no
  // function body at all, not even for a constant argument. It still knows each function's
  // signature and its own `ensures` (Halve(n) <= n). `hide F;` hides one function only.
  lemma R1_hide(x: int, n: nat) {
    // ? assert Triple(2) == 6;
    hide *;
    // ? assert Triple(x) == 3 * x;
    // ? assert Inc(5) == 6;
    // ? assert Halve(n) <= n;
  }

  // R2 · `reveal F, G;` (a statement) changes the CONTEXT: the bodies of F and G are known again;
  // every other function stays hidden. It undoes `hide`, one name at a time. Write it right after
  // `hide *;`. (`reveal F();`, with parentheses, is the form you will meet for `opaque` functions;
  // after `hide` it works too.)
  lemma R2_reveal(x: int)
    ensures Triple(x) + Inc(x) == 4 * x + 1
  {
    hide *;
    reveal Triple, Inc;                         // ◀ R2
    // ? assert Triple(7) == 21;
    // ? assert Halve(9) == 4;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 on a nested call. The goal Inc(Triple(x)) == 3 * x + 1 needs both bodies: the
  // outer function's and the inner one's. Each reveal is its own line here, so each can be toggled;
  // `reveal Triple, Inc;` is the same as the two lines together.
  lemma W1_nested(x: int)
    ensures Inc(Triple(x)) == 3 * x + 1
  {
    hide *;
    reveal Triple;                              // ◀ W1
    reveal Inc;                                 // ◀ W1
  }
}
