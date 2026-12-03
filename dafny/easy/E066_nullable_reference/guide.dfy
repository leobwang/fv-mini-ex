/* Guide for E066 (Next value or own value).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet). A probe that is not
    an `assert` shows a broken line on purpose: it fails with the error written in cheatsheet.md.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E066_nullable_reference/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E066` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no "own value" fallback).
Assumed: Dafny basics (methods, `requires`/`ensures`, `if … else`, `==>`), and a class with fields
read as `c.f` (E065).
*/
module E066Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A Cell holds a number v and a reference link to another Cell, or null when there is none.
  // `Cell?` is the type "a Cell or null"; plain `Cell` is "a Cell, never null".
  class Cell {
    var v: int
    var link: Cell?
  }

  // ==== Part R ===============================================================================

  // R1 · a nullable reference `c: Cell?` changes the GOAL LIST: every field read `c.v` adds the
  // goal c != null, reported as "target object might be null". Inside `if c != null { … }` that
  // goal is in the CONTEXT, so the read is allowed there. A reference of type `Cell` (no `?`) is
  // never null: the verifier knows that by its type and asks nothing.
  method R1_nullable(c: Cell?) returns (r: int)
    ensures c != null ==> r == c.v
    ensures c == null ==> r == 0
  {
    r := 0;
    // ? assert c != null;
    // ? r := c.v;
    if c != null {
      r := c.v;                // ◀ R1
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 on a field: the number two links away from x, or 0 if either link is missing.
  //   x has type Cell, so x itself is never null and x.v needs no test (writing `x != null` is
  //   even rejected: a warning, "this comparison with 'null' will always return 'true'", and
  //   warnings are errors here); x.link and x.link.link have type Cell?;
  //   test each link before reading through it, left to right: `&&` evaluates its right side
  //   only when the left side holds, so the right side may read through the link the left
  //   side tested (the same holds for `==>` in an ensures).
  method W1_two_links(x: Cell) returns (r: int)
    ensures x.link != null && x.link.link != null ==> r == x.link.link.v
    ensures x.link == null || x.link.link == null ==> r == 0
  {
    // ? r := x.v;
    // ? assert x.link != null;
    // ? if x.link.link != null && x.link != null { r := 1; }
    r := 0;
    if x.link != null && x.link.link != null {
      r := x.link.link.v;      // ◀ W1
    }
  }
}
