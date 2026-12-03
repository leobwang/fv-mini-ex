/* Guide for E002 (Max of two).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E002_max_of_two/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E002` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: none; R2 already combines two calls. The exercise is the combination.
Assumed: E001 (methods with an out-parameter, `ensures`, assignment, `if … else`).
*/
module E002Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Two small methods to call: Up (in R1) returns a number bigger than x, Twice (in R2) returns
  // 2 * x. Each body is hidden from its callers: they see only the `ensures` lines.

  // ==== Part R ===============================================================================

  // R1 · a call `var t := M(e);` changes the CONTEXT: M's `ensures`, with M's parameters replaced
  // by the arguments e and M's out-parameter by t, become known after the call. Nothing else does:
  // the caller never sees M's body. `var t := …` declares a new local variable t (its type, here
  // int, comes from M's out-parameter).
  method Up(x: int) returns (r: int)
    ensures r > x                 // ◀ R1
  {
    r := x + 1;
  }

  method R1_call(x: int) returns (r: int)
    ensures r >= x + 1
  {
    var t := Up(x);
    // ? assert t > x;
    // ? assert t == x + 1;
    r := t;
  }

  // R2 · `r := M(r);` assigns an EXISTING variable from a call, and changes the CONTEXT: M's
  // `ensures` now describe the new r, with the old r as the argument. What was known about r
  // before is about the old value: it still helps to prove facts about the new r, but it is no
  // longer a fact about r.
  method Twice(x: int) returns (r: int)
    ensures r == 2 * x
  {
    r := x + x;
  }

  method R2_chain(x: int) returns (r: int)
    ensures r == 4 * x
  {
    r := Twice(x);
    // ? assert 2 * x == r;
    r := Twice(r);                // ◀ R2
    // ? assert r == 2 * (2 * x);
    // ? assert r == 2 * x;
  }
}
