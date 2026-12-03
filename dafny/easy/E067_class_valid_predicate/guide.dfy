/* Guide for E067 (Class invariant Valid()).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E067_class_valid_predicate/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E067` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no ranges, no widths).
Assumed: Dafny basics (methods, `requires`/`ensures`) and classes: fields, constructors,
`modifies this`, `old(field)` (E065).
*/
module E067Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A Tank holds `level` units of water and can hold at most `cap`. Inv() is its class
  // invariant: the level is between 0 and the capacity.
  class Tank {
    var level: int
    var cap: int

    // ==== Part R =============================================================================

    // R1 · `ghost predicate Inv() reads this` names a fact about this object's fields. A
    // function or predicate reads NO object unless its `reads` clause lists it, so without
    // `reads this` the body may not mention level or cap (the probe below is that broken
    // version: "insufficient reads clause to read field"). `ghost` means it exists for proofs only.
    // `requires Inv()` changes the CONTEXT of a method: Inv's body (0 <= level <= cap) is known
    // at the start, so facts that follow from it are known too.
    ghost predicate Inv()
      reads this
    {
      0 <= level <= cap
    }
    // ? ghost predicate NoFrame() { 0 <= level }

    method R1_room() returns (r: int)
      requires Inv()            // ◀ R1
      ensures r >= 0
    {
      // ? assert level <= cap;
      r := cap - level;
    }

    // ==== Part W =============================================================================

    // W1 · R1 + `modifies this`: a method that changes fields must give the invariant back.
    // `requires Inv()` says the old fields satisfied it; `ensures Inv()` is re-proved from the
    // NEW field values, and the verifier unfolds Inv's body for that by itself.
    method W1_pour(x: nat)
      requires Inv()            // ◀ W1
      requires level + x <= cap
      modifies this
      ensures Inv() && level == old(level) + x
    {
      // ? assert 0 <= level;
      level := level + x;
      // ? assert Inv();
    }
  }
}
