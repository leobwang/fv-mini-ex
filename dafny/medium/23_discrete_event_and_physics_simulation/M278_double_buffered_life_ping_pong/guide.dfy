/* Guide for M278 (Double-buffered Life on a torus with ping-pong buffers).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/23_discrete_event_and_physics_simulation/M278_double_buffered_life_ping_pong/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M278` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's.
Assumed: Dafny basics (methods, `requires`/`ensures`, `while` loops, arrays, sequences and slices).
*/
module M278Guide {

  // ---- the guide's own objects -------------------------------------------------------------

  // ==== Part R ===============================================================================

  // ==== Part W ===============================================================================
}
