/* Guide for M239 (Context switch saves and restores registers).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet). A probe that is not an
    `assert` is a broken alternative, there to show its error.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/20_processes_and_scheduling/M239_context_switch_register_save/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M239` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a mixing desk, not a CPU).
Assumed: Dafny basics (methods, `requires`/`ensures`, `for` loops with invariants, arrays,
`modifies` and `old`, array2 (2-D arrays) `m[i, j]` with `m.Length0` and `m.Length1`).
*/
module M239Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A mixing desk. faders[c] is the current level of channel c. scenes is an array2 of stored
  // scenes: scenes[s, c] is channel c's level in scene s (one row per scene, one column per
  // channel).
  // Jam(faders): a guest engineer moves the faders, nobody knows how. A method with no body and
  //   only `modifies faders`: a caller learns nothing about what it does, except that it writes
  //   nothing but faders.
  // Wreck(faders, scenes): the same, but it may also write the stored scenes.
  // Tap(scenes): one more on channel 0 of scene 0 (a method with a body and an `ensures`).
  method Jam(faders: array<int>)
    modifies faders

  method Wreck(faders: array<int>, scenes: array2<int>)
    modifies faders, scenes

  method Tap(scenes: array2<int>)
    requires 0 < scenes.Length0 && 0 < scenes.Length1
    modifies scenes
    ensures scenes[0, 0] == old(scenes[0, 0]) + 1
  {
    scenes[0, 0] := scenes[0, 0] + 1;
  }

  // ==== Part R ===============================================================================

  // R1 · writing one cell `m[i, j] := v` of an array2 changes the CONTEXT: afterwards m[i, j] == v,
  // every other cell of m keeps its value (in every row), and every other array is unchanged. It
  // adds two GOALS first: index 0 in range (0 <= i < m.Length0) and index 1 in range
  // (0 <= j < m.Length1). The probe line swaps the two indices.
  method R1_cell(scenes: array2<int>, s: int, c: int)
    requires 0 <= s < scenes.Length0 && 0 <= c < scenes.Length1
    modifies scenes
    ensures scenes[s, c] == 0
  {
    scenes[s, c] := 0;                              // ◀ R1
    // ? assert forall t, j :: 0 <= t < scenes.Length0 && 0 <= j < scenes.Length1 && t != s ==> scenes[t, j] == old(scenes[t, j]);
    // ? scenes[c, s] := 0;
  }

  // R2 · a loop that writes one row r of an array2 needs two invariants, and both change the GOAL
  // LIST. A loop that writes m forgets EVERY cell of m at the loop head, the other rows included:
  //   the part of row r already written is right         (the postcondition with i for the bound)
  //   every other row is untouched                        (m[t, j] == old(m[t, j]) for t != r)
  method R2_blank(scenes: array2<int>, s: int)
    requires 0 <= s < scenes.Length0
    modifies scenes
    ensures forall j :: 0 <= j < scenes.Length1 ==> scenes[s, j] == 0
    ensures forall t, j :: 0 <= t < scenes.Length0 && t != s && 0 <= j < scenes.Length1 ==> scenes[t, j] == old(scenes[t, j])
  {
    for i := 0 to scenes.Length1
      invariant forall j :: 0 <= j < i ==> scenes[s, j] == 0                                                                  // ◀ R2
      invariant forall t, j :: 0 <= t < scenes.Length0 && t != s && 0 <= j < scenes.Length1 ==> scenes[t, j] == old(scenes[t, j])  // ◀ R2
    {
      scenes[s, i] := 0;
    }
  }

  // R3 · `modifies x` on a loop changes the CONTEXT. When the method may write two arrays, a loop
  // that writes either of them forgets every cell of BOTH at the loop head, even the array it never
  // touches. `modifies faders` on the loop says it writes only faders, so scenes keeps what was
  // known about it before the loop. (The longer alternative is an invariant
  // `forall t, j :: … ==> scenes[t, j] == old(scenes[t, j])`.)
  method R3_mute_all(faders: array<int>, scenes: array2<int>)
    requires 0 < scenes.Length0 && 0 < scenes.Length1
    modifies faders, scenes
    ensures forall c :: 0 <= c < faders.Length ==> faders[c] == 0
    ensures scenes[0, 0] == old(scenes[0, 0])
  {
    for i := 0 to faders.Length
      invariant forall c :: 0 <= c < i ==> faders[c] == 0
      modifies faders                               // ◀ R3
    {
      // ? assert scenes[0, 0] == old(scenes[0, 0]);
      faders[i] := 0;
    }
  }

  // R4 · a method call `M(x);` changes the CONTEXT. M's `ensures` become known, with `old` in them
  // meaning "just before this call", and every object M may not modify keeps its value. M's body is
  // never looked at. A method with no body and only `modifies faders` (Jam) therefore tells the
  // caller exactly one thing: nothing but faders changed. faders is an array<int> and scenes an
  // array2<int>, so they are different objects with no `requires a != b`. The probe `Wreck(…)` is
  // the broken alternative: a callee that may write scenes erases everything known about them.
  method R4_calls(faders: array<int>, scenes: array2<int>, c: int)
    requires 0 <= c < faders.Length && 0 < scenes.Length0 && 0 < scenes.Length1
    modifies faders, scenes
    ensures scenes[0, 0] == old(scenes[0, 0]) + 2
  {
    Tap(scenes);
    // ? assert scenes[0, 0] == old(scenes[0, 0]) + 1;
    Jam(faders);
    // ? Wreck(faders, scenes);
    // ? assert scenes[0, 0] - 1 == old(scenes[0, 0]);
    // ? assert faders[c] == old(faders[c]);
    Tap(scenes);                                    // ◀ R4
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: store the faders into scene s, channel by channel, but stop at the first
  // channel whose level is negative (an end marker) and return how many channels were stored.
  // Unlike R2, the loop can stop early, so the part of row s it never reaches must be untouched too,
  // and the faders are only read, so the loop's `modifies scenes` (R3) keeps them.
  method W1_store_until_marker(faders: array<int>, scenes: array2<int>, s: int) returns (n: int)
    requires 0 <= s < scenes.Length0 && faders.Length == scenes.Length1
    modifies faders, scenes
    ensures 0 <= n <= faders.Length
    ensures n < faders.Length ==> faders[n] < 0
    ensures forall j :: 0 <= j < n ==> faders[j] >= 0 && scenes[s, j] == faders[j]
    ensures forall j :: n <= j < faders.Length ==> scenes[s, j] == old(scenes[s, j])
    ensures forall t, j :: 0 <= t < scenes.Length0 && t != s && 0 <= j < scenes.Length1 ==> scenes[t, j] == old(scenes[t, j])
    ensures forall j :: 0 <= j < faders.Length ==> faders[j] == old(faders[j])
  {
    for i := 0 to faders.Length
      invariant forall j :: 0 <= j < i ==> faders[j] >= 0 && scenes[s, j] == faders[j]
      invariant forall j :: i <= j < faders.Length ==> scenes[s, j] == old(scenes[s, j])                                       // ◀ W1
      invariant forall t, j :: 0 <= t < scenes.Length0 && t != s && 0 <= j < scenes.Length1 ==> scenes[t, j] == old(scenes[t, j])  // ◀ W1
      modifies scenes                                                                                                      // ◀ W1
    {
      if faders[i] < 0 {
        return i;
      }
      scenes[s, i] := faders[i];
    }
    n := faders.Length;
  }
}
