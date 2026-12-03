/* Guide for E001 (Absolute value).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E001_abs/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E001` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no absolute value).
Assumed: nothing beyond reading code: `int` values and the operators `+ - < <= > >= == && || !`.
*/
module E001Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // None: every entry is a method on plain `int`s. The result is always called `r`.

  // ==== Part R ===============================================================================

  // R1 · `method M(x: int) returns (r: int) ensures Q` with an assignment `r := e;`. The `ensures`
  // lines (postconditions) are the GOAL LIST: each must hold at the end of the method, about the final value of the
  // out-parameter r (and the input x). An assignment `r := e;` changes the CONTEXT: afterwards the
  // verifier knows r == e, and it forgets what r was before.
  method R1_assign(x: int) returns (r: int)
    ensures r == x + 1
    ensures r > x
  {
    r := x;
    // ? assert r == x;
    r := r + 1;            // ◀ R1
    // ? assert r == x + 1;
  }

  // R2 · `if c { A } else { B }` changes the CONTEXT: inside A the verifier knows c, inside B it
  // knows !c. Each way through the method is a separate path, and every `ensures` is proved on
  // each path. After the `if`, it knows only what holds on both paths.
  method R2_if(x: int) returns (r: int)
    ensures r >= 0
    ensures r >= x
  {
    r := x;
    // ? assert r >= 0;
    if x < 0 {
      // ? assert -x > 0;
      r := 0;              // ◀ R2
    } else {
      // ? assert x >= 0;
    }
    // ? assert r == 0;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: clamp x into the closed range 0 to 10 (0 <= r and r <= 10). Dafny chains
  // comparisons: `0 <= r <= 10` means `0 <= r && r <= 10`. The second `ensures` is a disjunction
  // (`||`): on each path ONE side must hold, and different paths may prove different sides.
  method W1_clamp(x: int) returns (r: int)
    ensures 0 <= r <= 10
    ensures r == x || r == 0 || r == 10
  {
    r := x;
    if r < 0 { r := 0; }           // ◀ W1
    // ? assert 0 <= r;
    // ? assert r == x || r == 0;
    if r > 10 { r := 10; }         // ◀ W1
    // ? assert r == 10;
  }
}
