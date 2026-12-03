/* Guide for E005 (Sum of a range).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E005_sum_of_a_range/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E005` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no sums, no ranges lo .. hi).
Assumed: functions with an `if … then … else …` body, `requires`, and `int`/`nat`.
*/
module E005Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // None: every entry is a recursive function on plain `int`s that counts steps.

  // ==== Part R ===============================================================================

  // R1 · `decreases e` with an expression e changes the GOAL LIST: at every recursive call the
  // verifier must prove that e got smaller and that e was at least 0 before the call. Without a
  // clause Dafny uses the tuple of parameters (here x, limit), compared left to right: it
  // decreases if x decreases (and x was >= 0 before the call), or if x is unchanged and limit
  // decreases. Here x goes UP at the call; the distance to the limit, limit - x, goes down.
  // R1_Doublings(x, limit) counts how many times x doubles before it reaches limit.
  function R1_Doublings(x: int, limit: int): nat
    requires x >= 1
    decreases limit - x                    // ◀ R1
  {
    if x >= limit then 0 else 1 + R1_Doublings(2 * x, limit)
  }

  // R2 · the `if` guard changes the CONTEXT: in the else branch the verifier knows the guard is
  // false, and from that alone it must show the measure is at least 0 at the call. Here there is
  // no clause, so the measure is the parameter k. A guard `k == 0` alone lets the else branch run
  // with a negative k (k = 1 calls R2_Down(-1)), so the guard must also send k < 0 to the base case.
  function R2_Down(k: int): nat
    // ? decreases k + 10
    // ? decreases k - 10
  {
    if k == 0
       || k < 0                            // ◀ R2
    then 0
    else 1 + R2_Down(k - 2)
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: climb from pos to goal in steps of `step`; count the steps. The measure is the
  // distance left, goal - pos (R1). In the else branch the guard is false, so the distance is
  // positive at the call (R2). The last step may overshoot: then the distance becomes negative
  // INSIDE the call, which is fine, because that call takes the base case and makes no call.
  function W1_Climb(pos: int, goal: int, step: int): nat
    requires step >= 1
    decreases goal - pos                   // ◀ W1
  {
    if pos >= goal then 0
    else
      // ? assert goal - pos > 0;
      // ? assert goal - (pos + step) >= 0;
      1 + W1_Climb(pos + step, goal, step)
  }
}
