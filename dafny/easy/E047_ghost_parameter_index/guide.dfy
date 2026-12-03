/* Guide for E047 (Ghost parameter as a promise).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E047_ghost_parameter_index/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E047` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no search for a value).
Assumed: Dafny basics (methods, `requires`/`ensures`, `while` loops with `invariant` and
`decreases`, ghost variables, function types such as `nat -> bool` and lambdas `r => r >= 5`).
*/
module E047Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // None of its own: every entry waits for a signal `ready: nat -> bool` (ready(t) means "the
  // signal is on at time t"), starting at time `now`. Compiled code can test ready(t) at any t,
  // but nothing compiled says WHEN it comes on.

  // ==== Part R ===============================================================================

  // R1 · `ghost deadline: nat` as a method parameter changes the CONTEXT: inside the method
  // deadline is a value like any other in specifications (invariants, decreases, assert), and the
  // `requires` about it is known (here: the signal is on at time deadline). Compiled code may not
  // read it: `t := deadline;` is a resolution error ("ghost variables such as deadline are allowed
  // only in specification contexts"), and so is `if deadline == 0 { t := 1; }` ("assignment to
  // non-ghost variable is not allowed in this context, because the statement is in a ghost
  // context"). The caller passes an argument, which is checked against `requires` and erased.
  // Here the loop guard !ready(t) gives Dafny no termination measure; the promise does.
  method R1_wait(ready: nat -> bool, now: nat, ghost deadline: nat) returns (t: nat)
    requires now <= deadline && ready(deadline)
    ensures now <= t && ready(t)
  {
    t := now;
    // ? assert ready(deadline);
    while !ready(t)
      invariant now <= t
      invariant t <= deadline   // ◀ R1
      decreases deadline - t    // ◀ R1
    {
      // ? assert t < deadline;
      t := t + 1;
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 on the way out: a ghost OUT-parameter `returns (t: nat, ghost waited: nat)`. The method
  // may assign it from compiled values (`waited := waited + 1;`), its `ensures` may mention it, and
  // it is erased at run time. Like a ghost variable in a loop, it is forgotten by the loop unless
  // an invariant ties it to compiled state.
  method W1_count(ready: nat -> bool, now: nat, ghost deadline: nat) returns (t: nat, ghost waited: nat)
    requires now <= deadline && ready(deadline)
    ensures ready(t) && t == now + waited
  {
    t, waited := now, 0;
    while !ready(t)
      invariant now <= t <= deadline
      invariant t == now + waited   // ◀ W1
      decreases deadline - t
    {
      t, waited := t + 1, waited + 1;
    }
    // ? assert waited <= deadline - now;
  }

  // W2 · the caller's side of R1 and W1. A call passes a value for the ghost parameter (here 7);
  // the caller must prove the `requires` at that value, and the value is erased at run time. A
  // ghost out-parameter can only land in a ghost variable: `var t, w := W1_count(..);` makes w
  // ghost. The promise says only that the signal comes on by time 7, not when.
  method W2_call() {
    var t, w := W1_count(r => r >= 5, 2, 7);
    // ? assert t >= 5;
    // ? assert w == 3;
    // ? var u := R1_wait(r => r >= 5, 2, 3);
  }
}
