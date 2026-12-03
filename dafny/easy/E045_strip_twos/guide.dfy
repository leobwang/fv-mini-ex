/* Guide for E045 (Strip factors of two).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E045_strip_twos/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E045` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: none (an easy problem); the SKELETON in problem.dfy says how R1–R3 combine.
Assumed: Dafny basics (methods, `requires`/`ensures`, `while` loops with invariants, `nat`, `%`).
*/
module E045Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // None: every entry is a method on plain `nat`s. The loops drop a decimal digit, subtract one
  // number from another, or take away 3.

  // ==== Part R ===============================================================================

  // R1 · `decreases e` changes the GOAL LIST: every pass must make e smaller, and e must stay
  // >= 0 (automatic for a `nat`). Dafny guesses e only from a guard built with <, <=, >, >= or
  // != (`i < n` gives n - i). An == guard such as `x % 10 == 9` gives it nothing to guess from,
  // so the loop needs the clause. The measure is the variable that shrinks on every pass.
  method R1_drop_nines(x0: nat) returns (x: nat)
    ensures x % 10 != 9
  {
    x := x0;
    while x % 10 == 9
      decreases x            // ◀ R1
    {
      // ? assert x > 0;
      // ? assert x / 10 < x;
      x := x / 10;
    }
  }

  // R2 · an invariant that the termination proof needs changes the GOAL LIST: the measure must
  // shrink on every pass, and that is often true only under a fact about the loop's variables.
  // Here x + y shrinks only if the number taken away is positive: subtracting 0 changes nothing.
  // `requires a > 0 && b > 0` is known at the start, but facts about variables the loop changes
  // are forgotten inside the loop unless they are invariants.
  method R2_subtract(a: nat, b: nat) returns (x: nat, y: nat)
    requires a > 0 && b > 0
    ensures x == y
  {
    x, y := a, b;
    while x != y
      invariant x > 0        // ◀ R2
      invariant y > 0        // ◀ R2
      decreases x + y
    {
      // ? assert x > 0 && y > 0;
      // ? assert x > y;
      if x > y { x := x - y; } else { y := y - x; }
    }
  }

  // R3 · a conserved-quantity invariant `invariant n == F(vars)` changes the GOAL LIST: it says
  // how the input n can be rebuilt from the loop's current variables. Each pass changes the
  // variables but not that value, so the invariant is kept; after the loop it, together with the
  // negated guard, gives the postcondition.
  method R3_divide(n: nat) returns (q: nat, r: nat)
    ensures n == 3 * q + r && r < 3
  {
    q, r := 0, n;
    while r >= 3
      invariant n == 3 * q + r   // ◀ R3
    {
      q, r := q + 1, r - 3;
      // ? assert n == 3 * q + r;
    }
    // ? assert r < 3;
  }
}
