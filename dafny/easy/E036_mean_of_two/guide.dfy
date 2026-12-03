/* Guide for E036 (Mean of two).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E036_mean_of_two/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E036` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects (no means).
Part W: entries combined, on objects that are not the exercise's (a third, not a mean).
Assumed: Dafny methods with `ensures`, `int` arithmetic, assignments, and a `function` whose body
is one expression.
Some wrong lines are TYPE errors, not verification errors: Dafny then verifies nothing in the file.
Those lines are quoted in the comments below (and in cheatsheet.md, with the exact message); paste
one in to see it, then remove it.
*/
module E036Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Third(t) is a third of the real t (used in W1). Every R entry is a method on plain `real`s
  // and `int`s.
  function Third(t: real): real { t / 3.0 }

  // ==== Part R ===============================================================================

  // R1 · `x / d` on reals changes the GOAL: d != 0.0 must be known there ("possible division by
  // zero"). After `r := x / 4.0;` it changes the CONTEXT: the verifier knows r == x / 4.0, and
  // linear facts such as r * 4.0 == x follow by themselves. A real literal needs a decimal point:
  // 4.0, 0.5, 0.0. `4` is an int, and Dafny never mixes the two: `x / 4` is the type error "type
  // of right argument to / (int) must agree with the result type (real)". Reals are exact
  // (mathematical) numbers, not floats, so 0.1 + 0.2 == 0.3 holds.
  method R1_real(x: real, d: real) returns (r: real)
    ensures 4.0 * r == x
  {
    r := x;
    // ? assert 0.1 + 0.2 == 0.3;
    // ? assert 1.0 / 3.0 * 3.0 == 1.0;
    // ? r := x / d;
    r := x / 4.0;            // ◀ R1
    // ? assert r * 4.0 == x;
  }

  // R2 · `n as real` changes the CONTEXT: the verifier knows it is the same number as n, and that
  // `as real` agrees with + and with comparisons ((n + 1) as real == n as real + 1.0). Without
  // it, `r := n;` is the type error "RHS (of type int) not assignable to LHS (of type real)".
  // Convert BEFORE dividing: `(n / 2) as real` is int division first (7 / 2 == 3), then
  // conversion, and is not n as real / 2.0.
  method R2_as_real(n: int) returns (r: real)
    ensures n as real < r < n as real + 1.0
  {
    r := 0.0;
    // ? assert (7 / 2) as real == 3.0;
    // ? assert (n / 2) as real == n as real / 2.0;
    // ? assert (n + 1) as real == n as real + 1.0;
    r := n as real + 0.5;    // ◀ R2
  }

  // R3 · `r.Floor` changes the CONTEXT: for every real r the verifier knows
  // r.Floor as real <= r < r.Floor as real + 1.0, so r.Floor is the largest int <= r. It rounds
  // DOWN, also for negatives ((-2.5).Floor == -3). The other way back to int, `r as int`, changes
  // the GOAL: "r is a whole number" must be proved ("the real-based number must be an integer"),
  // and `c := r;` is the type error "RHS (of type real) not assignable to LHS (of type int)".
  // Here Floor gives the ceiling: round -r down, negate.
  method R3_ceil(r: real) returns (c: int)
    ensures r <= c as real < r + 1.0
  {
    c := 0;
    // ? assert (-2.5).Floor == -3;
    // ? assert (-2.5).Floor == -2;
    // ? assert r.Floor as real <= r < r.Floor as real + 1.0;
    // ? c := r as int;
    c := -((-r).Floor);      // ◀ R3
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R1 + R3: a third of an int, rounded down. The order matters: convert the int with
  // `as real` (R2), apply a function on reals (here Third, which divides by 3.0, R1), and only then
  // round down with .Floor (R3). Afterwards the verifier also knows that this agrees with int
  // division by a positive constant.
  method W1_floor_third(n: int) returns (q: int)
    ensures q as real <= Third(n as real) < q as real + 1.0
  {
    q := 0;
    var t := Third(n as real);
    // ? assert t * 3.0 == n as real;
    // ? assert Third((n / 3) as real) == t;
    q := t.Floor;                 // ◀ W1
    // ? assert q == n / 3;
  }
}
