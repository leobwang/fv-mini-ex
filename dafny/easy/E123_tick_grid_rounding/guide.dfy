/* Guide for E123 (Tick-grid rounding).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E123_tick_grid_rounding/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E123` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entries combined, on objects that are not the exercise's (a calendar).
Assumed: Dafny basics (methods, `requires`/`ensures`, assignments, integer arithmetic).
*/
module E123Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A calendar. Days are numbered by d: int, with day 0 a Monday; negative days lie before it
  // (day -1 is the Sunday just before day 0). A week has WEEK days. Day d is a Monday exactly
  // when d is a multiple of WEEK, and day d falls in week number d / WEEK (week 0 is days 0..6,
  // week -1 is days -7..-1).
  const WEEK: int := 7
  predicate IsMonday(d: int) { d % WEEK == 0 }

  // ==== Part R ===============================================================================

  // R1 · `x / m` and `x % m` with a constant m > 0 change the CONTEXT: Dafny's division is
  // Euclidean. For every x, also a negative one, 0 <= x % m < m and x == m * (x / m) + x % m,
  // so x / m rounds DOWN (toward minus infinity) and x - x % m is the multiple of m at or below x.
  // C, Java and Rust round toward zero instead: there -1 / 7 == 0 and -1 % 7 == -1. A `const`'s
  // value is known everywhere.
  lemma R1_euclid(d: int) {
    // ? assert WEEK == 7;
    // ? assert -1 / WEEK == -1 && -1 % WEEK == 6;
    // ? assert -1 / WEEK == 0;
    // ? assert 0 <= d % WEEK < WEEK;
    // ? assert d == WEEK * (d / WEEK) + d % WEEK;
    // ? assert d - d % WEEK <= d < d - d % WEEK + WEEK;
    // ? assert d < 0 ==> d / WEEK == -((-d) / WEEK);
  }

  // R2 · a predicate with a body (`predicate IsMonday(d: int) { d % WEEK == 0 }`) changes the
  // CONTEXT: wherever IsMonday(t) appears, the verifier knows it equals t % WEEK == 0. An ensures
  // `IsMonday(r)` is the goal r % WEEK == 0, with no step to unfold it.
  lemma R2_predicate(d: int, q: int) {
    // ? assert IsMonday(-14);
    // ? assert IsMonday(-1);
    // ? assert IsMonday(WEEK * q);
    // ? assert IsMonday(d - d % WEEK);
  }

  // R3 · `if c { A }` (an if statement; `else { B }` likewise) changes the CONTEXT: c is known
  // inside A (and !c inside B). Each path through the if is checked separately against every
  // ensures, and after the if only what holds on both paths is known. Here: the number of whole
  // weeks needed to cover n days, n / WEEK rounded UP, which needs one more week only when n is
  // not a whole number of weeks.
  method R3_WeeksToCover(n: int) returns (w: int)
    ensures WEEK * (w - 1) < n <= WEEK * w
  {
    w := n / WEEK;
    // ? assert WEEK * w <= n;
    if n % WEEK != 0 {
      // ? assert WEEK * w < n;
      w := w + 1;                       // ◀ R3
    }
    // ? assert n % WEEK != 0;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R3: the Sunday on or before day d. Sundays are the days with d % WEEK == 6, a grid
  // shifted by 6. Start from the Sunday just before d's Monday (R1), and keep d itself when d is
  // already a Sunday (R3).
  method W1_SundayOnOrBefore(d: int) returns (s: int)
    ensures s % WEEK == 6 && s <= d < s + WEEK
  {
    s := d - d % WEEK - 1;
    if d % WEEK == 6 {
      s := d;                           // ◀ W1
    }
  }
}
