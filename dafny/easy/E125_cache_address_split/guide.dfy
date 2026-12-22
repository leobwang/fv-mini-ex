/* Guide for E125 (Cache address split).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet). A probe that is an
    `ensures` line asks the same about the function's body.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E125_cache_address_split/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E125` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entries combined, on objects that are not the exercise's (a stopwatch, two fields).
Assumed: Dafny basics (functions, methods, `requires`/`ensures`, assignments, integer arithmetic).
*/
module E125Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A stopwatch. A reading t: nat counts the seconds since it started. A minute has MIN seconds
  // and an hour HOUR minutes, so the reading t = 3725 shows as 1:02:05 (1 hour, 2 minutes,
  // 5 seconds).
  const MIN: nat := 60
  const HOUR: nat := 60

  // ==== Part R ===============================================================================

  // R1 · `x / m` and `x % m` with a constant m > 0 change the CONTEXT: for every x: nat,
  // 0 <= x % m < m and x == x / m * m + x % m, with no step. So x % m is the low part (the
  // seconds past the last whole minute) and x / m the rest (the whole minutes). A `const`'s
  // value is known everywhere, so m > 0 needs no step either.
  lemma R1_divmod(t: nat) {
    // ? assert 3725 / MIN == 62 && 3725 % MIN == 5;
    // ? assert 0 <= t % MIN < MIN;
    // ? assert t == t / MIN * MIN + t % MIN;
    // ? assert t / MIN < HOUR;
  }

  // R2 · a field in the middle, `x / m % n`, changes the CONTEXT: x / m drops the low part, and
  // % n then keeps the low part of what is left, so 0 <= x / m % n < n. / and % group left to
  // right, so x / m % n is (x / m) % n. Dividing twice is dividing once by the product:
  // x / m / n == x / (m * n). Here: the minutes shown on the stopwatch, 0 .. 59.
  method R2_shownMinutes(t: nat) returns (m: nat)
    ensures m < HOUR
  {
    m := t / MIN;
    // ? assert m < HOUR;
    m := m % HOUR;                         // ◀ R2
    // ? assert m == t / MIN % HOUR;
    // ? assert t / MIN / HOUR == t / (MIN * HOUR);
    // ? assert t / MIN / HOUR == t / 3600;
  }

  // R3 · a function with a named result and an ensures, `function F(x: nat): (r: nat) ensures
  // P(r) { e }`, changes the GOAL LIST: the body e must satisfy P for every x (the name r
  // stands for e), and every use F(t) then knows P. The body itself is also known at every use,
  // so a fact about F(t) that follows from e needs no ensures.
  function R3_wholeMinutes(t: nat): (w: nat)
    // ? ensures w < HOUR
  {
    t / MIN
  }

  lemma R3_use(t: nat) {
    // ? assert R3_wholeMinutes(t) * MIN <= t;
    // ? assert R3_wholeMinutes(t) < HOUR;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R3: a reading as two fields, the whole minutes and the seconds past them. The
  // seconds are bounded by an ensures (R3); the minutes, the top field, have no % and no bound
  // of their own: they are below HOUR only when the reading is below one hour. Put back
  // together, the two fields give the reading again, and the lemma's body needs nothing (R1).
  function W1_mins(t: nat): nat {
    t / MIN
  }

  function W1_secs(t: nat): (s: nat)
    ensures s < MIN
  {
    t % MIN
  }

  lemma W1_recompose(t: nat)
    requires t < MIN * HOUR                // ◀ W1
    ensures W1_mins(t) * MIN + W1_secs(t) == t
    ensures W1_mins(t) < HOUR
  {
    // ? assert W1_mins(725) == 12 && W1_secs(725) == 5;
  }
}
