/* Guide for H032 (Prime factorization by trial division).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/05_number_theory_and_arithmetic/H032_prime_factorization/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny H032` runs every experiment and
    prints what it says.
  - `tools/check-file` accepts only files inside a problem folder. To verify a scratch copy
    anywhere else with the checker's learner flags:
    `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 2 <path>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on facts that are not the exercise's (no primes, no factor lists).
Assumed: Dafny basics (methods, lemmas, `while` loops with invariants, sequences, `if`, lemma
calls) and division_is_unique (what the verifier knows about `/` and `%`, MulLe, case splits).
*/
module H032Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // MulLe and DivModUnique: the same GIVEN lemmas as in the exercise (proved in
  // division_is_unique). DivModUnique turns "x is q times m plus r, with 0 <= r < m" into the
  // values of x / m and x % m, which the verifier does not find by itself.
  lemma MulLe(a: int, b: int, c: int)
    requires a <= b && c >= 0
    ensures a * c <= b * c
  {
  }

  lemma DivModUnique(x: int, m: int, q: int, r: int)
    requires m > 0 && 0 <= r < m && x == q * m + r
    ensures x / m == q && x % m == r
  {
    if q > x / m {
      MulLe(x / m + 1, q, m);
    } else if q < x / m {
      MulLe(q + 1, x / m, m);
    }
  }

  // Dist(a, b): the distance between positions a and b on a line. Dist(a, b) == 0 exactly when
  // a == b, but the verifier learns that about particular a and b only from the term Dist(a, b).
  function Dist(a: int, b: int): nat { if a <= b then b - a else a - b }

  // ==== Part R ===============================================================================

  // R1 · `decreases e1, e2` on a loop changes the GOAL LIST: each pass must lower the pair
  // lexicographically: e1 goes down (e2 may then do anything), or e1 stays and e2 goes down. The
  // component that goes down must have been >= 0. Here a clock counts down: a minute tick lowers
  // mn and leaves h alone; an hour tick lowers h and resets mn to 59. Dafny's guess from the guard
  // `h > 0` is h alone, which a minute tick does not lower.
  method R1_lex(h0: nat)
  {
    var h: nat, mn: nat := h0, 59;
    while h > 0
      decreases h, mn          // ◀ R1
    {
      if mn > 0 {
        mn := mn - 1;
      } else {
        h, mn := h - 1, 59;
      }
    }
  }

  // R2 · mentioning a term (`assert Dist(t, t) == 0;`) changes the CONTEXT. A `forall` fact
  // (here the invariant "no position below d is t") is used only at terms already in the proof
  // that match its trigger, Dist(k, t). Nothing in the loop mentions Dist(t, t), so the verifier
  // never applies the invariant at k = t. The assert puts that term in; the invariant at k = t
  // then says t is not below d: d <= t, so `t - d` is >= 0 before the step, which is what the
  // decreases check needs (the value after the step may be negative). With the guard, d < t.
  method R2_term(t: int)
    requires t >= 0
  {
    var d := 0;
    while Dist(d, t) > 0
      invariant d >= 0
      invariant forall k :: 0 <= k < d ==> Dist(k, t) > 0
      decreases t - d
    {
      assert Dist(t, t) == 0;  // ◀ R2
      // ? assert d < t;
      d := d + 1;
    }
  }

  // R3 · `DivModUnique(x, m, q, 0);` at a quotient you choose changes the CONTEXT: x % m == 0
  // becomes known. The verifier checks the requires x == q * m + 0 itself (it multiplies out
  // small products), but it never finds a remainder of a product by itself. With x % m == 0 it
  // knows x == (x / m) * m, so a quotient may use x / m.
  lemma R3_rem_zero(x: int, m: int)
    requires m > 0 && x % m == 0
    ensures (3 * x) % m == 0
  {
    // ? assert x == (x / m) * m;
    // ? assert (3 * x) % m == 0;
    DivModUnique(3 * x, m, 3 * (x / m), 0);   // ◀ R3
  }

  // R4 · `forall x | R(x) ensures Q(x) { … }` (a forall STATEMENT) changes the CONTEXT: it
  // proves Q(x) for an arbitrary x with R(x), using the body (here a lemma call at that x), and
  // afterwards `forall x :: R(x) ==> Q(x)` is known. A lemma call needs values for its
  // arguments; inside the forall statement x is one. Here: x / m <= x for every x >= 0, with
  // division_is_unique's MulLe call for one x.
  lemma R4_forall(m: int)
    requires m > 0
    ensures forall x :: x >= 0 ==> x / m <= x
  {
    // ? assert forall x :: x >= 0 ==> x / m <= x;
    forall x | x >= 0 ensures x / m <= x {
      MulLe(1, m, x / m);      // ◀ R4
    }
  }

  // R5 · a bound invariant `forall i :: 0 <= i < |s| ==> s[i] <= c` changes the GOAL LIST of the
  // loop: it is one more invariant to keep, and it is what keeps "s is sorted" true when c is
  // appended. Without it, the verifier knows s is sorted but nothing about how s's elements
  // compare with c, so `s + [c]` is not known sorted. Here c only grows, and is appended on every
  // third pass.
  method R5_bound(n: nat) returns (s: seq<int>)
    ensures forall i, j :: 0 <= i < j < |s| ==> s[i] <= s[j]
  {
    s := [];
    var c := 0;
    for p := 0 to n
      invariant forall i, j :: 0 <= i < j < |s| ==> s[i] <= s[j]
      invariant forall i :: 0 <= i < |s| ==> s[i] <= c    // ◀ R5
    {
      if p % 3 == 0 { s := s + [c]; } else { c := c + 1; }
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R4 + R3 + a case split: no number in lo .. hi - 1 is a multiple of m (remainder 0), so
  // no x with 3 * x in that range is either. The forall statement takes an arbitrary x in range.
  // R3_rem_zero's requires (x % m == 0) holds only in the bad case, so the call sits in that
  // `if`: there it gives (3 * x) % m == 0, which the requires rules out at y = 3 * x (its
  // ensures mentions the term (3 * x) % m, so the requires' forall is used there). That case is
  // impossible; outside the `if` the goal x % m != 0 holds already.
  lemma W1_no_multiple(m: int, lo: int, hi: int)
    requires m > 0 && forall y :: lo <= y < hi ==> y % m != 0
    ensures forall x :: lo <= 3 * x < hi ==> x % m != 0
  {
    forall x | lo <= 3 * x < hi ensures x % m != 0 {
      // ? R3_rem_zero(x, m);
      if x % m == 0 {
        R3_rem_zero(x, m);     // ◀ W1
      }
    }
  }
}
