/* Guide for H036 (Montgomery reduction (REDC)).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet). A probe that is a
    whole `lemma` line asks the same about that lemma.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/05_number_theory_and_arithmetic/H036_montgomery_reduction/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny H036` runs every experiment and
    prints what it says.
  - `tools/check-file` accepts only files inside a problem folder. To verify a scratch copy
    anywhere else with the checker's learner flags:
    `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 2 <path>`.
Part R: one entry per construct the exercise needs, on the guide's own objects (no Montgomery
form, no modulus with a radix). There is no Part W: the exercise itself combines the entries.
Assumed: Dafny basics (methods, lemmas, `requires`/`ensures`, `if`, `assert`, lemma and method
calls, `var x :| P(x);`), and division_is_unique's toolkit (MulLe, DivModUnique, ModAddMul).
*/
module H036Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // The mod toolkit, the same lemmas the exercise has as GIVEN (proved in division_is_unique).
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

  lemma ModAddMul(a: int, k: int, m: int)
    requires m > 0
    ensures (a + k * m) % m == a % m
  {
    DivModUnique(a + k * m, m, a / m + k, a % m);
  }

  // Fwd: adding n once keeps the remainder mod n. R3 calls it.
  lemma Fwd(z: int, n: int)
    requires n > 0
    ensures (z + n) % n == z % n
  {
    ModAddMul(z, 1, n);
  }

  // Quot(e, d) divides e by d when the division is exact. R5 calls it.
  method Quot(e: int, d: int) returns (t: int)
    requires d > 0 && e % d == 0
    ensures t * d == e
  {
    t := e / d;
  }

  // Combo(p, a, b): p is a whole-number combination of a and b. i and j may be negative.
  ghost predicate Combo(p: int, a: int, b: int) { exists i, j :: p == a * i + b * j }

  // ==== Part R ===============================================================================

  // R1 · `DivModUnique(e, d, w, 0);` changes the CONTEXT: e % d == 0 (and e / d == w) become
  // known. "e is w times d" is an equation; the verifier does not turn it into a remainder by
  // itself. The call's requires e == w * d + 0 is a goal: the verifier multiplies out and uses
  // what it knows about x / d and x % d by itself (first probe), but it never invents w. A wrong w
  // asserted on its own is usually reported on the assert (second probe); some wrong w run out of
  // resource instead.
  lemma R1_multiple(x: int, y: int, d: int)
    requires d > 0 && x % d == 1
    ensures (x * y - y) % d == 0
  {
    // ? assert x * y - y == ((x / d) * y) * d;
    // ? assert x * y - y == ((x / d) * y + 1) * d;
    DivModUnique(x * y - y, d, (x / d) * y, 0);   // ◀ R1
  }

  // R2 · `t := x / d;` then `assert t * d == x;` changes the CONTEXT. With x % d == 0 the
  // division is exact, and in a small context the verifier knows that by itself (the probe
  // lemma below). But when the goals are nonlinear (a bound on t, a remainder of a product with
  // t in it) it does not look for that equation unless you ask: without the assert, the method
  // runs out of resource. The assert itself it proves by itself. Even a probe of the
  // decomposition, written in this method, runs out of resource: the context decides.
  method R2_exact(x: int, y: int, d: int, n: int) returns (t: int)
    requires d > 0 && n > 0 && 0 <= x < n * d && x % d == 0 && (x * y) % n == 1
    ensures 0 <= t < n && ((t * d) * y) % n == 1
  {
    t := x / d;
    assert t * d == x;                            // ◀ R2
  }
  // ? lemma R2_small(x: int, d: int) requires d > 0 && x % d == 0 ensures (x / d) * d == x { }

  // R3 · a lemma call before an assignment changes the CONTEXT with a fact about the value the
  // variable has BEFORE the assignment. Here a negative y gets n added once. Fwd(z, n) is about
  // z + n, the value z is about to take. After `z := z + n;` the fact still holds (it is about
  // values, not names), so the remainder of the new z is known (the probe). Written after the
  // assignment, the call must name the old value: Fwd(z, n) there would be about a different
  // number.
  method R3_fix(y: int, n: int) returns (z: int)
    requires n > 0
    ensures z % n == y % n
  {
    z := y;
    if z < 0 {
      Fwd(z, n);                                  // ◀ R3
      z := z + n;
      // ? assert z % n == y % n;
    }
  }

  // R4 · a nonlinear bound from MulLe at arguments you choose changes the CONTEXT: the one
  // product inequality a * c <= b * c at your a, b, c. The arguments need not appear in the goal
  // as written: here the strict x < n is used as x + 1 <= n. In a lemma of its own the verifier
  // then does the linear rest (multiplying out (x + 1) * d) by itself.
  lemma R4_strict(x: int, n: int, d: int)
    requires 0 < d && 0 <= x < n
    ensures x * d + d <= n * d
  {
    MulLe(x + 1, n, d);                           // ◀ R4
  }

  // R5 · a method call `t := Quot(e, d);` changes the GOAL LIST: Quot's requires at e and d is
  // a goal at the call, and afterwards Quot's ensures at those arguments are known (its body is
  // never seen). A nonlinear requires is not found by itself: a lemma call before the method
  // call supplies it (here R1's lemma). Without it, the error is not a precondition error but
  // "out of resource": the verifier gave up searching.
  method R5_call(x: int, y: int, d: int) returns (t: int)
    requires d > 0 && x % d == 1
    ensures t * d == x * y - y
  {
    R1_multiple(x, y, d);                         // ◀ R5
    t := Quot(x * y - y, d);
  }

  // R6 · a quotient as a term changes the GOAL: x % d == 3 in the requires means
  // x == (x / d) * d + 3 is known (the probe), so x / d is a term you may use in a witness or a
  // certificate. The verifier never invents it: you write it. And the last probe: a multiple of
  // n strictly between -n and n is 0, by itself, when n is one factor.
  lemma R6_quotient_term(x: int, d: int)
    requires d > 0 && x % d == 3
    ensures Combo(3, x, d)
  {
    // ? assert x == (x / d) * d + 3;
    assert 3 == x * 1 + d * (-(x / d));           // ◀ R6
  }
  // ? lemma R6_small_multiple(z: int, n: int, k: int) requires n > 0 && -n < z < n && z == n * k ensures z == 0 { }
}
