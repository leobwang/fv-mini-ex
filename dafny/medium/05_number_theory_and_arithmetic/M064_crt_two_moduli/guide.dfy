/* Guide for M064 (Chinese remainder: construct the solution).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/05_number_theory_and_arithmetic/M064_crt_two_moduli/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M064` runs every experiment and
    prints what it says.
  - `tools/check-file` accepts only files inside a problem folder. To verify a scratch copy
    anywhere else with the checker's learner flags:
    `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 2 <path>`.
Part R: one entry per construct the exercise needs, on the guide's own objects: a product modulus
p * q (probed, and t plus p * q reduced modulo p), a number w that is 3 more than a multiple of p,
and a multiple of p plus p. No two moduli are combined and no certificate m * u + n * v == 1
appears. Part W is left out: the exercise itself is the combination of R1, R2 and R3.
Assumed: Dafny basics (lemmas, `requires`/`ensures`, `assert`, lemma calls), and from
division_is_unique: the mod toolkit and a decomposition `assert e == t + k * m;`.
*/
module M064Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // The mod toolkit, the same lemmas the exercise has as GIVEN (proved in division_is_unique).
  // Only ModAddMul is called below; MulLe and DivModUnique are what its proof needs.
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

  // PlusOne: a * b + a is a multiple of a, so its remainder by a is 0. R3 calls it twice.
  lemma PlusOne(a: int, b: int)
    requires a > 0
    ensures (a * b + a) % a == 0
  {
    ModAddMul(0, b + 1, a);
  }

  // ==== Part R ===============================================================================

  // R1 · `t % (p * q)` with `p > 0 && q > 0` changes the CONTEXT. The verifier knows p * q > 0, so
  // R1 of division_is_unique applies to the divisor p * q: 0 <= t % (p * q) < p * q and
  // t == (t / (p * q)) * (p * q) + t % (p * q), with no step. It also treats q * p and p * q as the
  // same number. It does NOT know what t % (p * q) leaves modulo the factor p: the last probe runs
  // out of resource.
  lemma R1_product_modulus(t: int, p: int, q: int)
    requires p > 0 && q > 0
  {
    // ? assert p * q > 0;
    // ? assert 0 <= t % (p * q) < p * q;
    // ? assert t == (t / (p * q)) * (p * q) + t % (p * q);
    // ? assert t % (q * p) == t % (p * q);
    // ? assert (t % (p * q)) % p == t % p;
  }

  // A multiple of p * q is a multiple of p, but the verifier does not see that by itself: adding
  // p * q to t and reducing modulo p runs out of resource. Name the multiple of p (here q, since
  // p * q == q * p) in one ModAddMul call.
  lemma R1_multiple_of_product(t: int, p: int, q: int)
    requires p > 0 && q > 0
    ensures (t + p * q) % p == t % p
  {
    ModAddMul(t, q, p);                             // ◀ R1
  }

  // R2 · a regrouping `assert e == c + k * p;` that substitutes a `requires` equation changes the
  // CONTEXT. The verifier knows the requires equation w + z * p == 3 rearranged (w == 3 - z * p),
  // but it does not square it, multiply it out and collect the multiples of p by itself. You write
  // the regrouped form; the verifier checks that one line, using the requires, and then knows it.
  // The ModAddMul call at the same k finishes. Without either line: out of resource.
  lemma R2_regroup_with_requires(w: int, z: int, p: int)
    requires p > 0 && w + z * p == 3
    ensures (w * w) % p == 9 % p
  {
    // ? assert w == 3 - z * p;
    // ? assert w * w == 9 + (z * z * p + 6 * z) * p;
    assert w * w == 9 + (z * z * p - 6 * z) * p;   // ◀ R2
    ModAddMul(9, z * z * p - 6 * z, p);            // ◀ R2
  }

  // A wrong k inside R2's lemma runs out of resource too (the second probe above), so it tells you
  // nothing. To test a k on its own, assert the regrouping in a scratch lemma with the same
  // requires and NO ensures. There a right k verifies and a wrong k gives "assertion might not
  // hold". (Here written as e - c == k * p, which is the same check.)
  lemma R2_test_k(w: int, z: int, p: int)
    requires p > 0 && w + z * p == 3
  {
    // ? assert w * w - 9 == (z * z * p - 6 * z) * p;
    // ? assert w * w - 9 == (z * z * p + 6 * z) * p;
  }

  // R3 · one lemma called twice, with its parameters' roles swapped, changes the CONTEXT twice. A
  // lemma's ensures holds for EVERY argument list that meets its requires, so PlusOne(q, p) gives
  // the mirror image (q * p + q) % q == 0 of what PlusOne(p, q) gives. The verifier matches q * p
  // with the goal's p * q by itself. One call proves only its own half: the other half runs out
  // of resource.
  lemma R3_swapped_roles(p: int, q: int)
    requires p > 0 && q > 0
    ensures (p * q + p) % p == 0 && (p * q + q) % q == 0
  {
    PlusOne(p, q);                                  // ◀ R3
    // ? assert (p * q + q) % q == 0;
    // ? assert (q * p + q) % q == (p * q + q) % q;
    PlusOne(q, p);                                  // ◀ R3
  }
}
