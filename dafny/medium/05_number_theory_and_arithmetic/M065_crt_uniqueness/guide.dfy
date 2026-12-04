/* Guide for M065 (Euclid's lemma and CRT uniqueness).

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
  - From a terminal: `tools/check-file dafny/medium/05_number_theory_and_arithmetic/M065_crt_uniqueness/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M065` runs every experiment and
    prints what it says.
  - `tools/check-file` accepts only files inside a problem folder. To verify a scratch copy
    anywhere else with the checker's learner flags:
    `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 2 <path>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on the walker again (no divisibility, no remainders of the exercise).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, `assert`, lemma calls, `var x :| P(x);`,
an `exists` goal proved by asserting its body at a witness term).
*/
module M065Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Walk(p, a, b): a walker on a line who takes steps of length a and steps of length b, forward
  // or back, can get from 0 to position p. i and j count the steps (negative means backwards).
  // Both products a * i and b * j multiply two unknowns: nonlinear arithmetic.
  ghost predicate Walk(p: int, a: int, b: int) { exists i, j :: p == a * i + b * j }

  // ==== Part R ===============================================================================

  // R1 · a witness built from a hypothesis equation changes the GOAL. With the certificate
  // a * u + b * v == 1, every position is reachable: p == p * 1 == p * (a * u + b * v). The
  // verifier multiplies out and uses the requires by itself (first probe), but it never turns
  // that into a witness: you write the step counts p * u and p * v. Afterwards the CONTEXT holds
  // the body at those terms, and the `exists` follows. A wrong witness is reported on the assert.
  lemma R1_scaled_certificate(p: int, a: int, b: int, u: int, v: int)
    requires a * u + b * v == 1
    ensures Walk(p, a, b)
  {
    // ? assert p == p * (a * u + b * v);
    // ? assert p == a * u + b * (p * v);
    assert p == a * (p * u) + b * (p * v);    // ◀ R1
  }

  // R2 · a witness that contains a quotient changes the GOAL in the same way. For m > 0 the
  // verifier knows x == m * (x / m) + x % m (Euclidean division, also for negative x), so x / m
  // is a term you may use in a witness: x / m steps of length m and one step of length x % m.
  lemma R2_quotient_witness(x: int, m: int)
    requires m > 0
    ensures Walk(x, m, x % m)
  {
    // ? assert x == m * (x / m) + x % m;
    assert x == m * (x / m) + (x % m) * 1;    // ◀ R2
  }

  // R3 · a regrouping `assert e1 == e2;` changes the CONTEXT: the verifier knows the regrouped
  // form. A product of three unknowns can be grouped in several ways, and the verifier compares
  // only what is written. Here the bound needs a * b as ONE factor: written as (c * a) * b, it
  // is not visible, and "a positive multiple of a * b is at least a * b" fails. Regrouped as
  // c * (a * b), it follows by itself, as the probe lemma with one factor p shows. The second
  // probe lemma shows the other bound fact a single factor p gives for free: a multiple t * p,
  // t of any sign, strictly between -p and p is 0. The regrouping is easy to prove (first
  // probe); the verifier just never writes it for you.
  lemma R3_regroup(a: int, b: int, c: int, x: int)
    requires a > 0 && b > 0 && c > 0 && x == (c * a) * b
    ensures x >= a * b
  {
    // ? assert x == c * (a * b);
    assert (c * a) * b == c * (a * b);        // ◀ R3
  }
  // ? lemma R3_one_factor(p: int, c: int, x: int) requires p > 0 && c > 0 && x == c * p ensures x >= p { }
  // ? lemma R3_zero(p: int, t: int, d: int) requires p > 0 && -p < d < p && d == t * p ensures d == 0 { }

  // R4 · a helper call `L(e1, e2, e3, e4);` in a busy context changes the CONTEXT: L's ensures
  // at those arguments becomes known, and L's body was proved once, in L's own small context.
  // Below, the requires carry many facts (remainders, two `exists`), none needed for the goal.
  // R3's step written here instead runs out of resource (the probe lemma): with more facts in
  // view the verifier's search gives up. The call does not.
  lemma R4_busy_context(x: int, y: int, a: int, b: int, c: int, w: int)
    requires a > 0 && b > 0 && c > 0 && y >= 0
    requires x % a == w % a && y % b == w % b && x % b == y % a && Walk(x, a, b) && Walk(y, a, b)
    requires x - y == (c * a) * b
    ensures x >= a * b
  {
    R3_regroup(a, b, c, x - y);               // ◀ R4
  }
  // ? lemma R4_inline(x: int, y: int, a: int, b: int, c: int, w: int) requires a > 0 && b > 0 && c > 0 && y >= 0 && x % a == w % a && y % b == w % b && x % b == y % a && Walk(x, a, b) && Walk(y, a, b) && x - y == (c * a) * b ensures x >= a * b { assert (c * a) * b == c * (a * b); }

  // ==== Part W ===============================================================================

  // W1 · name the witnesses, then call a lemma at them. If 1 is reachable, every position is:
  // name the step counts of 1 (u, v here are declared first only so that the file still
  // resolves when the step is commented out), then call R1 at them. R1's requires is known
  // from the such-that line. Naming alone proves nothing about p (the probe, between the two
  // steps): the names are only useful as arguments of the call.
  lemma W1_one_reaches_all(p: int, a: int, b: int)
    requires Walk(1, a, b)
    ensures Walk(p, a, b)
  {
    var u, v := 0, 0;
    u, v :| a * u + b * v == 1;               // ◀ W1
    // ? assert Walk(p, a, b);
    R1_scaled_certificate(p, a, b, u, v);     // ◀ W1
  }
}
