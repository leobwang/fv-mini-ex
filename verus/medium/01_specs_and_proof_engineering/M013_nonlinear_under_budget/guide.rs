/* Guide for M013 (Modular product under the rlimit).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). Other probes are broken alternatives that show
    an error on purpose.
  - When a postcondition or overflow check fails, the ✔/✘ tree under the error (--expand-errors)
    shows which part the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/medium/01_specs_and_proof_engineering/M013_nonlinear_under_budget/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M013` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (sums, not products).
Assumed: Verus basics (proof fn, requires/ensures, assert, calling a lemma), a vstd lemma call
(E030), and `by (nonlinear_arith)` seeing only its own `requires` (M008).
*/
use vstd::prelude::*;
use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_mod_multiples_vanish, lemma_mod_twice};

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// Integers x, y, q, r, u, v, w and a modulus m > 0 (or d > 0). x % m is the remainder, x / m the
// quotient, both by a VARIABLE divisor. The identities proved here are about sums, not products.

// ==== Part R ==================================================================================

// R1 · `assert(F) by (nonlinear_arith) requires …;` has a BUDGET: the solver gets a fixed amount
// of work (the rlimit) per query. Multiplying out and collecting terms fits easily, even when a
// term such as x % m appears in F: the step treats it as a plain value. A step that needs what `%`
// or `/` by a variable MEANS (x % m is the remainder of x by m) does not fit: the error is
// "Resource limit (rlimit) exceeded" on the assert, and no amount of waiting helps. So let
// nonlinear_arith only multiply out, and get every property of `%` from a vstd lemma (R2, R3).
proof fn r1_expand(x: int, y: int, m: int, q: int, r: int)
    requires
        m > 0,
        x == m * q + r,
    ensures
        x * y == m * (q * y) + r * y,
{
    // ? assert(x * y == m * (q * y) + r * y);
    // ? assert((x * y) % m == (r * y) % m) by (nonlinear_arith) requires m > 0, x == m * q + r;
    // ? assert((x % m) * (m * q + r) == m * ((x % m) * q) + (x % m) * r) by (nonlinear_arith);
    assert(x * y == m * (q * y) + r * y) by (nonlinear_arith) requires x == m * q + r;  // ◀ R1
}

// R2 · `lemma_fundamental_div_mod(x, d);` (vstd, requires d != 0) changes the CONTEXT: afterwards
// x == d * (x / d) + x % d is known. Verus does not link `/` and `%` by a variable divisor
// by itself; this is the bridge from a `%` term to plain arithmetic.
proof fn r2_split(x: int, d: int)
    requires
        d > 0,
    ensures
        x % d == x - d * (x / d),
{
    // ? assert(x == d * (x / d) + x % d);
    lemma_fundamental_div_mod(x, d);  // ◀ R2
}

// R3 · `lemma_mod_multiples_vanish(q, r, m);` (vstd, requires 0 < m) changes the CONTEXT:
// (m * q + r) % m == r % m, so a multiple of m added to r does not change the remainder. When
// x == m * q + r is known, x % m is the same term as (m * q + r) % m, so x % m == r % m follows.
// This is the `%` step that nonlinear_arith cannot afford.
proof fn r3_drop(x: int, q: int, r: int, m: int)
    requires
        m > 0,
        x == m * q + r,
    ensures
        x % m == r % m,
{
    // ? assert(x % m == r % m) by (nonlinear_arith) requires m > 0, x == m * q + r;
    lemma_mod_multiples_vanish(q, r, m);  // ◀ R3
}

// R4 · `lemma_mod_twice(x, m);` (vstd, requires m > 0) changes the CONTEXT: (x % m) % m == x % m.
// Verus does not know it by itself. After it, a term with `(x % m) % m` inside can be rewritten.
proof fn r4_twice(x: int, y: int, m: int)
    requires
        m > 0,
    ensures
        ((x % m) % m + y) % m == (x % m + y) % m,
{
    // ? assert((x % m) % m == x % m);
    lemma_mod_twice(x, m);  // ◀ R4
}

// ==== Part W ==================================================================================

// W1 · R2 + R1 + R3: the remainder of a sum is the remainder of the sum of remainders. Split u and
// v (R2); one nonlinear_arith step collects the multiples of m into one multiplier (R1: it only
// multiplies out, m * (u / m) + m * (v / m) == m * (u / m + v / m), and u % m, v % m are plain
// values to it); drop the multiple (R3). The probe asks for the whole identity at once: out of
// budget.
proof fn w1_mod_add(u: int, v: int, m: int)
    requires
        m > 0,
    ensures
        (u + v) % m == ((u % m) + (v % m)) % m,
{
    // ? assert((u + v) % m == ((u % m) + (v % m)) % m) by (nonlinear_arith) requires m > 0;
    lemma_fundamental_div_mod(u, m);
    lemma_fundamental_div_mod(v, m);
    assert(u + v == m * (u / m + v / m) + (u % m + v % m)) by (nonlinear_arith) requires u == m * (u / m) + u % m, v == m * (v / m) + v % m;  // ◀ W1
    lemma_mod_multiples_vanish(u / m + v / m, u % m + v % m, m);  // ◀ W1
}

// W2 · W1 reused + R4: three terms, by calling W1 at chosen arguments. u + v + w is (u + v) + w.
// W1 at (u + v, w) rewrites the left side, W1 at ((u + v) % m, w) the right side, which then holds
// ((u + v) % m) % m where the left has (u + v) % m; R4 removes the extra `% m`.
proof fn w2_mod_add3(u: int, v: int, w: int, m: int)
    requires
        m > 0,
    ensures
        (u + v + w) % m == (((u + v) % m) + w) % m,
{
    w1_mod_add(u + v, w, m);  // ◀ W2
    w1_mod_add((u + v) % m, w, m);  // ◀ W2
    lemma_mod_twice(u + v, m);  // ◀ W2
}

} // verus!
