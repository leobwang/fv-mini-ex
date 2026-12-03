/* Guide for M028 (Fast modular exponentiation).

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
  - From a terminal: `tools/check-file verus/medium/02_machine_arithmetic_and_overflow/M028_fast_pow_mod/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M028` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no powers, no squaring loop).
Assumed: Verus basics (fn, requires/ensures, while and for loops with invariants, u64, spec fn,
proof fn, recursive spec fns with decreases, a lemma call inside `proof { }`).
*/
use vstd::prelude::*;
use vstd::arithmetic::div_mod::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// rep(a, n) = a + a + ... + a (n copies): repeated addition, defined from rep(a, n - 1).
pub open spec fn rep(a: int, n: nat) -> int
    decreases n,
{
    if n == 0 { 0 } else { a + rep(a, (n - 1) as nat) }
}

// fact(n) = 1 * 2 * ... * n (fact(0) == 1), defined from fact(n - 1).
pub open spec fn fact(n: nat) -> int
    decreases n,
{
    if n == 0 { 1 } else { n * fact((n - 1) as nat) }
}

// nbits(k) = how many binary digits k has (0 for 0): the number of halvings that reach 0.
pub open spec fn nbits(k: nat) -> nat
    decreases k,
{
    if k == 0 { 0 } else { 1 + nbits(k / 2) }
}

// ==== Part R ==================================================================================

// R1 · induction: a proof fn that calls itself on a smaller argument changes the CONTEXT. The call
// puts the ensures at that argument (the induction hypothesis) into the context; `decreases j`
// adds the goal that the argument shrank. The verifier unfolds rep one level by itself, so the
// hypothesis is the only missing piece. A call on j itself fails the decreases goal.
proof fn r1_split(a: int, i: nat, j: nat)
    ensures
        rep(a, i + j) == rep(a, i) + rep(a, j),
    decreases j,
{
    if j > 0 {
        // ? r1_split(a, i, j);
        r1_split(a, i, (j - 1) as nat);  // ◀ R1
    }
}

// R2 · `assert(f(.., n + 1) == <one level of f's body>);` changes the CONTEXT. The verifier unfolds
// a recursive spec fn ONE level, at the calls it sees: unfolding rep(a, n + 2) gives
// a + rep(a, n + 1), and that new call is not unfolded again. Asserting its unfolding (proved by
// the same one-level rule, since the assert mentions the call) adds the next level.
proof fn r2_two_levels(a: int, n: nat)
    ensures
        rep(a, n + 2) == a + a + rep(a, n),
{
    // ? assert(rep(a, n + 2) == a + rep(a, n + 1));
    assert(rep(a, n + 1) == a + rep(a, n));  // ◀ R2
}

// R3 · `assert(F) by (nonlinear_arith) requires A, B;` changes the GOAL: F is proved from A and B
// ONLY, with the algebra of products of variables (distributing, regrouping) that the ordinary
// solver does not do. Nothing else in the context is visible inside, and a spec fn call such as
// rep(a, n) is just an unknown number there: its definition is not visible. A fact about it (here
// rep's one-level unfolding, which the verifier knows outside) goes into the `requires`.
proof fn r3_distribute(a: int, b: int, n: nat)
    requires
        n > 0,
    ensures
        b * rep(a, n) == b * a + b * rep(a, (n - 1) as nat),
{
    // ? assert(b * rep(a, n) == b * a + b * rep(a, (n - 1) as nat));
    // ? assert(b * rep(a, n) == b * a + b * rep(a, (n - 1) as nat)) by (nonlinear_arith);
    assert(b * rep(a, n) == b * a + b * rep(a, (n - 1) as nat)) by (nonlinear_arith) requires rep(a, n) == a + rep(a, (n - 1) as nat);  // ◀ R3
}

// R4 · `lemma_mul_mod_noop_left(x, y, m)` and `lemma_mul_mod_noop_right(x, y, m)` (from
// vstd::arithmetic::div_mod, both requiring 0 < m) change the CONTEXT: a call adds
//   left:  (x % m) * y % m == x * y % m        right:  x * (y % m) % m == x * y % m
// at the arguments given. The solver does not move `%` with a variable modulus through a product
// by itself, so every "reduce mod m, then multiply" step is one of these calls. Pick x and y so
// that the product in the lemma is literally the term you have.
proof fn r4_noop(x: int, y: int, m: int)
    requires
        m > 0,
    ensures
        ((x % m) * (y % m)) % m == (x * y) % m,
{
    // ? assert(((x % m) * (y % m)) % m == (x * y) % m);
    lemma_mul_mod_noop_left(x, y % m, m);  // ◀ R4
    // ? assert(((x % m) * (y % m)) % m == (x * (y % m)) % m);
    lemma_mul_mod_noop_right(x, y, m);  // ◀ R4
}

// R5 · a loop whose counter halves: `while k > 0 invariant J decreases k { …; k = k / 2; }`.
// Division and remainder by a literal are linear, so the verifier knows k == 2 * (k / 2) + k % 2
// and k / 2 < k (for k > 0) by itself, which settles `decreases k`. The invariant has the shape
// "what is done, combined with what is left, gives the answer for the starting value": here the
// count so far plus nbits of what is left. Without it the loop forgets how n relates to k0.
fn r5_halving(k0: u64) -> (n: u64)
    ensures
        n == nbits(k0 as nat),
{
    let mut k = k0;
    let mut n: u64 = 0;
    while k > 0
        invariant
            n + nbits(k as nat) == nbits(k0 as nat),  // ◀ R5
            n + k <= k0,
        decreases k,
    {
        // ? assert(k == 2 * (k / 2) + k % 2);
        n = n + 1;
        k = k / 2;
    }
    n
}

// R6 · an exec `w * h` adds an OVERFLOW goal to the GOAL LIST (below 2^64 for u64). Bounds on each
// factor give it only through R3's assert: `assert(w * h < K) by (nonlinear_arith) requires
// <the bounds>;` (the function's requires are not visible inside, so they are repeated). The
// plain assert fails: the solver does not multiply inequalities.
fn r6_area(w: u64, h: u64) -> (s: u64)
    requires
        w < 0x1_0000_0000,
        h < 0x1_0000_0000,
    ensures
        s == w * h,
{
    // ? assert(w * h < 0x1_0000_0000 * 0x1_0000_0000);
    // ? assert(w * h < 0x1_0000_0000 * 0x1_0000_0000) by (nonlinear_arith);
    assert(w * h < 0x1_0000_0000 * 0x1_0000_0000) by (nonlinear_arith) requires w < 0x1_0000_0000, h < 0x1_0000_0000;  // ◀ R6
    w * h
}

// R7 · `lemma_small_mod(x, m)` (x: nat, m: nat, requires x < m and 0 < m) changes the CONTEXT: it
// adds x % m == x. The solver knows 0 <= x % m < m by itself, but that a value already below m is
// its own remainder it does not see with a variable m.
proof fn r7_small(x: nat, m: nat)
    requires
        x < m,
    ensures
        x % m == x,
{
    // ? assert(x % m < m);
    // ? assert(x % m == x);
    lemma_small_mod(x, m);  // ◀ R7
}

// ==== Part W ==================================================================================

// W1 · R1 + R3: rep(a * c, n) == a * rep(c, n), by induction on n. The hypothesis at n - 1 (R1)
//   and rep's one-level unfolding on both sides leave a * c + a * rep(c, n - 1) on one side and
//   a * (c + rep(c, n - 1)) on the other: one nonlinear_arith assert distributes a (R3).
proof fn w1_scale(a: int, c: int, n: nat)
    ensures
        rep(a * c, n) == a * rep(c, n),
    decreases n,
{
    if n > 0 {
        w1_scale(a, c, (n - 1) as nat);  // ◀ W1
        assert(a * (c + rep(c, (n - 1) as nat)) == a * c + a * rep(c, (n - 1) as nat)) by (nonlinear_arith);  // ◀ W1
    }
}

// W2 · R4 + R6 + R7: fact(n) % m by a loop that keeps r reduced: r = x * r % m with x = i + 1.
//   before the loop: r = 1 is fact(0) % m because 1 < m (R7), a lemma call that makes the
//     invariant true on entry;
//   invariant: m's bounds restated, and r == fact(i) % m, the answer so far, reduced (which also
//     gives r < m);
//   in the body: x * r < 2^64 from the bounds (R6); x * (fact(i) % m) % m == x * fact(i) % m is
//     one noop call (R4), and x * fact(i) is fact(i + 1) by unfolding.
fn w2_fact_mod(n: u64, m: u64) -> (r: u64)
    requires
        1 < m,
        m < 0x1_0000_0000,
        n < 0xFFFF_FFFF,
    ensures
        r == fact(n as nat) % (m as int),
{
    let mut r: u64 = 1;
    proof { lemma_small_mod(1, m as nat); }  // ◀ W2
    for i in 0..n
        invariant
            1 < m < 0x1_0000_0000,
            n < 0xFFFF_FFFF,
            r == fact(i as nat) % (m as int),
    {
        let x: u64 = i + 1;
        assert(x * r < 0x1_0000_0000 * 0x1_0000_0000) by (nonlinear_arith) requires x < 0x1_0000_0000, r < 0x1_0000_0000;  // ◀ W2
        proof { lemma_mul_mod_noop_right(x as int, fact(i as nat), m as int); }  // ◀ W2
        r = x * r % m;
    }
    r
}

} // verus!
