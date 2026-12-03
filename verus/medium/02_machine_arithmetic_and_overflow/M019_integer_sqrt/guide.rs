/* Guide for M019 (Integer square root).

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
  - From a terminal: `tools/check-file verus/medium/02_machine_arithmetic_and_overflow/M019_integer_sqrt/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M019` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no square roots).
Assumed: Verus basics (fn, requires/ensures, while loops with invariants, u32/u64, assert,
proof fn), and loop isolation (a `requires` the loop needs is restated in the invariant).
Notation: in comments, x^k is x to the power k (in Rust code `^` is XOR).
*/
use vstd::prelude::*;

verus! {

// ==== Part R ==================================================================================

// R1 · widening `x as u64` before a product changes the GOAL: the overflow goal of the u64 product
// is "the int product is below 2^64". The solver does not multiply bounds, so the types of w and h
// (each below 2^32) do not give it, even though it is true. A known fact bounding the SAME product
// (here in `requires`; in a loop, an invariant) discharges it. Computed in u32 the product would
// need to stay below 2^32, which nothing guarantees.
fn r1_area(w: u32, h: u32) -> (a: u64)
    requires
        w * h <= 0xFFFF_FFFF_FFFF,  // ◀ R1
    ensures
        a == w * h,
{
    // ? let bad: u32 = w * h;
    (w as u64) * (h as u64)
}

// R2 · `decreases K - i` on a while loop that counts i up changes the GOAL LIST: every pass must
// make K - i smaller and keep it >= 0. Smaller is automatic (i grows); >= 0 needs a bound i < K
// known inside the body, from the guard or the invariant. A loop without `decreases` is rejected.
fn r2_up_to(n: u32) -> (i: u32)
    requires
        n <= 1000,
    ensures
        i == n,
{
    let mut i: u32 = 0;
    while i != n
        invariant
            i <= n,
            n <= 1000,  // ◀ R2
        decreases 1000 - i,  // ◀ R2
    {
        i = i + 1;
    }
    i
}

// R3 · a contradiction-style bound `assert(x <= B) by (nonlinear_arith) requires x * x <= B * B;`
// changes the GOAL: from a bound on a product it proves a bound on a factor ("a bigger x would make
// x * x too big"). A plain `assert` cannot: it needs nonlinear reasoning. The nonlinear prover sees
// only its `requires` and the types of the variables. Afterwards the factor bound is known; here
// it makes `x * 4_000_000` safe, a variable times a literal, which is linear.
fn r3_scale(x: u32) -> (y: u32)
    requires
        x * x <= 1_000_000,
    ensures
        y == x * 4_000_000,
{
    // ? assert(x <= 1000);
    assert(x <= 1000) by (nonlinear_arith) requires x * x <= 1_000_000;  // ◀ R3
    x * 4_000_000
}

// R4 · a forward bound `assert((x + 1) * (x + 1) <= C) by (nonlinear_arith) requires x < B;`
// changes the GOAL: from a bound on x it proves a bound on a product of x. A plain `assert` fails,
// and so does `by (nonlinear_arith)` without `requires`: the prover does not see the function's
// `requires`, only the type of x (below 2^32), which is too weak. Only machine-typed variables
// carry such a bound: a `let` inside `proof { }` is a ghost int, so even its sign (> 0) must be
// listed in `requires`.
proof fn r4_next_square(x: u32)
    requires
        x < 1000,
    ensures
        (x + 1) * (x + 1) <= 1_000_000,
{
    // ? assert((x + 1) * (x + 1) <= 1_000_000);
    // ? assert((x + 1) * (x + 1) <= 1_000_000) by (nonlinear_arith);
    assert((x + 1) * (x + 1) <= 1_000_000) by (nonlinear_arith) requires x < 1000;  // ◀ R4
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3 + R4: the quotient n / m by counting, the largest k with k * m <= n.
//   The test (k + 1) * m <= n is computed in u64 (R1), and an invariant bounds its product, so
//   the test cannot overflow. In the body: a contradiction-style bound k + 1 <= n (R3), which
//   keeps the measure n - k >= 0 (R2) and makes k + 1 safe; then a forward bound on the next
//   test's product (R4). After the loop the negated test is the second postcondition.
fn w1_quotient(n: u32, m: u32) -> (k: u32)
    requires
        m >= 1,
    ensures
        k * m <= n,
        n < (k + 1) * m,
{
    let mut k: u32 = 0;
    while (k as u64 + 1) * (m as u64) <= n as u64
        invariant
            m >= 1,
            k * m <= n,  // ◀ W1
            (k + 1) * m <= 0x2_0000_0000,  // ◀ W1
        decreases n - k,
    {
        assert(k + 1 <= n) by (nonlinear_arith) requires (k + 1) * m <= n, m >= 1;  // ◀ W1
        assert((k + 2) * m <= 0x2_0000_0000) by (nonlinear_arith) requires (k + 1) * m <= n, m < 0x1_0000_0000;  // ◀ W1
        k = k + 1;
    }
    // ? assert(n < (k + 1) * m);
    k
}

} // verus!
