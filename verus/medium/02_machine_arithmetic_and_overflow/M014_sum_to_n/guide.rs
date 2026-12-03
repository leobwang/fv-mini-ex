/* Guide for M014 (Sum 0..n by a loop).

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
  - From a terminal: `tools/check-file verus/medium/02_machine_arithmetic_and_overflow/M014_sum_to_n/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M014` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no sums 0 + 1 + ... + n).
Assumed: Verus basics (fn, requires/ensures, u32/u64, assert, spec vs exec arithmetic), and E016
(`assert(F) by (nonlinear_arith) requires A;` bounds a product before it is computed).
*/
use vstd::prelude::*;

verus! {

// ==== Part R ==================================================================================

// R1 · `while g invariant J decreases e { … }` changes the GOAL LIST. The verifier proves J before
// the loop, J kept by one pass of the body (assuming J and the guard g), and the code after the
// loop from J and NOT g only. So `c <= n` is what turns "not c < n" into c == n after the loop.
// A `while` loop also needs `decreases e`: e stays >= 0 and every pass makes it smaller.
fn r1_while(n: u32) -> (c: u32)
    ensures
        c == n,
{
    let mut c: u32 = 0;
    while c < n
        invariant
            c <= n,  // ◀ R1
        decreases n - c,  // ◀ R1
    {
        // ? assert(c < n);
        c = c + 1;
    }
    c
}

// R2 · inside a loop, the function's `requires` are NOT known (loop isolation): the body and the
// invariant see only the invariant and the guard. A bound the loop needs (here, against overflow)
// is restated in the invariant; it then holds trivially before the loop.
fn r2_restate(n: u32) -> (c: u32)
    requires
        n <= 1000,
    ensures
        c == 5 * n,
{
    let mut c: u32 = 0;
    let mut i: u32 = 0;
    while i < n
        invariant
            i <= n,
            n <= 1000,  // ◀ R2
            c == 5 * i,
        decreases n - i,
    {
        c = c + 5;
        i = i + 1;
    }
    c
}

// R3 · a running total needs a BOUND in the invariant, or its next `+` may overflow. A bound of the
// form `t <= i * K` (a variable times a literal) is linear, so the verifier keeps it without help:
// from t <= i * 6 and i % 7 <= 6 it gets t + i % 7 <= (i + 1) * 6. Pick K as the most one pass can
// add. An exact invariant that is a PRODUCT of variables gives no such bound by itself (see W1).
fn r3_bound(n: u32) -> (t: u32)
    requires
        n <= 1000,
    ensures
        t <= 6 * n,
{
    let mut t: u32 = 0;
    let mut i: u32 = 0;
    while i < n
        invariant
            i <= n <= 1000,
            t <= i * 6,  // ◀ R3
        decreases n - i,
    {
        t = t + i % 7;
        i = i + 1;
    }
    t
}

// R4 · `assert(F) by (nonlinear_arith);` changes the GOAL: F is proved by the nonlinear prover, and
// afterwards F is known. The default solver treats `x * y` of two variables as opaque: it does not
// multiply out (x + 1) * (x + 1). The nonlinear prover sees ONLY F, its own `requires` and the types
// of F's variables, not the function's requires or earlier facts: a ring identity needs nothing,
// a fact that uses a hypothesis needs it restated with `requires`.
proof fn r4_expand(x: int, t: int)
    requires
        t == x * x,
    ensures
        t + 2 * x + 1 == (x + 1) * (x + 1),
{
    // ? assert((x + 1) * (x + 1) == x * x + 2 * x + 1);
    // ? assert(t + 2 * x + 1 == (x + 1) * (x + 1)) by (nonlinear_arith);
    // ? assert(t + 2 * x + 1 == (x + 1) * (x + 1)) by (nonlinear_arith) requires t == x * x;
    assert((x + 1) * (x + 1) == x * x + 2 * x + 1) by (nonlinear_arith);  // ◀ R4
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3 + R4: multiply by repeated addition, p == n * m, in u32.
//   invariant: i stays in range and the bounds on n and m are restated (R1, R2); p == i * m is
//   the exact value; p <= i * 1000 is the linear bound for the `+ m` (R3), which the solver
//   cannot get from p == i * m. In the body, before the updates: the step from i to i + 1 is the
//   product identity (i + 1) * m == i * m + m (R4).
fn w1_multiply(n: u32, m: u32) -> (p: u32)
    requires
        n <= 1000,
        m <= 1000,
    ensures
        p == n * m,
{
    let mut p: u32 = 0;
    let mut i: u32 = 0;
    while i < n
        invariant
            i <= n,
            n <= 1000,  // ◀ W1
            m <= 1000,  // ◀ W1
            p == i * m,  // ◀ W1
            p <= i * 1000,  // ◀ W1
        decreases n - i,
    {
        // ? assert(p + m <= (i + 1) * 1000);
        assert((i + 1) * m == i * m + m) by (nonlinear_arith);  // ◀ W1
        p = p + m;
        i = i + 1;
    }
    p
}

} // verus!
