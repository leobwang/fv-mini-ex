/* Guide for M020 (Integer log2).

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
  - From a terminal: `tools/check-file verus/medium/02_machine_arithmetic_and_overflow/M020_integer_log2/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M020` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (powers of 3, not of 2; no floor
logarithm).
Assumed: Verus basics (exec fn, requires/ensures, while loops with invariants and decreases, u32/u64,
spec fn, proof fn), and E016 (`assert(F) by (nonlinear_arith)` bounds a product).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// pow3(n) = 3^n, defined by recursion like the exercise's pow2.
pub open spec fn pow3(n: nat) -> nat
    decreases n,
{
    if n == 0 { 1 } else { 3 * pow3((n - 1) as nat) }
}

// ==== Part R ==================================================================================

// R1 · `assert(pow3(0) == 1);` changes the CONTEXT: it adds the value of the spec fn at the start
// value. Where pow3(k) sits inside a product with a variable (pow3(k) * n), the verifier does not
// work out pow3(0) by itself, so a start value in such an invariant or postcondition is not proved.
// One unfolding at a symbolic argument, pow3(j + 1) == 3 * pow3(j), it does find by itself.
fn r1_start(n: u64, j: u64) -> (k: u64)
    ensures
        pow3(k as nat) * n == n,
{
    // ? assert(pow3(0) * n == n);
    // ? assert(pow3(j as nat + 1) == 3 * pow3(j as nat));
    assert(pow3(0) == 1);  // ◀ R1
    0
}

// R2 · an invariant that survives the loop changes the GOAL LIST: after the loop the verifier knows
// only the invariant and the negated guard. `while m >= 10` ends with m < 10; a LOWER bound on m
// after the loop has to come from the invariant (here m >= 1, kept because m >= 10 gives m / 10 >= 1).
fn r2_leading_digit(n: u32) -> (d: u32)
    requires
        n >= 1,
    ensures
        1 <= d < 10,
{
    let mut m = n;
    while m >= 10
        invariant
            m >= 1,  // ◀ R2
        decreases m,
    {
        m = m / 10;
    }
    m
}

// R3 · a step counter needs a BOUND in the invariant, or its `c + 1` may overflow. When every pass
// takes at least 1 off m, `c + m <= n` is kept (c grows by 1, m drops by at least 1) and gives c <= n.
fn r3_passes(n: u32) -> (c: u32)
    ensures
        c <= n,
{
    let mut m = n;
    let mut c: u32 = 0;
    while m > 0
        invariant
            c + m <= n,  // ◀ R3
        decreases m,
    {
        m = m - 1 - m / 4;
        c = c + 1;
    }
    c
}

// R4 · `assert(F) by (nonlinear_arith) requires A;` changes the GOAL: F is proved by the nonlinear
// prover, which sees ONLY the listed `requires` and the types of F's variables, not the function's
// `requires` or earlier asserts. Afterwards F is known. `let ghost p = pow3(k as nat);` names a spec
// value (ghost: it exists only for the proof), so the assert stays short; p is just pow3(k).
fn r4_scale(k: u64, m: u64)
    requires
        m >= 4,
    ensures
        4 * pow3(k as nat) <= pow3(k as nat) * m,
{
    let ghost p = pow3(k as nat);
    // ? assert(4 * p <= p * m);
    // ? assert(4 * p <= p * m) by (nonlinear_arith);
    assert(4 * p <= p * m) by (nonlinear_arith) requires m >= 4;  // ◀ R4
}

// R5 · a factor pinned to a number still needs `nonlinear_arith` when it is a compound term: with
// k known to be 3, the verifier rewrites p * k to 3 * p, but not p * (k + 1) to 4 * p. One
// `assert(p * (k + 1) == 4 * p) by (nonlinear_arith) requires k == 3;` changes the CONTEXT.
proof fn r5_pinned(p: nat, k: nat, n: nat)
    requires
        3 <= k,
        k < 4,
        n < p * (k + 1),
    ensures
        n < 4 * p,
{
    // ? assert(k + 1 == 4);
    // ? assert(p * k == 3 * p);
    // ? assert(p * (k + 1) == 4 * p);
    assert(p * (k + 1) == 4 * p) by (nonlinear_arith) requires k == 3;  // ◀ R5
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3 + R4: strip every factor 3 from n >= 1, returning (k, m) with
// pow3(k) * m == n and m not divisible by 3. A loop that divides m and counts the divisions in k:
//   before the loop: the start value of pow3 (R1);
//   invariant: m >= 1 so m / 3 < m (termination) (R2), a bound on the counter k (R3), and the
//   product invariant pow3(k) * m == n, an equation where the exercise has two inequalities;
//   in the body: one nonlinear step shows that tripling pow3(k) and dividing m by 3 keeps the
//   product (R4).
fn w1_strip3(n: u64) -> (res: (u64, u64))
    requires
        n >= 1,
    ensures
        pow3(res.0 as nat) * res.1 == n,
        res.1 % 3 != 0,
{
    let mut m: u64 = n;
    let mut k: u64 = 0;
    assert(pow3(0) == 1);  // ◀ W1
    while m % 3 == 0
        invariant
            m >= 1,  // ◀ W1
            k + m <= n,  // ◀ W1
            pow3(k as nat) * m == n,  // ◀ W1
        decreases m,
    {
        let ghost p = pow3(k as nat);
        assert(3 * p * (m / 3) == p * m) by (nonlinear_arith) requires m % 3 == 0;  // ◀ W1
        m = m / 3;
        k = k + 1;
    }
    (k, m)
}

} // verus!
