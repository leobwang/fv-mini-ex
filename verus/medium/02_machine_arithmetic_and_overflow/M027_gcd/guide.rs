/* Guide for M027 (GCD by Euclid).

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
  - From a terminal: `tools/check-file verus/medium/02_machine_arithmetic_and_overflow/M027_gcd/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M027` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no gcd, no Euclid loop).
Assumed: Verus basics (fn, requires/ensures, while loops with invariants and decreases, u64,
spec fn, proof fn, recursive spec fns with decreases, nat/int and `as` casts).
*/
use vstd::prelude::*;
use vstd::arithmetic::div_mod::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// rem(x, d) = x reduced by repeated subtraction of d: the remainder of x by d, for d > 0. Like
// the exercise's spec it is a recursive spec fn of two arguments, with one argument shrinking.
pub open spec fn rem(x: nat, d: nat) -> nat
    decreases x,
{
    if d == 0 || x < d { x } else { rem((x - d) as nat, d) }
}

// ==== Part R ==================================================================================

// R1 · a loop that computes a recursive spec fn keeps the invariant "the answer for the current
// state is the answer for the inputs", f(state) == f(inputs). It changes the GOAL LIST: one pass
// must keep it, and the verifier unfolds the spec fn ONE level by itself, which is exactly one
// pass. When the loop stops, the spec fn's base case turns the invariant into the result.
fn r1_rem_loop(a: u64, d: u64) -> (r: u64)
    requires
        d > 0,
    ensures
        r == rem(a as nat, d as nat),
{
    let mut x = a;
    while x >= d
        invariant
            d > 0,
            rem(x as nat, d as nat) == rem(a as nat, d as nat),  // ◀ R1
        decreases x,
    {
        // ? assert(rem(x as nat, d as nat) == rem((x - d) as nat, d as nat));
        x = x - d;
    }
    x
}

// R2 · induction that follows the spec fn's recursion: a proof fn that calls itself on the
// arguments the spec fn recurses on changes the CONTEXT. The call puts the ensures at the smaller
// arguments (the induction hypothesis) into the context; `decreases` adds the goal that the
// measure shrank. The verifier unfolds rem once by itself, but never twice: without the call the
// fact about rem((x - d) as nat, d) is missing. A call on the same arguments fails `decreases`.
proof fn r2_rem_lt(x: nat, d: nat)
    requires
        d > 0,
    ensures
        rem(x, d) < d,
    decreases x,
{
    if x >= d {
        // ? r2_rem_lt(x, d);
        r2_rem_lt((x - d) as nat, d);  // ◀ R2
    }
}

// R3 · `lemma_fundamental_div_mod(x, d);` (vstd::arithmetic::div_mod, d != 0) changes the CONTEXT:
// x == d * (x / d) + x % d becomes known. The verifier does not connect `/` and `%` with a variable
// divisor by itself. Its arguments are int: write `x as int` for a nat.
proof fn r3_div_mod(x: int, d: int)
    requires
        d > 0,
        x % d == 0,
    ensures
        x == d * (x / d),
{
    // ? assert(x == d * (x / d) + x % d);
    lemma_fundamental_div_mod(x, d);  // ◀ R3
}

// R4 · `assert(F) by (nonlinear_arith) requires A, B;` changes the GOAL: F is proved from A and B
// only, with products of variables (g * p) multiplied out. The ordinary solver treats g * p as an
// opaque term, so it cannot factor g out of g * p + g * q. The block sees nothing else of the
// context: what it needs goes in its `requires`, which become goals themselves.
proof fn r4_factor(x: int, y: int, g: int, p: int, q: int)
    requires
        x == g * p,
        y == g * q,
    ensures
        x + y == g * (p + q),
{
    // ? assert(x + y == g * (p + q));
    // ? assert(x + y == g * (p + q)) by (nonlinear_arith);
    assert(x + y == g * (p + q)) by (nonlinear_arith) requires x == g * p, y == g * q;  // ◀ R4
}

// R5 · `lemma_mod_multiples_basic(k, m);` (m > 0) changes the CONTEXT: (k * m) % m == 0 becomes
// known. With x == k * m in the context, that is x % m == 0: "m divides x" in the form % uses.
proof fn r5_multiple(x: int, k: int, m: int)
    requires
        m > 0,
        x == k * m,
    ensures
        x % m == 0,
{
    // ? assert((k * m) % m == 0);
    lemma_mod_multiples_basic(k, m);  // ◀ R5
}

// R6 · `proof { l(args); }` inside an exec fn changes the CONTEXT: exec code cannot call a proof
// fn directly, so the call goes in a proof block. Machine integers become nat with `as nat`.
// l's requires at the arguments become a goal there; its ensures are known afterwards.
fn r6_call(x: u64, d: u64) -> (r: u64)
    requires
        d > 0,
    ensures
        rem(x as nat, d as nat) < r,
{
    // ? assert(rem(x as nat, d as nat) < d);
    proof { r2_rem_lt(x as nat, d as nat); }  // ◀ R6
    d
}

// ==== Part W ==================================================================================

// W1 · R2 + R3 + R4 + R5: a common divisor g of x and d divides rem(x, d), by induction that
//   follows rem's recursion. Step case: write x and d as multiples of g (R3), so x - d is
//   g times k = x / g - d / g (R4), hence a multiple of g (R5); the hypothesis at x - d (R2)
//   carries that down to rem.
proof fn w1_rem_divisor(x: nat, d: nat, g: nat)
    requires
        d > 0,
        g > 0,
        x % g == 0,
        d % g == 0,
    ensures
        rem(x, d) % g == 0,
    decreases x,
{
    if x >= d {
        let s = (x - d) as nat;
        lemma_fundamental_div_mod(x as int, g as int);  // ◀ W1
        lemma_fundamental_div_mod(d as int, g as int);  // ◀ W1
        assert(x == g * (x / g) && d == g * (d / g));
        let k = x / g - d / g;
        assert(s == k * g) by (nonlinear_arith) requires x == g * (x / g), d == g * (d / g), s == x - d, k == x / g - d / g;  // ◀ W1
        lemma_mod_multiples_basic(k, g as int);  // ◀ W1
        w1_rem_divisor(s, d, g);  // ◀ W1
    }
}

// W2 · R1 + R6: compute rem by a loop, then call W1 once after the loop for the divisibility
//   ensures. The loop's invariant gives r == rem(a, d); the lemma, called on the INPUTS, says
//   g divides rem(a, d), and so g divides r.
fn w2_rem_divisible(a: u64, d: u64, g: u64) -> (r: u64)
    requires
        d > 0,
        g > 0,
        a % g == 0,
        d % g == 0,
    ensures
        r == rem(a as nat, d as nat),
        r % g == 0,
{
    let mut y = a;
    while y >= d
        invariant
            d > 0,
            rem(y as nat, d as nat) == rem(a as nat, d as nat),  // ◀ W2
        decreases y,
    {
        y = y - d;
    }
    proof { w1_rem_divisor(a as nat, d as nat, g as nat); }  // ◀ W2
    y
}

} // verus!
