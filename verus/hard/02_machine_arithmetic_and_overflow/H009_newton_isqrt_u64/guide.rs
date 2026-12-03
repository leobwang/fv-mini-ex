/* Guide for H009 (Newton integer square root for every u64).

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
  - From a terminal: `tools/check-file verus/hard/02_machine_arithmetic_and_overflow/H009_newton_isqrt_u64/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H009` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no square roots, no Newton
step).
Assumed: Verus basics (fn, requires/ensures, loops with invariants and decreases, u32/u64,
`as int`, spec fn, proof fn, recursive spec fn with `decreases`); spec `/` and `%` on int (for
d > 0: 0 <= x % d < d); E010 (a recursive lemma as an induction); M019 (`assert … by
(nonlinear_arith) requires …`). R1 and R3 recall those two.
Notation: in comments, x^2 is x * x (in Rust code `^` is XOR).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// ceil_div(x, d) = ceil(x / d) for d > 0: the quotient rounded up.
pub open spec fn ceil_div(x: int, d: int) -> int {
    (x + d - 1) / d
}

// halve_down(t, y, fuel): halve y (rounding down) while y >= t, at most fuel times.
pub open spec fn halve_down(t: int, y: int, fuel: nat) -> int
    decreases fuel,
{
    if fuel == 0 || y < t {
        y
    } else {
        halve_down(t, y / 2, (fuel - 1) as nat)
    }
}

// down_to(x, d, y, fuel): count y down by one while d * y > x, at most fuel times.
pub open spec fn down_to(x: int, d: int, y: int, fuel: nat) -> int
    decreases fuel,
{
    if fuel == 0 || d * y <= x {
        y
    } else {
        down_to(x, d, y - 1, (fuel - 1) as nat)
    }
}

// For R4: a quotient below 16 when x is below 16 multiples of d.
proof fn lemma_quot_small(x: int, d: int)
    requires
        d > 0,
        0 <= x < d * 16,
    ensures
        x / d < 16,
{
    assert(x / d < 16) by (nonlinear_arith) requires d > 0, 0 <= x < d * 16;
}

// For W2: from r <= x / d, the product d * r stays at most x.
proof fn lemma_fits(x: int, d: int, r: int)
    requires
        x >= 0,
        d > 0,
        0 <= r <= x / d,
    ensures
        d * r <= x,
{
    assert(d * r <= x) by (nonlinear_arith) requires x >= 0, d > 0, 0 <= r <= x / d;
}

// ==== Part R ==================================================================================

// R1 · `assert(F) by (nonlinear_arith) requires A, B;` changes the GOAL: F is proved from A and B
// alone, with reasoning about products. The block sees nothing else, but it does unfold an
// open spec fn named in F, and it knows the floor facts of `/` by a variable divisor. So one
// such assert can prove a product fact about a spec fn with a division in it.
proof fn r1_ceil_div_above(x: int, d: int)
    requires
        x >= 0,
        d > 0,
    ensures
        d * ceil_div(x, d) >= x,
{
    // ? assert(d * ceil_div(x, d) >= x);
    // ? assert(d * ceil_div(x, d) >= x) by (nonlinear_arith);
    assert(d * ceil_div(x, d) >= x) by (nonlinear_arith) requires x >= 0, d > 0;  // ◀ R1
}

// R2 · a sign in the `requires` list of `nonlinear_arith` changes the GOAL: the block does not see
// that a value is >= 0, even when the context knows it. Here k = ceil_div(y, d) is >= 0 in the
// context, but inside the block k is any int, and k = -3 squares to 4 > x = 1.
proof fn r2_positive(x: int, y: int, d: int)
    requires
        x > 0,
        y >= 0,
        d > 0,
        (ceil_div(y, d) + 1) * (ceil_div(y, d) + 1) > x,
    ensures
        ceil_div(y, d) > 0,
{
    let k = ceil_div(y, d);
    // ? assert(k >= 0);
    // ? assert(k > 0) by (nonlinear_arith) requires (k + 1) * (k + 1) > x, x > 0;
    assert(k > 0) by (nonlinear_arith) requires (k + 1) * (k + 1) > x, x > 0, k >= 0;  // ◀ R2
}

// R3 · a recursive proof fn with `decreases fuel` changes the GOAL LIST: the call of itself on a
// smaller fuel is the induction hypothesis, and fuel must go down on every such call. One
// unfolding of a recursive spec fn is known by itself; the call gives the rest. The `requires`
// carry fuel >= y (the general form): each pass lowers both, so the call's requires hold.
proof fn r3_halve_below(t: int, y: int, fuel: nat)
    requires
        t > 0,
        0 <= y <= fuel,
    ensures
        halve_down(t, y, fuel) < t,
    decreases fuel,  // ◀ R3
{
    if y >= t {
        // ? assert(halve_down(t, y, fuel) == halve_down(t, y / 2, (fuel - 1) as nat));
        // ? assert(halve_down(t, y / 2, (fuel - 1) as nat) < t);
        r3_halve_below(t, y / 2, (fuel - 1) as nat);  // ◀ R3
    }
}

// R4 · `proof { lemma(…); }` just before an exec expression changes the GOAL LIST: the lemma's
// ensures is known when the overflow goal of the expression is checked. Exec `/` on unsigned
// integers is the spec `/`, so the result equals a spec fn written with the same formula.
fn r4_ceil_step(x: u32, d: u32) -> (r: u32)
    requires
        0 < d <= 0xFFFF_0000,
        x < d * 16,
    ensures
        r == (d + x / d) / 2,
{
    proof {
        lemma_quot_small(x as int, d as int);  // ◀ R4
    }
    let r = (d + x / d) / 2;
    // ? assert(r == ((d as int) + (x as int) / (d as int)) / 2);
    r
}

// R5 · `loop` with `invariant`, `decreases r` and a `return` inside changes the GOAL LIST: the
// invariant must hold on entry and after each pass that goes round again; r must shrink on those
// passes (not on the one that returns); and the ensures must hold at the `return`. A `requires`
// fact the loop needs (here t > 0, without which r reaches 0 and stops shrinking) is restated.
fn r5_halve_below(x: u32, t: u32) -> (r: u32)
    requires
        t > 0,
    ensures
        r < t,
        r <= x,
{
    let mut r: u32 = x;
    loop
        invariant
            t > 0,  // ◀ R5
            r <= x,  // ◀ R5
        decreases r,
    {
        if r < t {
            return r;
        }
        r = r / 2;
    }
}

// R6 · a ghost variable `let ghost mut k: nat` changes the CONTEXT: it exists only for the proof,
// is updated in `proof { … }`, and an invariant can tie it to a recursive spec fn. Here k is the
// fuel halve_down still has: the rest of the halving from r ends where the whole one from x ends.
fn r6_halve_exec(x: u32, t: u32) -> (r: u32)
    requires
        t > 0,
    ensures
        r == halve_down(t as int, x as int, x as nat),
{
    let mut r: u32 = x;
    let ghost mut k: nat = x as nat;
    loop
        invariant
            t > 0,
            r <= k,  // ◀ R6
            halve_down(t as int, r as int, k) == halve_down(t as int, x as int, x as nat),
        decreases r,
    {
        if r < t {
            return r;
        }
        r = r / 2;
        proof {
            k = (k - 1) as nat;  // ◀ R6
        }
    }
}

// ==== Part W ==================================================================================

// W1 · R3 + R1: an induction whose step needs a nonlinear fact. down_to counts y down while
// d * y > x; the call on y - 1 needs y - 1 >= 0, which follows from d * y > x >= 0 only with
// products (R1).
proof fn w1_down_to_fits(x: int, d: int, y: int, fuel: nat)
    requires
        x >= 0,
        d > 0,
        0 <= y <= fuel,
    ensures
        d * down_to(x, d, y, fuel) <= x,
    decreases fuel,
{
    if d * y > x {
        assert(y > 0) by (nonlinear_arith) requires d * y > x, x >= 0, d > 0;  // ◀ W1
        w1_down_to_fits(x, d, y - 1, (fuel - 1) as nat);
    }
}

// W2 · R4 + R5: halve r from x until it is at most x / d, then a lemma at the return turns that
// exec test into the ensures about the product d * r, which the exec code never computes.
fn w2_halve_to_fit(x: u32, d: u32) -> (r: u32)
    requires
        d > 0,
    ensures
        d * r <= x,
{
    let mut r: u32 = x;
    loop
        invariant
            d > 0,
        decreases r,
    {
        if r <= x / d {
            proof {
                lemma_fits(x as int, d as int, r as int);  // ◀ W2
            }
            return r;
        }
        r = r / 2;
    }
}

} // verus!
