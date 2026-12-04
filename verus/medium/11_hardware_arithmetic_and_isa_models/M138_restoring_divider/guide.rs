/* Guide for M138 (Restoring divider).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). Other probes are broken alternatives that show
    an error on purpose.
  - When a postcondition fails, the ✔/✘ tree under the error (--expand-errors) shows which part the
    verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/medium/11_hardware_arithmetic_and_isa_models/M138_restoring_divider/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M138` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no divider, no remainder).
Assumed: Verus basics (fn, requires/ensures, spec fn, proof fn, structs, if/else in proofs,
induction by a proof fn that calls itself), u32/u64 and casts, `by (bit_vector)` with
`requires` (E111).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A walking-ones register: a single 1 bit that moves up one place per clock cycle (a test-pattern
// generator). m is the register, t the cycle count. wcycle is one clock cycle, and wrun(s, k) is
// k cycles from s, built like the exercise's run: the LAST cycle is applied to the first k - 1.
pub struct Walk {
    pub m: u32,
    pub t: nat,
}

pub open spec fn winit() -> Walk {
    Walk { m: 1, t: 0 }
}

pub open spec fn wcycle(s: Walk) -> Walk {
    Walk { m: (2 * s.m) as u32, t: s.t + 1 }
}

pub open spec fn wrun(s: Walk, k: nat) -> Walk
    decreases k,
{
    if k == 0 { s } else { wcycle(wrun(s, (k - 1) as nat)) }
}

// The register's invariant: after t cycles the 1 bit is at position t.
pub open spec fn winv(s: Walk) -> bool {
    s.m == vstd::arithmetic::power2::pow2(s.t)
}

// ==== Part R ==================================================================================

// R1 · `vstd::arithmetic::power2::lemma2_to64();` changes the CONTEXT. vstd's pow2(e) is 2^e, but
// the verifier knows nothing about it by default, not even pow2(0) == 1. The call adds
// pow2(0) == 1, pow2(1) == 2, …, pow2(32) == 2^32 (and pow2(64)). When the exponent t is bounded
// (here t < 31), the verifier uses those literals for a symbolic t too: it gets
// pow2(t + 1) == 2 * pow2(t) and the bound 2 * pow2(t) < 2^32, because the solver can split on
// which of the finitely many values 0..30 t has and look each one up.
proof fn r1_pow(t: nat)
    requires
        t < 31,
    ensures
        vstd::arithmetic::power2::pow2(t + 1) == 2 * vstd::arithmetic::power2::pow2(t),
        2 * vstd::arithmetic::power2::pow2(t) < 0x1_0000_0000,
{
    // ? assert(vstd::arithmetic::power2::pow2(0) == 1);
    vstd::arithmetic::power2::lemma2_to64();  // ◀ R1
}

// R2 · a narrowing cast inside a spec fn, here wcycle's `(2 * s.m) as u32`, equals 2 * s.m only
// when 2 * s.m fits in a u32; otherwise its value is unknown (Verus does not even say it wraps).
// So a lemma about one cycle needs a BOUND that makes the cast exact. The `requires` s.t < 31
// changes the CONTEXT: with winv, m == 2^t <= 2^30, so 2 * m fits.
proof fn r2_step(s: Walk)
    requires
        winv(s),
        s.t < 31,  // ◀ R2
    ensures
        winv(wcycle(s)),
{
    vstd::arithmetic::power2::lemma2_to64();
}

// R3 · an invariant holds after k cycles, by induction on k. wrun(s, k) unfolds one level to
// wcycle(wrun(s, k - 1)), so the step case is: the call for k - 1 (the induction hypothesis),
// then the one-cycle lemma r2_step on the state wrun(winit(), k - 1). The call changes the
// CONTEXT: winv of the next state is known after it. Its `requires` s.t < 31 is a goal at the
// call, which is why the lemma also says what t is after k cycles (`.t == k`).
proof fn r3_run(k: nat)
    requires
        k <= 31,
    ensures
        wrun(winit(), k).t == k,  // ◀ R3
        winv(wrun(winit(), k)),
    decreases k,
{
    if k == 0 {
        vstd::arithmetic::power2::lemma2_to64();  // ◀ R3
    } else {
        // ? assert(wrun(winit(), (k - 1) as nat).t == (k - 1) as nat);
        r3_run((k - 1) as nat);  // ◀ R3
        r2_step(wrun(winit(), (k - 1) as nat));  // ◀ R3
    }
}

// R4 · `by (bit_vector)` takes only fixed-width integers: a nat such as t cannot appear in the
// fact. So name each shift amount as a machine integer, `let a = t as u16;`, and give the
// relation between the names in the assert's `requires` (bit_vector sees nothing else, E111).
// A field of a struct variable (w.m for a Walk w) is rejected too, even a u32 field: name it
// first, `let x = w.m;`, and write x in the fact.
// The step changes the GOAL: the fact is proved about a and b, and is then known about the
// shifts in the ensures, since a and b are those casts.
proof fn r4_names(x: u16, t: nat)
    requires
        t < 15,
    ensures
        x << ((t + 1) as u16) == (x << (t as u16)) << 1u16,
        (x >> (t as u16)) & 1u16 <= 1,
{
    let a = t as u16;
    let b = (t + 1) as u16;
    // ? assert(x << b == (x << a) << 1u16 && (x >> a) & 1u16 <= 1) by (bit_vector);
    assert(x << b == (x << a) << 1u16 && (x >> a) & 1u16 <= 1) by (bit_vector) requires b == a + 1, a < 15;  // ◀ R4
}

// R5 · `assert(F) by (nonlinear_arith);` changes the GOAL: F is proved by a solver that multiplies
// out products. The ordinary arithmetic does not distribute a product of two unknowns:
// (3 * k + 2) * w == 3 * (k * w) + 2 * w is not known by itself. The identity needs no
// `requires`: it holds for all k, w.
proof fn r5_spread(k: nat, w: nat)
    ensures
        (3 * k + 2) * w + 1 == 3 * (k * w) + 2 * w + 1,
{
    // ? assert((3 * k + 2) * w == 3 * (k * w) + 2 * w);
    assert((3 * k + 2) * w == 3 * (k * w) + 2 * w) by (nonlinear_arith);  // ◀ R5
}

// R6 · `lemma_fundamental_div_mod_converse(x, d, q, r)` changes the CONTEXT. Division by a
// variable is nearly unknown to the verifier: from t == h * w + c with 0 <= c < w it does not get
// t / w == h. The lemma (in vstd::arithmetic::div_mod) requires d != 0, 0 <= r < d and
// x == q * d + r, and ensures q == x / d and r == x % d. Here: a time stamp t is h whole windows
// of width w plus an offset c.
proof fn r6_window(t: nat, w: nat, h: nat, c: nat)
    requires
        c < w,
        t == h * w + c,
    ensures
        t / w == h,
        t % w == c,
{
    // ? assert(t / w == h);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(t as int, w as int, h as int, c as int);  // ◀ R6
}

// ==== Part W ==================================================================================

// W1 · R3 + R1: the register after 31 cycles holds 2^31. The invariant at k = 31 (R3) gives
// m == pow2(31), and the literal value of pow2(31) comes from R1.
proof fn w1_after_31()
    ensures
        wrun(winit(), 31).m == 0x8000_0000,
{
    r3_run(31);  // ◀ W1
    vstd::arithmetic::power2::lemma2_to64();  // ◀ W1
}

// W2 · R5 + R6: tripling a time stamp. If t is h windows plus c, and 3 * c still fits in a
// window, then 3 * t is 3 * h windows plus 3 * c. Regroup 3 * (h * w) as (3 * h) * w (R5), then
// read the quotient and remainder off with the converse (R6).
proof fn w2_triple(t: nat, w: nat, h: nat, c: nat)
    requires
        3 * c < w,
        t == h * w + c,
    ensures
        (3 * t) / w == 3 * h,
        (3 * t) % w == 3 * c,
{
    assert(3 * (h * w) == (3 * h) * w) by (nonlinear_arith);  // ◀ W2
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse((3 * t) as int, w as int, (3 * h) as int, (3 * c) as int);  // ◀ W2
}

} // verus!
