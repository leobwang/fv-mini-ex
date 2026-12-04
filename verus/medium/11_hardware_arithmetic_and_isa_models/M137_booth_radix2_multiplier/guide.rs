/* Guide for M137 (Booth radix-2 signed multiplier).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). Other probes are broken alternatives that show
    an error on purpose.
  - When a postcondition or a lemma's precondition fails, the ✔/✘ tree under the error
    (--expand-errors) shows which part the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/medium/11_hardware_arithmetic_and_isa_models/M137_booth_radix2_multiplier/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M137` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (decimal digits, no binary, no
signed values).
Assumed: Verus basics (spec fn, proof fn, requires/ensures, structs, if/else in proofs) and
induction by a proof fn that calls itself (M132).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// pow10(n) = 10^n, recursive like the topic's pow2.
pub open spec fn pow10(n: nat) -> nat
    decreases n,
{
    if n == 0 { 1 } else { 10 * pow10((n - 1) as nat) }
}

// digit(t, i) = decimal digit i of t (digit 0 is the units digit).
pub open spec fn digit(t: nat, i: nat) -> nat {
    (t / pow10(i)) % 10
}

// A clamped counter: each bump adds 1 to c while i < lim, and always advances i.
pub struct Clamp {
    pub lim: nat,
    pub i: nat,
    pub c: nat,
}

pub open spec fn bump(s: Clamp) -> Clamp {
    Clamp { lim: s.lim, i: s.i + 1, c: if s.i < s.lim { s.c + 1 } else { s.c } }
}

// bumps(s, k) = k bumps from s (it peels off the LAST bump).
pub open spec fn bumps(s: Clamp, k: nat) -> Clamp
    decreases k,
{
    if k == 0 { s } else { bump(bumps(s, (k - 1) as nat)) }
}

// A decimal shift-and-add machine: tick i adds u times digit i of w, weighted 10^i, to t.
pub struct Dec {
    pub u: int,
    pub w: nat,
    pub t: int,
    pub i: nat,
}

pub open spec fn tick(s: Dec) -> Dec {
    Dec { u: s.u, w: s.w, t: s.t + s.u * digit(s.w, s.i) * pow10(s.i), i: s.i + 1 }
}

pub open spec fn ticks(s: Dec, k: nat) -> Dec
    decreases k,
{
    if k == 0 { s } else { tick(ticks(s, (k - 1) as nat)) }
}

pub open spec fn start(u: int, w: nat) -> Dec {
    Dec { u, w, t: 0, i: 0 }
}

// ==== Part R ==================================================================================

// R1 · a lemma about bumps(Clamp { lim, i: 0, c: 0 }, k) for every k, by induction on k, changes the GOAL LIST: one
// `ensures` clause per fact, and the call on k - 1 makes all of them known for the state one
// bump earlier. The step reads s.lim and s.i, so the lemma must also say what those fields are
// after k bumps (lim unchanged, i == k): the hypothesis then says what the last bump reads.
proof fn r1_clamp(lim: nat, k: nat)
    ensures
        bumps(Clamp { lim, i: 0, c: 0 }, k).lim == lim,  // ◀ R1
        bumps(Clamp { lim, i: 0, c: 0 }, k).i == k,  // ◀ R1
        bumps(Clamp { lim, i: 0, c: 0 }, k).c == if k < lim { k } else { lim },
    decreases k,
{
    if k > 0 {
        r1_clamp(lim, (k - 1) as nat);  // ◀ R1
    }
}

// R2 · `pow10(n) > 0` is not known for a variable n: pow10 unfolds one level by itself, but the
// level below stays unknown. A lemma by induction supplies it; other lemmas need it in their
// `requires` (R3).
proof fn r2_pow10_pos(n: nat)
    ensures
        pow10(n) > 0,
    decreases n,
{
    if n > 0 {
        // ? assert(pow10(n) > 0);
        r2_pow10_pos((n - 1) as nat);  // ◀ R2
    }
}

// R3 · a library lemma called by its full path,
// `vstd::arithmetic::div_mod::lemma_mod_breakdown(x, y, z);`, changes the CONTEXT: afterwards
// x % (y * z) == y * ((x / y) % z) + x % y is known. Its `requires` 0 <= x, 0 < y, 0 < z are
// goals at the call ("precondition not satisfied"), so y = pow10(i) needs R2 first.
proof fn r3_breakdown(t: nat, i: nat)
    ensures
        t % (pow10(i) * 10) == pow10(i) * digit(t, i) + t % pow10(i),
{
    r2_pow10_pos(i);  // ◀ R3
    vstd::arithmetic::div_mod::lemma_mod_breakdown(t as int, pow10(i) as int, 10);  // ◀ R3
}

// R4 · `assert(F) by (nonlinear_arith) requires A1, A2;` changes the GOAL: F is proved from the
// listed facts alone, by a solver that regroups products (u * d * p is (u * d) * p, and the
// ordinary solver does not regroup it as u * (d * p)). It sees a `let` name as a plain unknown,
// not as its definition. Name every part first (d, p, lo below), so that F is an identity
// between products of unknowns: with digit(w, m) and w % pow10(m) written out, the solver also
// tries to reason about their `/` and `%`, and gives up.
proof fn r4_regroup(u: int, t: int, w: nat, m: nat)
    requires
        t == u * (w % pow10(m)),
    ensures
        t + u * digit(w, m) * pow10(m) == u * (pow10(m) * digit(w, m) + w % pow10(m)),
{
    let d = digit(w, m);
    let p = pow10(m);
    let lo = w % pow10(m);
    // ? assert(t + u * digit(w, m) * pow10(m) == u * (pow10(m) * digit(w, m) + w % pow10(m))) by (nonlinear_arith) requires t == u * (w % pow10(m));
    // ? assert(t + u * d * p == u * (p * d + lo)) by (nonlinear_arith);
    assert(t + u * d * p == u * (p * d + lo)) by (nonlinear_arith) requires t == u * lo;  // ◀ R4
}

// R5 · `assert(e == v);` for a factor e of a product changes the CONTEXT. With n == 0, the
// factor e = w % pow10(n) + pow10(n) is provably 1, and each of its parts is known (the probes),
// but the verifier does not evaluate e inside the product u * e by itself. Asserting the whole
// factor's value, written exactly as it appears in the product, puts it where the arithmetic
// uses it.
proof fn r5_factor(u: int, w: nat, n: nat)
    requires
        n == 0,
    ensures
        u * (w % pow10(n) + pow10(n)) == u,
{
    // ? assert(pow10(n) == 1);
    // ? assert(w % pow10(n) == 0);
    assert(w % pow10(n) + pow10(n) == 1);  // ◀ R5
}

// R6 · `assert(F) by (compute);` changes the GOAL: Verus's interpreter evaluates F first,
// unfolding pow10(5) all the way down; afterwards F is known. Without it pow10(5) unfolds one
// level only, to 10 * pow10(4).
proof fn r6_compute(w: u16)
    ensures
        (w as nat) % pow10(5) == w,
{
    // ? assert(pow10(5) == 100000);
    assert(pow10(5) == 100000) by (compute);  // ◀ R6
}

// ==== Part W ==================================================================================

// W1 · R2 + R3: the low i + 1 digits of t are digit i times 10^i plus the low i digits.
//   The product is written in the lemma's order, pow10(i) * digit(t, i).
proof fn w1_low(t: nat, i: nat)
    ensures
        t % pow10(i + 1) == pow10(i) * digit(t, i) + t % pow10(i),
{
    r2_pow10_pos(i);  // ◀ W1
    vstd::arithmetic::div_mod::lemma_mod_breakdown(t as int, pow10(i) as int, 10);  // ◀ W1
}

// W2 · R1 + R4 + R5 with W1: after k ticks the machine holds u times the low k digits of w.
//   base: the factor w % pow10(k) is 0 inside the product (R5);
//   step: the hypothesis for k - 1 (R1), W1 for digit k - 1, then name the parts and regroup,
//   with the hypothesis and W1 restated over the names (R4).
proof fn w2_ticks(u: int, w: nat, k: nat)
    ensures
        ticks(start(u, w), k).u == u,
        ticks(start(u, w), k).w == w,
        ticks(start(u, w), k).i == k,
        ticks(start(u, w), k).t == u * (w % pow10(k)),
    decreases k,
{
    if k == 0 {
        assert(w % pow10(k) == 0);  // ◀ W2
    } else {
        let m = (k - 1) as nat;
        let s = ticks(start(u, w), m);
        w2_ticks(u, w, m);
        w1_low(w, m);
        let d = digit(w, m);
        let p = pow10(m);
        let lo = w % pow10(m);
        let lo2 = w % pow10(k);
        assert(s.t + u * d * p == u * lo2) by (nonlinear_arith) requires s.t == u * lo, lo2 == p * d + lo;  // ◀ W2
    }
}

} // verus!
