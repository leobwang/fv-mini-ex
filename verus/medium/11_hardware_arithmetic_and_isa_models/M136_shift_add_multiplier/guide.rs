/* Guide for M136 (Shift-and-add multiplier).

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
  - From a terminal: `tools/check-file verus/medium/11_hardware_arithmetic_and_isa_models/M136_shift_add_multiplier/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M136` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (16-bit words, a counter that
steps by 3, a register that only shifts right; no multiplier, no accumulator).
Assumed: Verus basics (proof fn, requires/ensures, structs, u16/u32/u64, spec fn), E111
(`assert(..) by (bit_vector) requires ..;`), M132's R1 and R4 (induction by a recursive proof fn,
`by (nonlinear_arith) requires ..`) and M134's R1 and R2 (a clocked model run(st, k) with induction
over cycles; bit_vector facts with a variable shift amount). R2 and R5 recall those two here.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A clocked counter: each tick adds 1 to t and 3 to d. steps(c, k) is the state after k ticks,
// built like the exercise's run: the k-th tick is applied to the state after k - 1 ticks.
pub struct Clk {
    pub t: u32,
    pub d: u32,
}

pub open spec fn tick(c: Clk) -> Clk {
    Clk { t: (c.t + 1) as u32, d: (c.d + 3) as u32 }
}

pub open spec fn steps(c: Clk, k: nat) -> Clk
    decreases k,
{
    if k == 0 { c } else { tick(steps(c, (k - 1) as nat)) }
}

pub open spec fn zero() -> Clk {
    Clk { t: 0, d: 0 }
}

// A 16-bit register x that shifts right by one place per clock, with a clock count n.
pub struct Sh {
    pub x: u16,
    pub n: u16,
}

pub open spec fn shr(s: Sh) -> Sh {
    Sh { x: s.x >> 1u16, n: (s.n + 1) as u16 }
}

pub open spec fn shifts(s: Sh, k: nat) -> Sh
    decreases k,
{
    if k == 0 { s } else { shr(shifts(s, (k - 1) as nat)) }
}

pub open spec fn start(x0: u16) -> Sh {
    Sh { x: x0, n: 0 }
}

// ==== Part R ==================================================================================

// R1 · a bit_vector BRIDGE changes the CONTEXT: outside bit_vector, `x >> 1u16` and `x & 1u16` have
// no arithmetic meaning at all. A bit_vector fact that relates them to + and * hands their meaning
// to the ordinary solver. Here: an odd x is twice its right shift plus one. A fact that holds in
// one case only is guarded, `A ==> F`. The same goes for `<<`: x << 1 doubles only when the top
// bit is clear, so that fact needs a bound.
proof fn r1_halve(x: u16)
    requires
        x & 1u16 == 1u16,
    ensures
        x == 2 * (x >> 1u16) + 1,
{
    // ? assert(x == 2 * (x >> 1u16) + 1);
    // ? assert(x << 1u16 == 2 * x) by (bit_vector);
    // ? assert(x < 0x8000 ==> x << 1u16 == 2 * x) by (bit_vector);
    assert(x & 1u16 == 1u16 ==> x == 2 * (x >> 1u16) + 1) by (bit_vector);  // ◀ R1
}

// R2 · a bit_vector fact with a VARIABLE shift amount (M134 R2) changes the CONTEXT: it says what a
// register looks like after k clocks (x shifted k places), for every k at once. The bound on k goes in the
// `requires` (E111): at k = 0xFFFF, (k + 1) as u16 wraps to 0 and the fact is false. A cast inside
// is fine too: a u16 shifted left fewer than 16 places into a u32 stays below 2^31.
proof fn r2_shape(x: u16, k: u16)
    requires
        k < 16,
    ensures
        (x >> k) >> 1u16 == x >> ((k + 1) as u16),
{
    // ? assert((x >> k) >> 1u16 == x >> ((k + 1) as u16)) by (bit_vector);
    // ? assert(x >> 0u16 == x);
    // ? assert(((x as u32) << (k as u32)) < 0x8000_0000u32) by (bit_vector) requires k < 16;
    assert((x >> k) >> 1u16 == x >> ((k + 1) as u16)) by (bit_vector) requires k < 16;  // ◀ R2
}

// R3 · `by (nonlinear_arith) requires ..` (M132 R4) changes the CONTEXT. The ordinary solver does
// not multiply out p * q when q == 3 * h + 2. nonlinear_arith does, from its own `requires` only. Write
// the right side in the shape the goal uses: (3 * p) * h and 3 * (p * h) are different terms to the
// ordinary solver.
proof fn r3_regroup(p: nat, q: nat, h: nat)
    requires
        q == 3 * h + 2,
    ensures
        p * q == 2 * p + (3 * p) * h,
{
    // ? assert(p * q == 2 * p + (3 * p) * h);
    // ? assert(2 * (p * h) == (2 * p) * h);
    assert(p * q == 2 * p + (3 * p) * h) by (nonlinear_arith) requires q == 3 * h + 2;  // ◀ R3
}

// R4 · a bound for a narrowing cast changes the CONTEXT. In spec code `(e) as u32` equals e only
// where e is KNOWN to fit; otherwise its value is unknown (not e mod 2^32). For a product of machine integers, `by (nonlinear_arith)` with no `requires`
// proves the bound: it knows the range of each machine-typed variable (x: u16 gives x < 2^16),
// which the ordinary solver cannot multiply.
proof fn r4_fits(x: u16, y: u16)
    ensures
        (x * y) as u32 == x * y,
{
    // ? assert(x * y <= 0xFFFF_FFFF);
    assert(x * y <= 0xFFFF_FFFF) by (nonlinear_arith);  // ◀ R4
}

// R5 · induction over clock cycles (M134 R1) changes the CONTEXT. steps(c, k) unfolds one level by itself
// (steps(c, k) is tick of steps(c, k - 1)), but what steps(c, k - 1) is needs the lemma for k - 1:
// a recursive call, `decreases k`. The `requires k <= 1000` keeps t and d far from wrapping.
proof fn r5_count(k: nat)
    requires
        k <= 1000,
    ensures
        steps(zero(), k).t == k,
        steps(zero(), k).d == 3 * k,
    decreases k,
{
    if k > 0 {
        // ? assert(steps(zero(), k) == tick(steps(zero(), (k - 1) as nat)));
        // ? assert(steps(zero(), (k - 1) as nat).d == 3 * (k - 1));
        r5_count((k - 1) as nat);  // ◀ R5
    }
}

// ==== Part W ==================================================================================

// W1 · R5 + R2: the shifting register's shape after k clocks, by induction on k.
//   step: the hypothesis for k - 1 (R5), then one bit_vector fact that carries the shape one clock
//   further (R2). It is guarded (R1) instead of using `requires`: n < 16 comes from the hypothesis;
//   base: x0 >> 0 == x0, which also needs bit_vector (R1: a shift means nothing outside it).
proof fn w1_shifter(x0: u16, k: nat)
    requires
        k <= 16,
    ensures
        shifts(start(x0), k).n == k,
        shifts(start(x0), k).x == x0 >> shifts(start(x0), k).n,
    decreases k,
{
    if k > 0 {
        let m = (k - 1) as nat;
        w1_shifter(x0, m);  // ◀ W1
        let n = shifts(start(x0), m).n;
        assert(n < 16 ==> (x0 >> n) >> 1u16 == x0 >> ((n + 1) as u16)) by (bit_vector);  // ◀ W1
    } else {
        assert(x0 >> 0u16 == x0) by (bit_vector);  // ◀ W1
    }
}

// W2 · R1 + R3 + R4: for an odd x, 2 * ((x >> 1) * y) + y is x * y and fits a u32.
//   bridge the low bit and the shift (R1), multiply out (R3, here with the bridged form written in
//   the fact, so it needs no `requires`), bound the product (R4).
proof fn w2_odd_product(x: u16, y: u16)
    requires
        x & 1u16 == 1u16,
    ensures
        (2 * ((x >> 1u16) * y) + y) as u32 == x * y,
{
    let h = x >> 1u16;
    assert(x & 1u16 == 1u16 ==> x == 2 * h + 1) by (bit_vector) requires h == x >> 1u16;  // ◀ W2
    assert((2 * h + 1) * y == 2 * (h * y) + y) by (nonlinear_arith);  // ◀ W2
    assert(x * y <= 0xFFFF_FFFF) by (nonlinear_arith);  // ◀ W2
}

} // verus!
