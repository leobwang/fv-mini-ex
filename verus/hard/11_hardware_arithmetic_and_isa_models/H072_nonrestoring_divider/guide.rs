/* Guide for H072 (Non-restoring divider).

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
  - From a terminal: `tools/check-file verus/hard/11_hardware_arithmetic_and_isa_models/H072_nonrestoring_divider/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H072` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a lazy-wrap tick counter,
16-bit words, pages of memory; no divider datapath).
Assumed: Verus basics (fn, proof fn, requires/ensures, while loops with invariants and decreases,
structs, spec fn, u16/u32/i64 and casts), loop isolation (M037 R3), `by (bit_vector)` with
`requires` (E111), and M138 (a clocked datapath proved by an invariant, a one-cycle lemma and an
induction over run).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A lazy-wrap register: a value v kept in [-m, m) stands for its reading norm(v, m) in [0, m).
// A negative v means "m has been subtracted once too often"; the reading adds it back.
pub open spec fn norm(v: int, m: int) -> int {
    if v < 0 { v + m } else { v }
}

// A lazy-wrap tick counter (an overflow counter, as in a phase accumulator). Every tick adds a
// to the register v and, when the old v was nonnegative, also subtracts m: the wrap is done
// early and undone lazily by the reading. w counts the ticks after which v is nonnegative (the
// wraps) and c all ticks. m and a never change. ltick is one tick, lrun(s, k) is k ticks from
// s, built like the exercise's run: the LAST tick is applied to the first k - 1.
pub struct Lz {
    pub m: u16,
    pub a: u16,
    pub v: int,
    pub w: nat,
    pub c: nat,
}

pub open spec fn lstart(m: u16, a: u16) -> Lz {
    Lz { m, a, v: 0, w: 0, c: 0 }
}

pub open spec fn ltick(s: Lz) -> Lz {
    let v1 = if s.v >= 0 { s.v + s.a - s.m } else { s.v + s.a };
    Lz { v: v1, w: s.w + if v1 >= 0 { 1nat } else { 0nat }, c: s.c + 1, ..s }
}

pub open spec fn lrun(s: Lz, k: nat) -> Lz
    decreases k,
{
    if k == 0 { s } else { ltick(lrun(s, (k - 1) as nat)) }
}

// The counter's invariant, stated through the READING, not through v: the c ticks added c * a
// in all, which is w whole wraps of m plus the reading; and the reading lies in [0, m).
pub open spec fn linv(s: Lz) -> bool {
    &&& s.w * s.m + norm(s.v, s.m as int) == s.c * s.a
    &&& 0 <= norm(s.v, s.m as int) < s.m
}

// ==== Part R ==================================================================================

// R1 · `vstd::arithmetic::power2::lemma2_to64();` changes the CONTEXT. vstd's pow2(e) is 2^e, but
// the verifier knows nothing about it by default, not even pow2(0) == 1. The call adds the
// literal values pow2(0) == 1, …, pow2(32), and pow2(64) (33..63 are in lemma2_to64_rest).
// For a bounded exponent (here t < 32) the verifier then gets pow2(t + 1) == 2 * pow2(t) and
// a bound on pow2(t) by trying the 32 values of t, one per literal; this verifies in under a
// second, so no lemma about pow2 in general is needed.
proof fn r1_pow(t: nat)
    requires
        t < 32,
    ensures
        vstd::arithmetic::power2::pow2(t + 1) == 2 * vstd::arithmetic::power2::pow2(t),
        vstd::arithmetic::power2::pow2(t) <= 0x8000_0000,
{
    // ? assert(vstd::arithmetic::power2::pow2(0) == 1);
    vstd::arithmetic::power2::lemma2_to64();  // ◀ R1
}

// R2 · `by (bit_vector)` takes only fixed-width integers, so a nat such as t cannot appear in the
// fact. Name each shift amount as a machine integer (`let a = t as u16;`) and give the relation
// between the names in the assert's `requires` (bit_vector sees nothing else, E111). The step
// changes the GOAL: the fact is proved about a and b, then known about the casts in the ensures.
// Outside bit_vector a shift has no arithmetic meaning, not even a shift by 0 or by 1 (the
// probes). So state the fact in the arithmetic form the proof will use, `2 * (..) + ..`:
// bit_vector accepts spec `*` and `+` on the shifted values, and needs no bound on x here
// (b >= 1, so 2 * (x >> b) + 1 fits the width). The shift-only form `(x >> a) >> 1u16 == x >> b`
// also verifies, but it leaves `>> 1` to be bridged to `/ 2` or `2 *` by another bit_vector fact.
proof fn r2_names(x: u16, t: nat)
    requires
        t < 15,
    ensures
        x >> (t as u16) == 2 * (x >> ((t + 1) as u16)) + ((x >> (t as u16)) & 1u16),
        (x >> (t as u16)) & 1u16 <= 1,
{
    // ? assert(x >> 0u16 == x);
    // ? assert(x >> 0u16 == x) by (bit_vector);
    let a = t as u16;
    let b = (t + 1) as u16;
    // ? assert((x >> a) >> 1u16 == (x >> a) / 2);
    // ? assert(x >> a == 2 * (x >> b) + ((x >> a) & 1u16) && (x >> a) & 1u16 <= 1) by (bit_vector);
    assert(x >> a == 2 * (x >> b) + ((x >> a) & 1u16) && (x >> a) & 1u16 <= 1) by (bit_vector) requires b == a + 1, a < 15;  // ◀ R2
}

// R3 · `assert(F) by (nonlinear_arith);` changes the GOAL: F is proved by a solver that multiplies
// out products. The ordinary arithmetic does not distribute a product of two unknowns:
// (k + 3) * w == k * w + 3 * w is not known by itself.
proof fn r3_regroup(k: nat, w: nat)
    ensures
        (k + 3) * w == k * w + 3 * w,
{
    // ? assert((k + 3) * w == k * w + 3 * w);
    assert((k + 3) * w == k * w + 3 * w) by (nonlinear_arith);  // ◀ R3
}

// R4 · a bound on the READING, 0 <= norm(v, m) < m, changes the CONTEXT: it bounds the register
// on both sides, -m <= v < m, because the verifier splits norm's `if` by itself. The reading is
// also what makes a sign-dependent update uniform: both branches of "subtract m only when v is
// nonnegative" are the reading plus a minus m (the probe; it needs no bound at all).
proof fn r4_reading(v: int, m: int, a: int)
    requires
        0 <= norm(v, m) < m,  // ◀ R4
    ensures
        -m <= v < m,
{
    // ? assert(0 <= v);
    // ? assert((if v >= 0 { v + a - m } else { v + a }) == norm(v, m) + a - m);
}

// R5 · a fact after k ticks, by induction on k: lrun(s, k) unfolds one level by itself, to
// ltick(lrun(s, k - 1)), but what lrun(s, k - 1) is needs the lemma at k - 1. The call changes
// the CONTEXT. Here the fact is what an exec loop needs about the counter: m and a unchanged,
// c == k, at most k wraps, the reading in [0, m).
proof fn r5_count(m: u16, a: u16, k: nat)
    requires
        a < m,
    ensures
        lrun(lstart(m, a), k).m == m,
        lrun(lstart(m, a), k).a == a,
        lrun(lstart(m, a), k).c == k,
        lrun(lstart(m, a), k).w <= k,
        0 <= norm(lrun(lstart(m, a), k).v, m as int) < m,
    decreases k,
{
    if k > 0 {
        // ? assert(lrun(lstart(m, a), k) == ltick(lrun(lstart(m, a), (k - 1) as nat)));
        // ? assert(lrun(lstart(m, a), (k - 1) as nat).c == k - 1);
        r5_count(m, a, (k - 1) as nat);  // ◀ R5
    }
}

// R6 · `lemma_fundamental_div_mod_converse(x, d, q, r)` changes the CONTEXT. Division by a
// variable is nearly unknown to the verifier: from x == p * size + off with 0 <= off < size it
// does not get x / size == p. The lemma (in vstd::arithmetic::div_mod) requires d != 0,
// 0 <= r < d and x == q * d + r, and ensures q == x / d and r == x % d. Here: an address x is
// page p of a memory with pages of size bytes, at offset off.
proof fn r6_page(x: nat, size: nat, p: nat, off: nat)
    requires
        off < size,
        x == p * size + off,
    ensures
        x / size == p,
        x % size == off,
{
    // ? assert(x / size == p);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(x as int, size as int, p as int, off as int);  // ◀ R6
}

// R7 · an exec loop that follows the spec counter, field by field. The exec register v is an
// i64 and the spec's v an int, so `st == lrun(..)` cannot be written; `v == lrun(..).v` can,
// and Verus compares the two as integers. The invariant changes the GOAL LIST: one pass of the
// body must compute exactly what ltick computes. R8 is the same function.
//
// R8 · the lemma called in a `proof { }` block changes the CONTEXT. The invariant says only that
// the registers are the counter's; the lemma at c says which values those are (-m <= v < m,
// w <= c) for the exec overflow goals, and that m and a are still the counter's. Called once
// more after the loop, it bounds the reading, so the cast `as u16` keeps its value.
fn r7_r8_lazy(m: u16, a: u16, k: u32) -> (res: (u32, u16))
    requires
        a < m,
        k <= 1000,
    ensures
        res.0 == lrun(lstart(m, a), k as nat).w,
        res.1 == norm(lrun(lstart(m, a), k as nat).v, m as int),
{
    let mut v: i64 = 0;
    let mut w: u32 = 0;
    let mut c: u32 = 0;
    while c < k
        invariant
            a < m,
            k <= 1000,
            c <= k,
            v == lrun(lstart(m, a), c as nat).v,  // ◀ R7
            w == lrun(lstart(m, a), c as nat).w,  // ◀ R7
        decreases k - c,
    {
        // ? assert(-(m as int) <= v < m);
        proof {
            r5_count(m, a, c as nat);  // ◀ R8
        }
        let v1 = if v >= 0 { v + a as i64 - m as i64 } else { v + a as i64 };
        w = if v1 >= 0 { w + 1 } else { w };
        v = v1;
        c = c + 1;
    }
    proof {
        r5_count(m, a, k as nat);  // ◀ R8
    }
    if v < 0 {
        (w, (v + m as i64) as u16)
    } else {
        (w, v as u16)
    }
}

// ==== Part W ==================================================================================

// W1 · R4 + R3: one tick keeps linv. In both branches the new v is the reading plus a minus m
// (R4's probe), so the new reading and the new w follow from the old reading alone; the
// verifier splits the `if`s itself. What it cannot do is the two products the tick creates,
// (w + 1) * m and (c + 1) * a: multiply them out (R3).
proof fn w1_tick(s: Lz)
    requires
        linv(s),
        s.a < s.m,
    ensures
        linv(ltick(s)),
{
    assert((s.w + 1) * s.m == s.w * s.m + s.m) by (nonlinear_arith);  // ◀ W1
    assert((s.c + 1) * s.a == s.c * s.a + s.a) by (nonlinear_arith);  // ◀ W1
}

// W2 · R5 + W1: linv after k ticks. Step: the lemma at k - 1, then the one-tick lemma on the
// state after k - 1 ticks. Base: w is 0 at lstart(m, a), but w * m is a product of two terms,
// which the solver leaves alone (R3) even when one of them is 0: assert that it is 0.
proof fn w2_run(m: u16, a: u16, k: nat)
    requires
        a < m,
    ensures
        lrun(lstart(m, a), k).m == m,
        lrun(lstart(m, a), k).a == a,
        lrun(lstart(m, a), k).c == k,
        linv(lrun(lstart(m, a), k)),
    decreases k,
{
    if k == 0 {
        assert(lstart(m, a).w * lstart(m, a).m == 0);  // ◀ W2
    } else {
        w2_run(m, a, (k - 1) as nat);  // ◀ W2
        w1_tick(lrun(lstart(m, a), (k - 1) as nat));  // ◀ W2
    }
}

// W3 · W2 + R6: after k ticks the counter has divided k * a by m: w is the quotient and the
// reading (not v) is the remainder. linv at k gives the converse's three requires.
proof fn w3_readout(m: u16, a: u16, k: nat)
    requires
        a < m,
    ensures
        lrun(lstart(m, a), k).w == (k * a) / (m as int),
        norm(lrun(lstart(m, a), k).v, m as int) == (k * a) % (m as int),
{
    w2_run(m, a, k);  // ◀ W3
    let s = lrun(lstart(m, a), k);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse((k * a) as int, m as int, s.w as int, norm(s.v, m as int));  // ◀ W3
}

} // verus!
