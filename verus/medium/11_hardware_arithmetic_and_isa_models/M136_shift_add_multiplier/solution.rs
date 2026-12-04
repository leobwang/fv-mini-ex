// M136 | Shift-and-add multiplier | 15-20 min | cycle/run datapath model, bit_vector bridges for & >> <<, variable-shift register shape, nonlinear invariant, no-wrap bound for a narrowing cast
// GOAL
//   A shift-and-add multiplier forms the 64-bit product of two 32-bit words a, b in 32 clock
//   cycles. Its registers (struct Mul): acc, the u64 running sum; mcand, the multiplicand a
//   widened to u64; mplier, the multiplier b; i, the cycle count. cycle(s) is one clock: if the low
//   bit of mplier is 1 (mplier & 1u32 == 1u32), add mcand to acc, where the cast `as u64` keeps
//   acc a u64 (a sum past 2^64 - 1 would lose its high bits); then shift mcand left one place
//   (x << 1: every bit moves up, the top bit is lost), shift mplier right one place (x >> 1: every
//   bit moves down, the low bit is lost) and add 1 to i. run(s, k) is the state after k cycles,
//   init(a, b) the state before the first. Prove mul_correct: after 32 cycles acc is exactly
//   a * b (so that cast never drops a bit).
//
// GUIDE
//   Entries R1–R5 and worked combinations W1–W2, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The proof fn below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
struct Mul {
    acc: u64,
    mcand: u64,
    mplier: u32,
    i: u32,
}

spec fn cycle(s: Mul) -> Mul {
    Mul {
        acc: if s.mplier & 1u32 == 1u32 { (s.acc + s.mcand) as u64 } else { s.acc },
        mcand: s.mcand << 1u64,
        mplier: s.mplier >> 1u32,
        i: (s.i + 1) as u32,
    }
}

spec fn run(s: Mul, k: nat) -> Mul
    decreases k,
{
    if k == 0 { s } else { cycle(run(s, (k - 1) as nat)) }
}

spec fn init(a: u32, b: u32) -> Mul {
    Mul { acc: 0, mcand: a as u64, mplier: b, i: 0 }
}
// END SPEC

// The registers after every cycle, in terms of the cycle count s.i.
spec fn regs(a: u32, b: u32, s: Mul) -> bool {
    &&& s.i <= 32
    &&& s.mcand == (a as u64) << (s.i as u64)
    &&& s.mplier == b >> s.i
    &&& s.acc + s.mcand * s.mplier == a * b
}

proof fn cycle_step(a: u32, b: u32, s: Mul)
    requires
        regs(a, b, s),
        s.i < 32,
    ensures
        regs(a, b, cycle(s)),
{
    let (mc, mp, i) = (s.mcand, s.mplier, s.i);
    let h = mp >> 1u32;
    // WHY: the bit-vector solver sees only its own requires; the shape bounds mc below 2^63,
    // so the shift loses no bit and doubles.
    assert(mc << 1u64 == 2 * mc && mc << 1u64 == (a as u64) << ((i + 1) as u64)) by (bit_vector)
        requires mc == (a as u64) << (i as u64), i < 32;
    assert(h == b >> ((i + 1) as u32)) by (bit_vector) requires mp == b >> i, h == mp >> 1u32, i < 32;
    assert(mp & 1u32 == 1u32 ==> mp == 2 * h + 1) by (bit_vector) requires h == mp >> 1u32;
    assert(mp & 1u32 != 1u32 ==> mp == 2 * h) by (bit_vector) requires h == mp >> 1u32;
    // WHY: the no-wrap fact: acc + mc <= acc + mc * mp == a * b, which fits.
    assert(a * b <= u64::MAX) by (nonlinear_arith);
    if mp & 1u32 == 1u32 {
        // WHY: (2 * mc) * h, the new registers' product; 2 * (mc * h) is another term.
        assert(mc * mp == mc + (2 * mc) * h) by (nonlinear_arith) requires mp == 2 * h + 1;
    } else {
        assert(mc * mp == (2 * mc) * h) by (nonlinear_arith) requires mp == 2 * h;
    }
}

proof fn run_regs(a: u32, b: u32, k: nat)
    requires
        k <= 32,
    ensures
        regs(a, b, run(init(a, b), k)),
        run(init(a, b), k).i == k,
    decreases k,
{
    if k > 0 {
        run_regs(a, b, (k - 1) as nat);
        cycle_step(a, b, run(init(a, b), (k - 1) as nat));
    } else {
        // WHY: even a shift by 0 means nothing outside bit_vector.
        assert((a as u64) << 0u64 == a as u64 && b >> 0u32 == b) by (bit_vector);
    }
}

/* SKELETON · mul_correct
  The proof is an induction over clock cycles, with an invariant on the registers.
  1. Write a spec fn, say regs(a, b, s), for what holds after every cycle, in terms of s.i:
       s.i <= 32
       mcand is a widened to u64 and shifted left s.i places; mplier is b shifted           R2
       right s.i places (the registers' shape)
       acc plus the part still to add, s.mcand * s.mplier, is a * b
  2. A one-cycle lemma, say cycle_step(a, b, s): from regs(a, b, s) and s.i < 32, prove
     regs(a, b, cycle(s)). Name the registers with lets, and h for mplier >> 1u32.
       the new mcand doubles and keeps its shape (one assert: the shape and i < 32
         rule out a lost top bit)                                                          R1 R2
       the new mplier h keeps its shape                                                     R2
       mplier is 2 * h + 1 or 2 * h, by its low bit: two guarded facts                      R1
       a * b fits in a u64, so the `as u64` in cycle drops nothing                          R4
       per case, mcand * mplier multiplied out, written with the product of the NEW
       registers (the new mcand as twice the old) so it matches regs at cycle(s)            R3
  3. The induction lemma: for k <= 32, regs(a, b, run(init(a, b), k)) and
     run(init(a, b), k).i == k (R5). Base: the shapes at 0 (a shift by 0 also needs
     bit_vector, R1). Step: call it at (k - 1) as nat, then cycle_step on the state after
     k - 1 cycles.
  4. mul_correct: the lemma at 32, then mplier is b >> 32u32, which bit_vector shows is 0.
  Checkpoints. Without step 4's bit_vector fact: "postcondition not satisfied" on the ensures.
  Without the a * b bound: "postcondition not satisfied" on cycle_step's ensures.
  Without the two low-bit facts: "requires not satisfied" on both nonlinear_arith `requires`.
  With the odd case written as `s.mcand + 2 * (s.mcand * h)`: that assert verifies, but
  "postcondition not satisfied" on cycle_step's ensures. Without the base case's fact:
  "postcondition not satisfied" on the regs clause of the induction lemma. Try a checkpoint on
  a copy of this file: `tools/check-file <copy>` verifies it as it stands.
*/
// BEGIN SPEC
proof fn mul_correct(a: u32, b: u32)
    ensures
        run(init(a, b), 32).acc as int == a as int * b as int,
// END SPEC
{
    run_regs(a, b, 32);
    assert(b >> 32u32 == 0u32) by (bit_vector);
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. After k cycles the registers have a shape: mcand is a shifted left k places, mplier is b
    shifted right k places, and acc + mcand * mplier is still a * b (W1 is a shape proof, W2 the
    odd-bit product with its bound).
H2. Bundle those facts (and i <= 32) in a spec fn. Prove a one-cycle lemma: bit_vector bridges
    for the new registers and the low bit (R1, R2), a * b <= u64::MAX (R4), and per low-bit case
    the product multiplied out with nonlinear_arith in the new registers' shape (R3). Then induct
    over k <= 32 (R5), and finish with b >> 32u32 == 0u32 by bit_vector.
H3. spec fn regs(a: u32, b: u32, s: Mul) -> bool { s.i <= 32 && s.mcand == (a as u64) << (s.i as u64)
        && s.mplier == b >> s.i && s.acc + s.mcand * s.mplier == a * b }
    In cycle_step, with lets mc, mp, i for the registers and h = mp >> 1u32:
        assert(mc << 1u64 == 2 * mc && mc << 1u64 == (a as u64) << ((i + 1) as u64)) by (bit_vector)
            requires mc == (a as u64) << (i as u64), i < 32;
        assert(mp & 1u32 == 1u32 ==> mp == 2 * h + 1) by (bit_vector) requires h == mp >> 1u32;
        assert(a * b <= u64::MAX) by (nonlinear_arith);
        odd case: assert(mc * mp == mc + (2 * mc) * h) by (nonlinear_arith) requires mp == 2 * h + 1;
*/
