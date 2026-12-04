// H074 | Multicycle RV32M unit with a start/done handshake | 1-2 h | learner-written inductive invariant, start/done handshake FSM, enum is-tests, per-op datapath invariants, latched output, u64 halves by bit_vector, zero factor by nonlinear_arith, induction over an input Seq, milestones
// GOAL
//   An iterative multiply/divide unit for four RV32M instructions (RISC-V Unprivileged ISA
//   20191213, M extension; MUL, MULHU, DIVU and REMU only), modelled clock by clock.
//   m_spec(op, a, b) is what the ISA defines for 32-bit words a, b: MUL the low 32 bits of
//   a * b (wrap(x) is x mod 2^32), MULHU the high 32 bits ((a * b) / 2^32), DIVU a / b and
//   REMU a % b, where b == 0 gives 0xFFFF_FFFF (all ones) and a.
//   A state Unit holds the control bits busy and done, the latched op, a and b, a cycle
//   counter count, the datapath registers and the output register result. Each clock the unit
//   reads an input Inp (start, op, a, b), and tick(s, inp) is the next state. The input is
//   sampled only when the unit is not busy: start then latches op, a and b, loads the
//   registers, sets count to 0 and raises busy. While busy, each tick runs one datapath step
//   and adds 1 to count: MUL and MULHU clock the shift-and-add multiplier of M136 (acc,
//   mcand, mplier), DIVU and REMU the restoring divider of M138 (r, q; is_mul(op) tells the
//   two groups apart). The tick that brings count to 32 clears busy, raises done and latches
//   out(..) into result: acc's low or high half (acc & 0xFFFF_FFFF, acc >> 32), q, or r.
//   done and result then hold until the next start. run(inps) is the state after the inputs
//   inps, one per clock, from the reset state init().
//   (1) unit_correct: every reachable state is busy only while count < 32, and when done its
//   result is m_spec(op, a, b). (2) output_stable: a done unit whose start input is low keeps
//   its whole state. You write the inductive invariant inv; the MILESTONEs are one busy tick
//   per op group, the step lemma, and the induction over run.
//
// GUIDE
//   Entries R1–R5 and worked combinations W1–W2, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   inv and the two theorems below have a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
pub enum Op {
    Mul,
    Mulhu,
    Divu,
    Remu,
}

pub struct Inp {
    pub start: bool,
    pub op: Op,
    pub a: u32,
    pub b: u32,
}

pub struct Unit {
    pub busy: bool,
    pub done: bool,
    pub op: Op,
    pub a: u32,
    pub b: u32,
    pub count: nat,
    pub acc: u64,
    pub mcand: u64,
    pub mplier: u32,
    pub r: u64,
    pub q: u32,
    pub result: u32,
}

spec fn wrap(x: int) -> u32 {
    (x % 0x1_0000_0000) as u32
}

spec fn m_spec(op: Op, a: u32, b: u32) -> u32 {
    match op {
        Op::Mul => wrap(a * b),
        Op::Mulhu => ((a * b) / 0x1_0000_0000) as u32,
        Op::Divu => if b == 0 { 0xFFFF_FFFF } else { a / b },
        Op::Remu => if b == 0 { a } else { a % b },
    }
}

spec fn is_mul(op: Op) -> bool {
    op is Mul || op is Mulhu
}

spec fn bit(x: u32, k: u64) -> u64 {
    ((x as u64) >> k) & 1u64
}

spec fn step(s: Unit) -> Unit {
    if is_mul(s.op) {
        Unit {
            acc: if s.mplier & 1u32 == 1u32 { (s.acc + s.mcand) as u64 } else { s.acc },
            mcand: s.mcand << 1u64,
            mplier: s.mplier >> 1u32,
            count: s.count + 1,
            ..s
        }
    } else {
        let r1 = (2 * s.r + bit(s.a, (31 - s.count) as u64)) as u64;
        if r1 >= s.b {
            Unit { r: (r1 - s.b) as u64, q: (2 * s.q + 1) as u32, count: s.count + 1, ..s }
        } else {
            Unit { r: r1, q: (2 * s.q) as u32, count: s.count + 1, ..s }
        }
    }
}

spec fn out(s: Unit) -> u32 {
    match s.op {
        Op::Mul => (s.acc & 0xFFFF_FFFFu64) as u32,
        Op::Mulhu => (s.acc >> 32u64) as u32,
        Op::Divu => s.q,
        Op::Remu => s.r as u32,
    }
}

spec fn tick(s: Unit, inp: Inp) -> Unit {
    if s.busy {
        let t = step(s);
        if t.count == 32 { Unit { busy: false, done: true, result: out(t), ..t } } else { t }
    } else if inp.start {
        Unit {
            busy: true,
            done: false,
            op: inp.op,
            a: inp.a,
            b: inp.b,
            count: 0,
            acc: 0,
            mcand: inp.a as u64,
            mplier: inp.b,
            r: 0,
            q: 0,
            ..s
        }
    } else {
        s
    }
}

spec fn init() -> Unit {
    Unit {
        busy: false,
        done: false,
        op: Op::Mul,
        a: 0,
        b: 0,
        count: 0,
        acc: 0,
        mcand: 0,
        mplier: 0,
        r: 0,
        q: 0,
        result: 0,
    }
}

spec fn run(inps: Seq<Inp>) -> Unit
    decreases inps.len(),
{
    if inps.len() == 0 { init() } else { tick(run(inps.drop_last()), inps.last()) }
}
// END SPEC

/* SKELETON · inv
  The inductive invariant: the milestones below and both theorems must verify with it. One
  `&&&` conjunct (or a helper spec fn) per role. The datapath roles restate M136's and M138's
  invariants with k = s.count cycles done (a nat: cast it, `s.count as u64` or `s.count as
  u32`, where a shift amount needs a word):
    control         while busy the unit is not done, and the counter is below 32           R1
    multiply group  while busy with is_mul(s.op): mcand is `s.a as u64` shifted left k
                    places, mplier is s.b shifted right k places, and acc plus what is
                    still to add, mcand * mplier, is s.a * s.b                              R1
    divide group    while busy with !is_mul(s.op): q * b + r is the word formed by the k
                    top bits of a read so far, `(s.a as u64) >> (32 - s.count) as u64`; q
                    is below `vstd::arithmetic::power2::pow2(s.count)` (so the casts
                    `as u32` in step are exact); r < b when b != 0; and when b == 0 every
                    quotient bit so far is 1, so q + 1 is that power of two (a fact about
                    q, not r)                                                               R1
    latched output  when done, result is m_spec of the latched op, a and b                 R1
  Neither datapath conjunct is about an idle or done unit: guard both with busy.
  Checkpoints (measured on the solution, each part dropped alone). Without "not done while
  busy": "postcondition not satisfied" on output_stable's ensures. Without "count < 32 while
  busy": "precondition not satisfied" at the one-cycle lemma calls in mul_path and div_path,
  and "postcondition not satisfied" on unit_correct's first clause and on div_path's
  inv(tick(s, inp)). Without the multiply (or the divide) conjunct: "precondition not
  satisfied" at the one-cycle lemma call in mul_path (or div_path). Without the latched
  output: "postcondition not satisfied" on unit_correct's second clause. Without the b == 0
  quotient fact, or with a remainder fact in its place: "postcondition not satisfied" on
  div_path's inv(tick(s, inp)), the latched output part marked ✘. The stub's `true`
  with everything else filled in: both one-cycle lemma calls fail, and so do both theorems:
  `true` is inductive but says nothing.
*/
spec fn inv(s: Unit) -> bool {
    &&& s.busy ==> !s.done && s.count < 32
    &&& s.busy && is_mul(s.op) ==> mul_regs(s)
    &&& s.busy && !is_mul(s.op) ==> div_regs(s)
    &&& s.done ==> s.result == m_spec(s.op, s.a, s.b)
}

// M136's registers after s.count cycles.
spec fn mul_regs(s: Unit) -> bool {
    &&& s.mcand == (s.a as u64) << (s.count as u64)
    &&& s.mplier == s.b >> (s.count as u32)
    &&& s.acc + s.mcand * s.mplier == s.a * s.b
}

// M138's registers after s.count cycles: the bits of a read so far, divided by b.
spec fn div_regs(s: Unit) -> bool {
    &&& s.q * s.b + s.r == (s.a as u64) >> (32 - s.count) as u64
    &&& s.q < vstd::arithmetic::power2::pow2(s.count)
    &&& s.b != 0 ==> s.r < s.b
    &&& s.b == 0 ==> s.q + 1 == vstd::arithmetic::power2::pow2(s.count)
}

// One multiplier cycle, registers only (M136's cycle_step, with the count a nat).
proof fn mul_step(s: Unit)
    requires
        mul_regs(s),
        s.count < 32,
        is_mul(s.op),
    ensures
        mul_regs(step(s)),
{
    let (a, b, mc, mp) = (s.a, s.b, s.mcand, s.mplier);
    let i = s.count as u64;
    let h = mp >> 1u32;
    assert(mc << 1u64 == 2 * mc && mc << 1u64 == (a as u64) << ((i + 1) as u64)) by (bit_vector)
        requires mc == (a as u64) << i, i < 32;
    assert(h == b >> ((i + 1) as u32)) by (bit_vector)
        requires mp == b >> (i as u32), h == mp >> 1u32, i < 32;
    assert(mp & 1u32 == 1u32 ==> mp == 2 * h + 1) by (bit_vector) requires h == mp >> 1u32;
    assert(mp & 1u32 != 1u32 ==> mp == 2 * h) by (bit_vector) requires h == mp >> 1u32;
    assert(a * b <= u64::MAX) by (nonlinear_arith);
    if mp & 1u32 == 1u32 {
        assert(mc * mp == mc + (2 * mc) * h) by (nonlinear_arith) requires mp == 2 * h + 1;
    } else {
        assert(mc * mp == (2 * mc) * h) by (nonlinear_arith) requires mp == 2 * h;
    }
}

// One divider cycle, registers only (M138's step, at the count).
proof fn div_step(s: Unit)
    requires
        div_regs(s),
        s.count < 32,
        !is_mul(s.op),
    ensures
        div_regs(step(s)),
{
    let x = s.a as u64;
    let a = (31 - s.count) as u64;
    let b = (32 - s.count) as u64;
    assert(x >> a == 2 * (x >> b) + ((x >> a) & 1u64) && (x >> a) & 1u64 <= 1) by (bit_vector)
        requires
            b == a + 1,
            a < 32,
    ;
    vstd::arithmetic::power2::lemma2_to64();
    assert((2 * s.q + 1) * s.b == 2 * (s.q * s.b) + s.b) by (nonlinear_arith);
    assert((2 * s.q) * s.b == 2 * (s.q * s.b)) by (nonlinear_arith);
}

// MILESTONE (optional: change or delete)
// One busy tick of MUL or MULHU keeps inv, including the tick that latches the result.
proof fn mul_path(s: Unit, inp: Inp)
    requires
        inv(s),
        s.busy,
        is_mul(s.op),
    ensures
        inv(tick(s, inp)),
{
    mul_step(s);
    let t = step(s);
    if t.count == 32 {
        let (acc, b) = (t.acc, t.b);
        assert(b >> 32u32 == 0u32) by (bit_vector);
        // WHY: mplier == 0 is derived here, and the ordinary solver does not multiply it out.
        assert(t.mcand * t.mplier == 0) by (nonlinear_arith) requires t.mplier == 0;
        assert(acc & 0xFFFF_FFFFu64 == acc % 0x1_0000_0000 && acc >> 32u64 == acc / 0x1_0000_0000) by (bit_vector);
    }
}

// MILESTONE (optional: change or delete)
// One busy tick of DIVU or REMU keeps inv, including b == 0 and the tick that latches.
proof fn div_path(s: Unit, inp: Inp)
    requires
        inv(s),
        s.busy,
        !is_mul(s.op),
    ensures
        inv(tick(s, inp)),
{
    div_step(s);
    let t = step(s);
    if t.count == 32 {
        let a = t.a;
        // WHY: outside bit_vector a shift means nothing, not even a shift by 0.
        assert((a as u64) >> 0u64 == a as u64) by (bit_vector);
        vstd::arithmetic::power2::lemma2_to64();
        if t.b != 0 {
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(t.a as int, t.b as int, t.q as int, t.r as int);
        }
    }
}

// MILESTONE (optional: change or delete)
// The step lemma: every tick keeps inv.
proof fn step_inv(s: Unit, inp: Inp)
    requires
        inv(s),
    ensures
        inv(tick(s, inp)),
{
    if s.busy {
        if is_mul(s.op) {
            mul_path(s, inp);
        } else {
            div_path(s, inp);
        }
    } else if inp.start {
        let (a, b) = (inp.a, inp.b);
        // WHY: the freshly loaded registers are the datapath at count 0.
        assert((a as u64) << 0u64 == a as u64 && b >> 0u32 == b) by (bit_vector);
        assert((a as u64) >> 32u64 == 0) by (bit_vector);
        // WHY: q < pow2(0) and, for b == 0, q + 1 == pow2(0) need pow2(0) as a literal.
        vstd::arithmetic::power2::lemma2_to64();
    }
}

// MILESTONE (optional: change or delete)
// The induction over the inputs: every reachable state satisfies inv.
proof fn run_inv(inps: Seq<Inp>)
    ensures
        inv(run(inps)),
    decreases inps.len(),
{
    if inps.len() > 0 {
        run_inv(inps.drop_last());
        step_inv(run(inps.drop_last()), inps.last());
    }
}

/* SKELETON · unit_correct
  Prove the milestones in this order; each is one obligation of inv.
  1. mul_path. First a one-cycle lemma (M136's cycle_step, restated for Unit with the count
     a nat): from the multiply conjunct and s.count < 32, the conjunct holds for step(s). Name
     the registers with lets (bit_vector takes no struct field, M134 Traps), with h for
     `mplier >> 1u32`. bit_vector gives: `mcand << 1u64` is 2 * mcand and the next shape
     (restate mcand's shape and the count bound in its requires, E111); h is the next shape
     (its requires restates mplier's shape, the count bound and h's own definition, such as
     `h == mp >> 1u32` for a let mp: a let name is opaque inside bit_vector, E111); mplier is
     2 * h + 1 when its low bit is 1, else 2 * h. nonlinear_arith gives: a * b fits in a u64,
     and mcand * mplier regroups as mcand + (2 * mcand) * h when the low bit is 1, and as
     (2 * mcand) * h when it is 0. Each regrouping's requires is one branch's shape of
     mplier, so put each inside its branch of an `if` on the low bit.
     When that cycle brings the count to 32, result is latched. With t = step(s):
       t.mplier is `t.b >> 32u32`, which bit_vector shows is 0
       the product still to add then has a factor 0, which the ordinary solver does not
         multiply out                                                                     R2
       so t.acc is t.a * t.b; read its halves with two bit_vector bridges, the mask to
         `% 0x1_0000_0000` and the shift to `/ 0x1_0000_0000`                          R3, W1
  2. div_path. First a one-cycle lemma (M138's step, at the count): one bit_vector fact on
     u64 names for `s.a as u64`, `(31 - s.count) as u64` and `(32 - s.count) as u64` (the
     prefix grows by the next bit, and that bit is 0 or 1); the powers of two as literals,
     `vstd::arithmetic::power2::lemma2_to64()` (it gives pow2(0) to pow2(32), and pow2(64),
     as literals). That covers q's bound one cycle later with no pow2 unfolding lemma: vstd's
     pow2 never unfolds by itself, but s.count < 32 leaves s.count and s.count + 1 inside the
     literal range, and the solver matches pow2 at each against those equations, value by
     value. Then the two products the branches create, (2 * q + 1) * b and (2 * q) * b,
     multiplied out by nonlinear_arith. At 32: a shift by 0 (bit_vector), the powers of two again (M138 R1), and, when b != 0, the
     converse of the division theorem (M138 R6),
     `vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(x, d, q, r)`, which turns
     x == q * d + r and r < d into q == x / d and r == x % d. The b == 0 case needs nothing
     more.
  3. step_inv: branch as tick does. Busy: call the path lemma of the op's group, one per
     branch. Not busy and start: the loaded registers are the datapath at count 0, with lets
     for inp.a and inp.b. Three facts:
       (i)   a shift by 0 (bit_vector): mcand and mplier have their count-0 shapes
       (ii)  `a as u64` shifted right by 32 is 0 (bit_vector): the divider's empty prefix
       (iii) the powers of two (lemma2_to64): q's bound, and q + 1 == pow2(0) for b == 0
     The loaded q is the literal 0, and q * b needs no R2 step here. Otherwise the state
     does not change.                                                                     R4
  4. run_inv: induction on inps.len(), peeling the LAST input as run does.                 R5
  5. unit_correct: run_inv at inps; inv gives both clauses.                                 W2
  Checkpoints (measured on the solution). In the multiply one-cycle lemma: without h's
  definition in the requires of h's next-shape fact, "bitvector assertion not satisfied";
  with both regroupings outside the `if`, "requires not satisfied" on both. In the divide
  one-cycle lemma: without lemma2_to64, "postcondition not satisfied", ✘ on all three parts
  that mention q. In mul_path: without the shift-by-32 fact, "requires not satisfied" on the
  zero factor's `requires`; without the zero factor, or
  without either half's bridge, "postcondition not satisfied" on inv(tick(s, inp)); without
  the one-cycle lemma call, both. In div_path: without the powers of two or the converse,
  "postcondition not satisfied" on inv(tick(s, inp)); without the step lemma call or the
  shift-by-0 fact, that and "precondition not satisfied" at the converse call. In step_inv:
  without a path lemma call, or without any one of the start branch's facts, "postcondition
  not satisfied" on inv(tick(s, inp)): ✘ on the multiply conjunct without (i), on the divide
  conjunct without (ii) or (iii). In run_inv: without the recursive call,
  "precondition not satisfied" at the step_inv call; without the step_inv call,
  "postcondition not satisfied" on inv(run(inps)). Without the run_inv call here:
  "postcondition not satisfied" on both clauses. Try a checkpoint on a copy of this file:
  `tools/check-file <copy>` verifies it as it stands.
*/
// BEGIN SPEC
proof fn unit_correct(inps: Seq<Inp>)
    ensures
        run(inps).busy ==> run(inps).count < 32,
        run(inps).done ==> run(inps).result == m_spec(run(inps).op, run(inps).a, run(inps).b),
// END SPEC
{
    run_inv(inps);
}

/* SKELETON · output_stable
  1. run_inv at inps; then inv's control conjunct says a done unit is not busy, and tick
     with start low returns the state itself.                                               W2
  Checkpoint. Without the run_inv call: "postcondition not satisfied" on the ensures.
*/
// BEGIN SPEC
proof fn output_stable(inps: Seq<Inp>, inp: Inp)
    requires
        run(inps).done,
        !inp.start,
    ensures
        tick(run(inps), inp) == run(inps),
// END SPEC
{
    run_inv(inps);
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Write inv with one conjunct per role (R1): control, a datapath invariant per op group, and
    the latched result. Then prove one tick per op group, combine them in the step lemma (R4)
    and induct over the inputs (R5); both theorems are one call each (W2).
H2. The datapath conjuncts are M136's regs and M138's inv with i replaced by s.count, each
    guarded by `s.busy && is_mul(s.op)` or `s.busy && !is_mul(s.op)`; the control conjunct is
    `s.busy ==> !s.done && s.count < 32`. Write the one-cycle lemmas mul_step and div_step
    that the SKELETON describes. At the latching tick: b >> 32u32 is 0, so mcand * mplier is
    0 (R2, nonlinear_arith), so acc is a * b, and its halves are a mask and a shift (R3, W1).
    The start branch needs the shapes at count 0: shifts by 0 and by 32, and lemma2_to64.
H3. spec fn inv(s: Unit) -> bool {
        &&& s.busy ==> !s.done && s.count < 32
        &&& s.busy && is_mul(s.op) ==> mul_regs(s)
        &&& s.busy && !is_mul(s.op) ==> div_regs(s)
        &&& s.done ==> s.result == m_spec(s.op, s.a, s.b)
    }
    with mul_regs(s): s.mcand == (s.a as u64) << (s.count as u64), s.mplier == s.b >> (s.count as u32),
    s.acc + s.mcand * s.mplier == s.a * s.b; and div_regs(s):
    s.q * s.b + s.r == (s.a as u64) >> (32 - s.count) as u64, s.q < pow2(s.count),
    s.b != 0 ==> s.r < s.b, s.b == 0 ==> s.q + 1 == pow2(s.count) (vstd's pow2, full path).
    The one-cycle lemmas (M136's cycle_step and M138's step at s.count):
        proof fn mul_step(s: Unit)
            requires mul_regs(s), s.count < 32, is_mul(s.op),
            ensures mul_regs(step(s)),
        proof fn div_step(s: Unit)
            requires div_regs(s), s.count < 32, !is_mul(s.op),
            ensures div_regs(step(s)),
    mul_step, with lets a, b, mc, mp for s.a, s.b, s.mcand, s.mplier, i = s.count as u64 and
    h = mp >> 1u32:
        assert(mc << 1u64 == 2 * mc && mc << 1u64 == (a as u64) << ((i + 1) as u64)) by (bit_vector)
            requires mc == (a as u64) << i, i < 32;
        assert(h == b >> ((i + 1) as u32)) by (bit_vector)
            requires mp == b >> (i as u32), h == mp >> 1u32, i < 32;
    then mp is 2 * h + 1 or 2 * h by its low bit (bit_vector), and nonlinear_arith gives
    a * b <= u64::MAX and the regrouped mc * mp.
    div_step, with lets x = s.a as u64, a = (31 - s.count) as u64, b = (32 - s.count) as u64:
        assert(x >> a == 2 * (x >> b) + ((x >> a) & 1u64) && (x >> a) & 1u64 <= 1) by (bit_vector)
            requires b == a + 1, a < 32;
    then lemma2_to64 and the two products (2 * s.q + 1) * s.b and (2 * s.q) * s.b (nonlinear_arith).
    mul_path, after mul_step, with t = step(s) and lets acc, b for t.acc, t.b, when t.count == 32:
        assert(b >> 32u32 == 0u32) by (bit_vector);
        assert(t.mcand * t.mplier == 0) by (nonlinear_arith) requires t.mplier == 0;
        assert(acc & 0xFFFF_FFFFu64 == acc % 0x1_0000_0000 && acc >> 32u64 == acc / 0x1_0000_0000) by (bit_vector);
    step_inv's start branch, with lets a, b for inp.a, inp.b:
        assert((a as u64) << 0u64 == a as u64 && b >> 0u32 == b) by (bit_vector);
        assert((a as u64) >> 32u64 == 0) by (bit_vector);
        vstd::arithmetic::power2::lemma2_to64();
*/
