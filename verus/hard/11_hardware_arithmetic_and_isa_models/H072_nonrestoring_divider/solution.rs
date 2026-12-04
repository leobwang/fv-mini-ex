// H072 | Non-restoring divider | 40-75 min | datapath cycle/run model, signed partial remainder, invariant through a corrected value, bit_vector with u64 shift names, nonlinear_arith, lemma2_to64, div_mod converse, exec i64 loop refines run, milestones
// GOAL
//   A 32-cycle non-restoring divider computing RV32M DIVU and REMU (RISC-V Unprivileged ISA
//   20191213, M extension; unsigned divide and remainder, divisor d != 0 only). bit(x, k) is
//   bit k of x, 0 or 1. A state NrDiv holds the dividend n and divisor d (u32, never changed),
//   the partial remainder r (an int, which can be negative), the quotient q (nat) and the cycle
//   count i (nat). One cycle brings the next bit of n, most significant first, into r:
//   r1 = 2 * r + bit(n, 31 - i). A restoring divider subtracts d and adds it back when the
//   result is negative; this one never adds back: if the old r >= 0 it stores r1 - d, else
//   r1 + d. Then it shifts the sign of the new r into q: q = 2 * q + 1 if the new r >= 0, else
//   q = 2 * q. init(n, d) has r = q = i = 0, run(s, k) is k cycles from s, and corrected(s) is
//   the one fix-up after the last cycle: r + d if r < 0, else r.
//   (1) nr_correct: after 32 cycles q == n / d and corrected(..) == n % d.
//   (2) divide: an exec fn that clocks the datapath on an i64 remainder register and returns
//   the quotient and the corrected remainder as u32s, with no overflow. Its ensures names run,
//   not n / d. Returning (n / d, n % d) after calling nr_correct would pass too, but that skips
//   the hardware this problem is about: divide counts as solved only when its loop clocks the
//   datapath, and the time above assumes that loop.
//
// GUIDE
//   Entries R1–R8 and worked combinations W1–W3, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The proof fn and the fn below each have a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
pub struct NrDiv {
    pub n: u32,
    pub d: u32,
    pub r: int,
    pub q: nat,
    pub i: nat,
}

spec fn bit(x: u32, k: u64) -> u64 {
    ((x as u64) >> k) & 1u64
}

spec fn init(n: u32, d: u32) -> NrDiv {
    NrDiv { n, d, r: 0, q: 0, i: 0 }
}

spec fn cycle(s: NrDiv) -> NrDiv {
    let r1 = 2 * s.r + bit(s.n, (31 - s.i) as u64);
    let r2 = if s.r >= 0 { r1 - s.d } else { r1 + s.d };
    NrDiv { r: r2, q: 2 * s.q + if r2 >= 0 { 1nat } else { 0nat }, i: s.i + 1, ..s }
}

spec fn run(s: NrDiv, k: nat) -> NrDiv
    decreases k,
{
    if k == 0 { s } else { cycle(run(s, (k - 1) as nat)) }
}

spec fn corrected(s: NrDiv) -> int {
    if s.r < 0 { s.r + s.d } else { s.r }
}
// END SPEC

// MILESTONE (optional: change or delete)
// What holds after s.i cycles.
spec fn inv(s: NrDiv) -> bool {
    // WHY: corrected(s), not s.r: a negative r stands for r + d, and only that value follows
    // the restoring recurrence. An equation about s.r itself is not kept by a cycle.
    &&& s.q * s.d + corrected(s) == (s.n as u64) >> (32 - s.i) as u64
    &&& 0 <= corrected(s) < s.d
    &&& s.q < vstd::arithmetic::power2::pow2(s.i)
}

// MILESTONE (optional: change or delete)
// One cycle keeps the invariant.
proof fn nr_step(s: NrDiv)
    requires
        inv(s),
        s.i < 32,
    ensures
        inv(cycle(s)),
{
    let x = s.n as u64;
    let a = (31 - s.i) as u64;
    let b = (32 - s.i) as u64;
    // WHY: bit_vector takes no nat (s.i), so the shift amounts are u64 names related by requires.
    assert(x >> a == 2 * (x >> b) + ((x >> a) & 1u64) && (x >> a) & 1u64 <= 1) by (bit_vector)
        requires
            b == a + 1,
            a < 32,
    ;
    vstd::arithmetic::power2::lemma2_to64();
    assert((2 * s.q + 1) * s.d == 2 * (s.q * s.d) + s.d) by (nonlinear_arith);
    assert((2 * s.q) * s.d == 2 * (s.q * s.d)) by (nonlinear_arith);
}

// MILESTONE (optional: change or delete)
// The invariant after k cycles from init(n, d).
proof fn nr_run(n: u32, d: u32, k: nat)
    requires
        d != 0,
        k <= 32,
    ensures
        run(init(n, d), k).n == n,
        run(init(n, d), k).d == d,
        run(init(n, d), k).i == k,
        inv(run(init(n, d), k)),
    decreases k,
{
    if k == 0 {
        assert((n as u64) >> 32u64 == 0) by (bit_vector);
        vstd::arithmetic::power2::lemma2_to64();
        // WHY: q is 0 here, but q * d is a product of two terms, which the solver leaves alone.
        assert(init(n, d).q * init(n, d).d == 0);
    } else {
        nr_run(n, d, (k - 1) as nat);
        nr_step(run(init(n, d), (k - 1) as nat));
    }
}

/* SKELETON · nr_correct
  M138's proof shape, in the three MILESTONEs above: an invariant of one state (inv), a
  one-cycle lemma (nr_step) and an induction over run (nr_run). What is new: r can be negative,
  and an invariant about r itself is not kept by a cycle.
  1. inv(s), what holds after s.i cycles, is stated through the remainder a restoring divider
     would hold at that point. Which frozen fn turns r into it? Roles of the conjuncts:
       the division so far: q times d plus that remainder is the number formed by the s.i
         bits of n read so far, (s.n as u64) >> (32 - s.i) as u64
       that remainder lies in [0, d), which also puts the raw r in [-d, d)                  R4
       a bound on q in powers of two (vstd's pow2, by its full path
         vstd::arithmetic::power2::pow2), which divide needs for its u32 q
     No conjunct s.i <= 32 is needed: nr_run's ensures give i == k with k <= 32.
  2. nr_step. In both branches the new r is twice that remainder, plus the bit, minus d, so
     its sign is the restoring divider's quotient bit. The verifier splits the `if`s by itself.
     It needs three things:
       one bit_vector fact, in R2's arithmetic form: the bits read after the cycle are
         twice those read before, plus the new bit, and that bit is 0 or 1. s.i is a nat, so
         name the two shift amounts as u64 and relate them in its requires; no bound on
         s.n as u64 is needed there                                                        R2
       the powers of two as literals                                                       R1
       the two products the new quotient creates (q doubled, plus one or not, times d),
         regrouped                                                                         R3
  3. nr_run: induction on k (the call at (k - 1) as nat, then nr_step on that state). It must
     also say that run(init(n, d), k) keeps n and d and has i == k. Base: no bits read yet (a
     bit_vector fact about a shift by 32), R1 for q < pow2(0), and the product q * d at
     init(n, d): q is 0 there, but the solver does not multiply it out (W2's base)  R5 R1 R3
  4. nr_correct: nr_run at 32. A shift by 0 needs bit_vector too. Then the division theorem's
     converse, with the corrected remainder in the remainder's place                        R6
  Checkpoints. With s.r in inv where the corrected value belongs: "postcondition not satisfied"
  on nr_step's ensures, with the division conjunct ✘. Without the bit_vector fact in nr_step:
  "postcondition not satisfied" on its ensures. With that fact but no requires: "bitvector
  assertion not satisfied". Without R1 in nr_step: "postcondition not satisfied", with the pow2
  conjunct ✘. Without one R3 regrouping: the same, with the division conjunct ✘. Without R1 in
  nr_run's base: "postcondition not satisfied" on nr_run's inv clause, with the pow2 conjunct
  ✘. Without the zero product at init(n, d): the same clause, with every part ✔ in the tree.
  Without the shift-by-0 fact in nr_correct: "precondition not satisfied" at the converse call.
  Without the converse: "postcondition not satisfied" on both clauses. Try a checkpoint on a
  copy of this file: `tools/check-file <copy>` verifies it as it stands.
*/
// BEGIN SPEC
proof fn nr_correct(n: u32, d: u32)
    requires
        d != 0,
    ensures
        run(init(n, d), 32).q == n / d,
        corrected(run(init(n, d), 32)) == n % d,
// END SPEC
{
    nr_run(n, d, 32);
    let s = run(init(n, d), 32);
    // WHY: outside bit_vector a shift has no arithmetic meaning, not even a shift by 0.
    assert((n as u64) >> 0u64 == n as u64) by (bit_vector);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(n as int, d as int, s.q as int, corrected(s));
}

/* SKELETON · divide
  1. Registers r: i64, q: u32 and i: u32, with init's values, and a loop `while i < 32`.
  2. Invariant: the registers are the datapath after i cycles, field by field (the exec r is an
     i64 and the spec's r an int: Verus compares them as integers), with i <= 32 and d != 0
     restated (inside a loop the requires are not known). Measure: decreases 32 - i.       R7
  3. Body: a proof block first. nr_run at i gives inv there: the raw r lies in [-d, d) (R4)
     for the i64 arithmetic, and q < 2^i (R1) for 2 * q + 1. Then one cycle in exec code,
     the same operations as cycle. Take the bit in u32, ((n >> (31 - i)) & 1) as i64: Verus
     already equates it with bit(n, (31 - i) as u64), and a u32 always fits an i64.         R8
  4. After the loop, nr_run at 32 once more: the corrected remainder lies in [0, d), so its
     cast `as u32` keeps its value. Return q and the corrected remainder.                    R8
  Checkpoints. Without the nr_run call in the loop: "possible arithmetic underflow/overflow" on
  2 * r and on 2 * q. Without R1 there: the same on 2 * q, in both branches.
  Without d != 0 in the invariant: "precondition not satisfied" at the nr_run call. Without the
  invariant on r: "invariant not satisfied at end of loop body" on the invariant on q, the
  overflow on 2 * r, and "postcondition not satisfied" on the remainder clause. Without the call
  after the loop: "postcondition not satisfied" on the remainder clause, with the note "value
  may be out of range of the target type" at both casts. With the bit taken in u64 (the spec's
  form) and cast to i64: "possible arithmetic underflow/overflow" on 2 * r + b and on the next
  line, with that note at the cast: the cast's value is unknown without a bound.
*/
// BEGIN SPEC
fn divide(n: u32, d: u32) -> (res: (u32, u32))
    requires
        d != 0,
    ensures
        res.0 == run(init(n, d), 32).q,
        res.1 == corrected(run(init(n, d), 32)),
// END SPEC
{
    let mut r: i64 = 0;
    let mut q: u32 = 0;
    let mut i: u32 = 0;
    while i < 32
        invariant
            d != 0,
            i <= 32,
            r == run(init(n, d), i as nat).r,
            q == run(init(n, d), i as nat).q,
        decreases 32 - i,
    {
        proof {
            // WHY: the invariant says only that r and q are the datapath's; inv at i bounds them.
            nr_run(n, d, i as nat);
            vstd::arithmetic::power2::lemma2_to64();
        }
        let b = ((n >> (31 - i)) & 1) as i64;
        let r1 = 2 * r + b;
        let r2 = if r >= 0 { r1 - d as i64 } else { r1 + d as i64 };
        q = if r2 >= 0 { 2 * q + 1 } else { 2 * q };
        r = r2;
        i = i + 1;
    }
    proof {
        nr_run(n, d, 32);
    }
    if r < 0 {
        (q, (r + d as i64) as u32)
    } else {
        (q, r as u32)
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Reuse M138's proof shape: the invariant, a one-cycle lemma, an induction over run (W1, W2),
    then read q and the remainder off with the converse (W3). The difference: state the
    invariant through corrected(s), the value a negative r stands for (R4), not through s.r.
    divide follows the datapath field by field (R7) and gets its bounds from nr_run (R8).
H2. inv: q * d + corrected(s) is the bits of n read so far (a u64 shift by 32 - s.i);
    0 <= corrected(s) < d; q < pow2(s.i). nr_step: one bit_vector fact on u64 shift names (R2),
    lemma2_to64 (R1), and the two products (2 * q + 1) * d and (2 * q) * d regrouped (R3). nr_run:
    the induction of W2, with the shift by 32, lemma2_to64 and
    assert(init(n, d).q * init(n, d).d == 0) in the base. divide: invariant d != 0, i <= 32, r and q equal run's at i; in the
    body, nr_run(n, d, i as nat) and lemma2_to64; after the loop, nr_run(n, d, 32).
H3. spec fn inv(s: NrDiv) -> bool {
        &&& s.q * s.d + corrected(s) == (s.n as u64) >> (32 - s.i) as u64
        &&& 0 <= corrected(s) < s.d
        &&& s.q < vstd::arithmetic::power2::pow2(s.i)
    }
    nr_step, with x = s.n as u64, a = (31 - s.i) as u64, b = (32 - s.i) as u64:
        assert(x >> a == 2 * (x >> b) + ((x >> a) & 1u64) && (x >> a) & 1u64 <= 1) by (bit_vector)
            requires b == a + 1, a < 32;
        vstd::arithmetic::power2::lemma2_to64();
        assert((2 * s.q + 1) * s.d == 2 * (s.q * s.d) + s.d) by (nonlinear_arith);
        assert((2 * s.q) * s.d == 2 * (s.q * s.d)) by (nonlinear_arith);
    nr_correct: nr_run(n, d, 32), assert((n as u64) >> 0u64 == n as u64) by (bit_vector), then
        lemma_fundamental_div_mod_converse(n as int, d as int, s.q as int, corrected(s)).
    divide: invariant d != 0, i <= 32, r == run(init(n, d), i as nat).r,
        q == run(init(n, d), i as nat).q; body: let b = ((n >> (31 - i)) & 1) as i64; then
        r1 = 2 * r + b, r2 = r1 - d or r1 + d by the sign of r, q = 2 * q + 1 or 2 * q by the
        sign of r2.
*/
