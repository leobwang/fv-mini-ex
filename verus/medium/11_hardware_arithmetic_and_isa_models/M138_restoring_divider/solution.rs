// M138 | Restoring divider | 15-20 min | datapath cycle/run model, inductive invariant, step lemma, bit_vector with u64 shift names, nonlinear_arith, lemma2_to64, div_mod converse
// GOAL
//   A 32-cycle restoring divider computing RV32M DIVU and REMU (RISC-V Unprivileged ISA
//   20191213, M extension; unsigned divide and remainder only). bit(x, k) is bit k of x, 0 or 1.
//   A state Div holds the dividend n and divisor d (u32, never changed), the partial remainder
//   r (u64), the quotient q (u32) and the cycle count i (nat). One cycle brings the next bit of
//   n, most significant first, into the remainder: r1 = 2 * r + bit(n, 31 - i). If r1 >= d it
//   stores r1 - d and shifts a 1 into q (q = 2 * q + 1), else it stores r1 and shifts a 0 in
//   (q = 2 * q). init(n, d) has r = q = i = 0, and run(s, k) is k cycles from s. Prove that
//   after 32 cycles q == n / d and r == n % d when d != 0, and that for d == 0 the unit gives
//   what DIVU/REMU specify for division by zero: q == 0xFFFF_FFFF (all ones) and r == n.
//
// GUIDE
//   Entries R1–R6 and worked combinations W1–W2, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The proof fn below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · divu_correct
  The proof of a clocked unit: an invariant of one state, a lemma that one cycle keeps it, and
  an induction over run. Write three helpers below the theorem (any names will do).
  1. spec fn inv(s: Div) -> bool, what holds after s.i cycles. Four conjuncts:
       the division so far: s.q * s.d + s.r is the number formed by the bits of n read so
         far, the u64 word (s.n as u64) >> (32 - s.i) as u64
       a bound on q by a power of two, so cycle's casts `as u32` are exact.
         Use vstd's pow2: vstd::arithmetic::power2::pow2(s.i)                             R2
       when s.d != 0: the remainder is below the divisor
       when s.d == 0: every quotient bit so far is 1
  2. proof fn step(s: Div), requires inv(s) and s.i < 32, ensures inv(cycle(s)). The verifier
     splits cycle's `if` by itself. It needs three facts:
       one bit_vector fact: the bits read so far grow by the new bit, and that bit is 0 or 1.
         bit_vector takes no nat and no struct field (neither s.i nor s.n), so give each
         operand a u64 name: the word, `let x = s.n as u64;`, and the two shift amounts,
         `let a = (31 - s.i) as u64;` and `let b = (32 - s.i) as u64;`. Relate a and b
         in the assert's requires                                                         R4
       the powers of two as literals                                                      R1
       the two products the branches create (q doubled, plus 1 or not, times d), each
         multiplied out                                                                   R5
  3. proof fn run_inv(n: u32, d: u32, k: nat), requires k <= 32, ensures that
     run(init(n, d), k) still holds n and d, has i == k, and satisfies inv. Induction on k:
     the call for (k - 1) as nat, then step on run(init(n, d), (k - 1) as nat). Base: no bits
     read yet (a bit_vector fact about a shift by 32u64) and the powers of two (R1). Then
     assert the invariant once at init(n, d): the proof passes without that line, but with
     it a mistake elsewhere cannot make the base fail with every part ✔ (Traps)          R3
  4. divu_correct: run_inv at 32. At i == 32 the shift is by 0u64 (a bit_vector fact). For
     d == 0, pow2(32) as a literal (R1) gives q. For d != 0, the converse of the division
     theorem turns "q * d + r == n and r < d" into q == n / d and r == n % d             R6
  Checkpoints. Without the R4 fact in step: "postcondition not satisfied" on inv(cycle(s)).
  With it but without its requires: "bitvector assertion not satisfied". With s.n or s.i
  written inside the fact: "unsupported for bit-vector: expression conversion …", and nothing
  verifies. Without the R1 call in step, or without either R5 step: "postcondition not
  satisfied" on inv(cycle(s)). Without the bound on q in inv: the same, on the division
  conjunct. Without the step call in run_inv: "postcondition not satisfied" on
  inv(run(init(n, d), k)). Without the shift-by-32 fact, or without R1 in the base: "assertion
  failed" on the assert at init(n, d). Without R6: "postcondition not satisfied" on both
  clauses of divu_correct, but only the d != 0 parts are ✘: the d == 0 clause is reported
  along with it, with every part ✔, and R6 alone clears both. Without the shift-by-0 fact:
  "postcondition not satisfied" on the d == 0 clause and "precondition not satisfied" at the
  R6 call. Without R1 in divu_correct: "postcondition not satisfied" on the d == 0 clause.
  Try a checkpoint on a copy of this file: `tools/check-file <copy>` verifies it as it stands.
*/
// BEGIN SPEC
pub struct Div {
    pub n: u32,
    pub d: u32,
    pub r: u64,
    pub q: u32,
    pub i: nat,
}

spec fn bit(x: u32, k: u64) -> u64 {
    ((x as u64) >> k) & 1u64
}

spec fn init(n: u32, d: u32) -> Div {
    Div { n, d, r: 0, q: 0, i: 0 }
}

spec fn cycle(s: Div) -> Div {
    let r1 = (2 * s.r + bit(s.n, (31 - s.i) as u64)) as u64;
    if r1 >= s.d {
        Div { r: (r1 - s.d) as u64, q: (2 * s.q + 1) as u32, i: s.i + 1, ..s }
    } else {
        Div { r: r1, q: (2 * s.q) as u32, i: s.i + 1, ..s }
    }
}

spec fn run(s: Div, k: nat) -> Div
    decreases k,
{
    if k == 0 { s } else { cycle(run(s, (k - 1) as nat)) }
}

proof fn divu_correct(n: u32, d: u32)
    ensures
        d != 0 ==> run(init(n, d), 32).q == n / d && run(init(n, d), 32).r == (n % d) as u64,
        d == 0 ==> run(init(n, d), 32).q == 0xFFFF_FFFF && run(init(n, d), 32).r == n as u64,
// END SPEC
{
    run_inv(n, d, 32);
    let s = run(init(n, d), 32);
    // WHY: outside bit_vector a shift has no arithmetic meaning, not even a shift by 0.
    assert((n as u64) >> 0u64 == n as u64) by (bit_vector);
    vstd::arithmetic::power2::lemma2_to64();
    if d != 0 {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(n as int, d as int, s.q as int, s.r as int);
    }
}

// After s.i cycles: the bits of n read so far, most significant first, are divided by d.
spec fn inv(s: Div) -> bool {
    &&& s.q * s.d + s.r == (s.n as u64) >> (32 - s.i) as u64
    // WHY: without this bound nothing says 2 * q + 1 fits in a u32, so cycle's cast may wrap.
    &&& s.q < vstd::arithmetic::power2::pow2(s.i)
    &&& s.d != 0 ==> s.r < s.d
    &&& s.d == 0 ==> s.q + 1 == vstd::arithmetic::power2::pow2(s.i)
}

proof fn step(s: Div)
    requires inv(s), s.i < 32,
    ensures inv(cycle(s)),
{
    let x = s.n as u64;
    let a = (31 - s.i) as u64;
    let b = (32 - s.i) as u64;
    // WHY: bit_vector takes no nat and no struct field (s.i, s.n), so all three are u64 names.
    assert(x >> a == 2 * (x >> b) + ((x >> a) & 1u64) && (x >> a) & 1u64 <= 1) by (bit_vector)
        requires b == a + 1, a < 32;
    vstd::arithmetic::power2::lemma2_to64();
    assert((2 * s.q + 1) * s.d == 2 * (s.q * s.d) + s.d) by (nonlinear_arith);
    assert((2 * s.q) * s.d == 2 * (s.q * s.d)) by (nonlinear_arith);
}

proof fn run_inv(n: u32, d: u32, k: nat)
    requires k <= 32,
    ensures
        run(init(n, d), k).n == n && run(init(n, d), k).d == d && run(init(n, d), k).i == k,
        inv(run(init(n, d), k)),
    decreases k,
{
    if k == 0 {
        assert((n as u64) >> 32u64 == 0) by (bit_vector);
        vstd::arithmetic::power2::lemma2_to64();
        // WHY: not needed here, but it stops a mistake elsewhere from failing the base with
        // every part ✔ in the tree (Traps).
        assert(inv(init(n, d)));
    } else {
        run_inv(n, d, (k - 1) as nat);
        step(run(init(n, d), (k - 1) as nat));
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Prove an invariant of one state, show that one cycle keeps it (R2), and get it at cycle 32
    by induction over run (R3, W1). Then read q and r off the invariant (R6, W2).
H2. The invariant: q * d + r equals the bits of n read so far, a u64 shift by 32 - i; q is below
    2^i (R2); r < d when d != 0; q + 1 == 2^i when d == 0. In step: one bit_vector fact on u64
    shift names for "one more bit read" and "the bit is 0 or 1" (R4), lemma2_to64 (R1), and
    the two products multiplied out (R5). In the base: the shift by 32 is 0, lemma2_to64, and
    (optional, it keeps base errors readable) assert(inv(init(n, d)));
H3. spec fn inv(s: Div) -> bool {
        &&& s.q * s.d + s.r == (s.n as u64) >> (32 - s.i) as u64
        &&& s.q < vstd::arithmetic::power2::pow2(s.i)
        &&& s.d != 0 ==> s.r < s.d
        &&& s.d == 0 ==> s.q + 1 == vstd::arithmetic::power2::pow2(s.i)
    }
    In step, with let x = s.n as u64; let a = (31 - s.i) as u64; let b = (32 - s.i) as u64;
        assert(x >> a == 2 * (x >> b) + ((x >> a) & 1u64) && (x >> a) & 1u64 <= 1) by (bit_vector)
            requires b == a + 1, a < 32;
        vstd::arithmetic::power2::lemma2_to64();
        assert((2 * s.q + 1) * s.d == 2 * (s.q * s.d) + s.d) by (nonlinear_arith);
        assert((2 * s.q) * s.d == 2 * (s.q * s.d)) by (nonlinear_arith);
    divu_correct, with s = run(init(n, d), 32): run_inv(n, d, 32); the bit_vector fact
    (n as u64) >> 0u64 == n as u64; lemma2_to64(); and when d != 0,
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(n as int, d as int, s.q as int, s.r as int);
*/
