// H073 | Digit-by-digit square-root unit | 40-75 min | datapath cycle/run model, nonlinear invariant (a square), bit_vector two-bit digit across u32/u64 shift names, shift-or append under a range bound, bound from a square by nonlinear_arith, exec registers refine run, narrowing result cast, milestones
// GOAL
//   A 16-cycle radix-2 digit-by-digit square-root unit (the restoring integer square root of
//   hardware sqrt units) for a u32 input n. Radix-2 means one bit of the root per cycle; each
//   cycle consumes two bits of n. This is a generic datapath recurrence, not an ISA
//   instruction: the common ISAs have no integer square-root instruction. A state Sqrt holds
//   n (never changed), the partial root `root` and the partial remainder `rem` (u32), and the
//   cycle count i (nat). One cycle reads the next two-bit digit of n, most significant first,
//   dg = (n >> (30 - 2 * i)) & 3, and appends it to the remainder: r1 = (rem << 2) | dg,
//   which is 4 * rem + dg while rem < 2^30. It compares r1 with the trial value
//   trial = (root << 2) | 1, which is 4 * root + 1 while root < 2^30: if r1 >= trial it
//   stores r1 - trial and shifts a 1 into the root (root = 2 * root + 1), else it keeps r1 and
//   shifts a 0 in (root = 2 * root). init(n) has root = rem = i = 0, and run(s, k) is k cycles
//   from s.
//   (1) isqrt_correct: after 16 cycles the root is the integer square root of n,
//       root * root <= n < (root + 1) * (root + 1).
//   (2) isqrt: an exec fn that clocks the datapath on u32 registers and returns the root as a
//       u16, with no overflow. Its ensures names run, not a square root.
//
// GUIDE
//   Entries R1–R6 and worked combinations W1–W2, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The proof fn and the fn below each have a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
pub struct Sqrt {
    pub n: u32,
    pub root: u32,
    pub rem: u32,
    pub i: nat,
}

spec fn init(n: u32) -> Sqrt {
    Sqrt { n, root: 0, rem: 0, i: 0 }
}

spec fn cycle(s: Sqrt) -> Sqrt {
    let r1 = (s.rem << 2u32) | ((s.n >> (30 - 2 * s.i) as u32) & 3u32);
    let trial = (s.root << 2u32) | 1u32;
    if r1 >= trial {
        Sqrt { rem: (r1 - trial) as u32, root: (2 * s.root + 1) as u32, i: s.i + 1, ..s }
    } else {
        Sqrt { rem: r1, root: (2 * s.root) as u32, i: s.i + 1, ..s }
    }
}

spec fn run(s: Sqrt, k: nat) -> Sqrt
    decreases k,
{
    if k == 0 { s } else { cycle(run(s, (k - 1) as nat)) }
}
// END SPEC

// The digits of n read after i cycles: the number formed by the top 2 * i bits of n. A u64
// shift, so that i = 0 is a legal shift by 32.
spec fn top(n: u32, i: nat) -> u64 {
    (n as u64) >> (32 - 2 * i) as u64
}

// MILESTONE (optional: change or delete; sqrt_step and inv_run use inv)
// What holds after s.i cycles.
spec fn inv(s: Sqrt) -> bool {
    &&& s.i <= 16
    &&& s.root * s.root + s.rem == top(s.n, s.i)
    &&& s.rem <= 2 * s.root
    // WHY: without a bound nothing says (rem << 2) and 2 * root + 1 keep their value.
    &&& s.root < 0x10000
}

// MILESTONE (optional: change or delete)
// One more cycle reads one more digit.
proof fn top_step(n: u32, i: nat)
    requires
        i < 16,
    ensures
        top(n, i + 1) == 4 * top(n, i) + ((n >> (30 - 2 * i) as u32) & 3u32),
        top(n, i + 1) <= 0xFFFF_FFFF,
{
    let x = n as u64;
    let a = (30 - 2 * i) as u32;
    let b = (32 - 2 * i) as u64;
    let c = (30 - 2 * i) as u64;
    // WHY: bit_vector takes no nat, and the digit is a u32 shift while top is a u64 one:
    // the widened n and three shift names, all related (casts included) in the requires.
    assert(x >> c == 4 * (x >> b) + ((n >> a) & 3u32) as u64 && x >> c <= 0xFFFF_FFFFu64) by (bit_vector)
        requires
            x == n as u64,
            b == c + 2,
            c == a as u64,
            a <= 30,
    ;
}

// MILESTONE (optional: change or delete)
// One cycle keeps the invariant.
proof fn sqrt_step(s: Sqrt)
    requires
        inv(s),
        s.i < 16,
    ensures
        inv(cycle(s)),
{
    let (n, q, r, i) = (s.n, s.root, s.rem, s.i);
    let a = (30 - 2 * i) as u32;
    let dg = (n >> a) & 3u32;
    top_step(n, i);
    // WHY: a shift-or is a sum only while no bit falls off the top: the bound goes in requires.
    assert((r << 2u32) | dg == 4 * r + dg && dg <= 3) by (bit_vector)
        requires
            r < 0x4000_0000,
            dg == (n >> a) & 3u32,
    ;
    assert((q << 2u32) | 1u32 == 4 * q + 1) by (bit_vector)
        requires
            q < 0x4000_0000,
    ;
    assert((2 * q + 1) * (2 * q + 1) == 4 * (q * q) + 4 * q + 1) by (nonlinear_arith);
    assert((2 * q) * (2 * q) == 4 * (q * q)) by (nonlinear_arith);
    let q2 = cycle(s).root;
    // WHY: the new root's bound comes from its square, which is at most top, a u32 value.
    assert(q2 < 0x10000) by (nonlinear_arith)
        requires
            q2 * q2 <= 0xFFFF_FFFF,
    ;
}

// MILESTONE (optional: change or delete)
// The invariant after k cycles from init(n).
proof fn inv_run(n: u32, k: nat)
    requires
        k <= 16,
    ensures
        run(init(n), k).n == n,
        run(init(n), k).i == k,
        inv(run(init(n), k)),
    decreases k,
{
    if k == 0 {
        assert((n as u64) >> 32u64 == 0) by (bit_vector);
    } else {
        inv_run(n, (k - 1) as nat);
        sqrt_step(run(init(n), (k - 1) as nat));
    }
}

// MILESTONE (optional: change or delete)
// A root with a remainder of at most twice it is the integer square root.
proof fn sqrt_final(q: int, r: int, n: int)
    requires
        q >= 0,
        0 <= r <= 2 * q,
        q * q + r == n,
    ensures
        q * q <= n,
        n < (q + 1) * (q + 1),
{
    assert((q + 1) * (q + 1) == q * q + 2 * q + 1) by (nonlinear_arith);
}

/* SKELETON · isqrt_correct
  M138's proof shape, in the MILESTONEs above: an invariant of one state (inv), a one-cycle
  lemma (sqrt_step), an induction over run (inv_run). What is new: the invariant is a square, a
  digit is two bits wide, and the registers' bounds come from that square.
  1. inv(s), what holds after s.i cycles, in terms of top(s.n, s.i), the digits read so far
     (given above). Roles of the conjuncts:
       the cycle count is at most 16
       the square so far: root squared plus rem is the digits read so far
       rem is at most twice root, so root is the largest number whose square fits
       a bound on root, which keeps cycle's shift-ors and casts exact
  2. top_step: the digits read grow by the new digit, and stay below 2^32. One bit_vector fact.
     i is a nat, which bit_vector rejects, and the digit is a u32 shift while top is a u64
     one: name the widened n and the three shift amounts, and relate them all, casts
     included, in its requires                                                             R1
  3. sqrt_step. The verifier splits cycle's `if` by itself. It needs:
       top_step at s.i
       the digit appended to rem by a shift-or is 4 * rem plus the digit, and the digit is at
         most 3; the trial value built from root the same way. Two bit_vector facts, each
         with a range bound in its requires                                                 R2
       the square of the new root, multiplied out, for each branch                           R3
       the new root's bound from its square, which is at most top(s.n, s.i + 1)              R4
  4. inv_run: induction on k (the call at (k - 1) as nat, then sqrt_step on that state); it
     also says that run(init(n), k) keeps n and has i == k. Base: no digits read yet, a
     bit_vector fact about a shift by 32u64.
  5. sqrt_final, on plain ints: (q + 1) * (q + 1) multiplied out                              R3
  6. isqrt_correct: inv_run at 16; top(n, 16) is n, a shift by 0u64 (bit_vector); then
     sqrt_final on the root and the remainder.
  Checkpoints. Without the top_step call, without either R2 fact, or without either R3 step
  in sqrt_step: "postcondition not satisfied" on inv(cycle(s)), and "requires not satisfied"
  on the R4 step's requires. With an R2 fact but no requires: "bitvector assertion not
  satisfied". Without the R4 step: "postcondition not satisfied" on inv(cycle(s)), with only
  the bound conjunct ✘. Without the shift-by-32 fact, or without the sqrt_step call in
  inv_run: "postcondition not satisfied" on inv(run(init(n), k)). Without the shift-by-0 fact:
  "precondition not satisfied" at the sqrt_final call. Without that call: "postcondition not
  satisfied" on the second clause of isqrt_correct only. Try a checkpoint on a copy of this
  file: `tools/check-file <copy>` verifies it as it stands.
*/
// BEGIN SPEC
proof fn isqrt_correct(n: u32)
    ensures
        run(init(n), 16).root * run(init(n), 16).root <= n,
        n < (run(init(n), 16).root + 1) * (run(init(n), 16).root + 1),
// END SPEC
{
    inv_run(n, 16);
    let s = run(init(n), 16);
    // WHY: outside bit_vector a shift has no arithmetic meaning, not even a shift by 0.
    assert((n as u64) >> 0u64 == n as u64) by (bit_vector);
    sqrt_final(s.root as int, s.rem as int, n as int);
}

/* SKELETON · isqrt
  1. Registers root, rem and i, all u32, with init's values, and a loop `while i < 16`.
  2. Invariant: the registers are the datapath after i cycles, one clause per register that
     cycle reads (root and rem), each against run(init(n), i as nat), and i <= 16.
     Measure: decreases 16 - i.                                                              R5
  3. Body: a proof block first. inv_run at i as nat gives inv there, and its bound on root
     keeps 2 * root + 1 in range. Then one cycle in exec code, the same operations as cycle
     (30 - 2 * i cannot underflow while i < 16).                                              R6
  4. After the loop, inv_run at 16 once more: the bound on root makes `root as u16` exact.    R6
  Checkpoints. Without the proof block in the loop: "possible arithmetic underflow/overflow"
  on 2 * root, in both branches. Without the rem clause: "invariant not satisfied at end of
  loop body" on the root clause. Without the call after the loop: "postcondition not
  satisfied", with "recommendation not met: value may be out of range of the target type" on
  the cast.
*/
// BEGIN SPEC
fn isqrt(n: u32) -> (r: u16)
    ensures
        r as u32 == run(init(n), 16).root,
// END SPEC
{
    let mut root: u32 = 0;
    let mut rem: u32 = 0;
    let mut i: u32 = 0;
    while i < 16
        invariant
            i <= 16,
            root == run(init(n), i as nat).root,
            // WHY: cycle reads rem too; without this clause the root clause is not kept.
            rem == run(init(n), i as nat).rem,
        decreases 16 - i,
    {
        proof {
            inv_run(n, i as nat);
        }
        let r1 = (rem << 2u32) | ((n >> (30 - 2 * i)) & 3u32);
        let trial = (root << 2u32) | 1u32;
        if r1 >= trial {
            rem = r1 - trial;
            root = 2 * root + 1;
        } else {
            rem = r1;
            root = 2 * root;
        }
        i = i + 1;
    }
    proof {
        inv_run(n, 16);
    }
    root as u16
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Prove an invariant of one state, show that one cycle keeps it, and get it at cycle 16 by
    induction over run, as in M138. The invariant ties root and rem to the digits read so far
    (R1), and the bounds on the registers come from it (R4, W1). The exec fn keeps its
    registers equal to run's fields (R5) and calls the induction lemma for its bounds (R6).
H2. inv: i <= 16; root * root + rem == top(n, i); rem <= 2 * root; root < 0x10000. In
    sqrt_step: top_step (R1, W2), two shift-or facts with range bounds (R2), the two squares
    multiplied out (R3), and the new root's bound from its square (R4, W1). At the end, the
    shift by 0, then sqrt_final, which is R3 once more.
H3. spec fn inv(s: Sqrt) -> bool {
        &&& s.i <= 16
        &&& s.root * s.root + s.rem == top(s.n, s.i)
        &&& s.rem <= 2 * s.root
        &&& s.root < 0x10000
    }
    top_step, with x = n as u64, a = (30 - 2 * i) as u32, b = (32 - 2 * i) as u64,
    c = (30 - 2 * i) as u64:
        assert(x >> c == 4 * (x >> b) + ((n >> a) & 3u32) as u64 && x >> c <= 0xFFFF_FFFFu64)
            by (bit_vector) requires x == n as u64, b == c + 2, c == a as u64, a <= 30;
    sqrt_step, with q, r for root, rem and dg = (n >> a) & 3u32:
        top_step(n, i);
        assert((r << 2u32) | dg == 4 * r + dg && dg <= 3) by (bit_vector)
            requires r < 0x4000_0000, dg == (n >> a) & 3u32;
        assert((q << 2u32) | 1u32 == 4 * q + 1) by (bit_vector) requires q < 0x4000_0000;
        assert((2 * q + 1) * (2 * q + 1) == 4 * (q * q) + 4 * q + 1) by (nonlinear_arith);
        assert((2 * q) * (2 * q) == 4 * (q * q)) by (nonlinear_arith);
        with q2 = cycle(s).root: assert(q2 < 0x10000) by (nonlinear_arith) requires q2 * q2 <= 0xFFFF_FFFF;
    isqrt: invariant i <= 16, root == run(init(n), i as nat).root, rem == run(init(n), i as nat).rem;
    proof { inv_run(n, i as nat); } at the top of the body, and inv_run(n, 16) after the loop.
*/
