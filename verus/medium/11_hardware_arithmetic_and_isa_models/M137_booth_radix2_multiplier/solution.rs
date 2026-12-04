// M137 | Booth radix-2 signed multiplier | 15-20 min | invariant over run(init, k) by induction, pow2 positivity, vstd lemma_mod_breakdown, nonlinear_arith over let names, by (compute)
// GOAL
//   Booth's radix-2 multiplier (A. D. Booth, 1951) multiplies two 32-bit two's-complement words
//   x, y: u32, where signed(x) is x if x < 2^31, else x - 2^32. It scans y from bit 0 up. bit(y, i)
//   is bit i of y, (y / 2^i) % 2 == 1, with pow2(i) = 2^i, and prev is the bit scanned before
//   (false before bit 0). Step i adds the recoded digit b2n(prev) - b2n(bit(y, i)), one of -1, 0,
//   +1 (b2n(true) = 1, b2n(false) = 0), times signed(x) * 2^i, to acc. The datapath state Booth
//   holds the operand registers x, y, the accumulator acc (an int, so nothing overflows), the step
//   counter i and prev. cycle(s) does one step, run(s, k) does k cycles, and init(x, y) starts with
//   acc 0, i 0, prev false. Prove that after 32 cycles acc == signed(x) * signed(y).
//
// GUIDE
//   Entries R1–R6 and worked combinations W1–W2, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The proof fn below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · booth_correct
  The proof is a fact about run(init(x, y), k) for every k, by induction on k, read at k = 32.
  1. Helper pow2_pos(n): pow2(n) > 0, by induction on n.                                     R2
  2. Helper lo_step(y, m): the low m + 1 bits of y, (y as nat) % pow2(m + 1), are bit m
     weighted pow2(m) plus the low m bits. vstd's lemma_mod_breakdown(x, a, b) gives
     x % (a * b) == a * ((x / a) % b) + x % a: call it by its full path with a = pow2(m),
     b = 2. Its `requires` needs step 1.                                                 R3 W1
  3. Helper booth_inv(x, y, k): one `ensures` clause per field of run(init(x, y), k):
       x and y unchanged, i == k, prev is bit (k - 1) as nat of y (false when k == 0),
       acc is signed(x) times (the low k bits of y, minus b2n(prev) * pow2(k)).            R1
     The acc clause is Booth's telescoping sum: the digits so far add up to the low k bits
     of y, less the weight of the bit prev, which the next digit still has to pay back.
  4. booth_inv, base case first (k == 0): the acc clause is signed(x) times a factor that is 0.
     Assert that factor's value, written as it appears in the product.                    R5
  5. booth_inv, step: the hypothesis for m = (k - 1) as nat, then lo_step(y, m). Name the parts
     with `let` (signed(x), the two b2n values, pow2(m), the low m and low k bits) and prove the
     new acc by nonlinear_arith, with the hypothesis, lo_step and pow2's unfolding restated
     over those names in its `requires`.                                                  R1 R4
  6. booth_correct: booth_inv at k = 32, then pow2(31) by compute (pow2(32) unfolds to
     2 * pow2(31) by itself). Then the low 32 bits of y are y, and bit 31 says whether
     y >= 2^31, which is what signed(y) asks.                                               R6
  Checkpoints. Without the booth_inv call, without the compute step, or computing pow2(32)
  alone: "postcondition not satisfied" on booth_correct's clause. Without the prev clause in
  booth_inv: booth_inv still verifies, and booth_correct fails the same way. Without step 4:
  "postcondition not satisfied" on the acc clause. Without the hypothesis call in step 5:
  "requires not satisfied" on the nonlinear_arith `requires`, and "postcondition not satisfied"
  on a field clause. Without lo_step(y, m): "requires not satisfied" only. With the `requires`
  left off: "assertion failed". Without pow2_pos(m) in lo_step: "precondition not satisfied" on
  the lemma call. Try a checkpoint on a copy of this file: `tools/check-file <copy>` verifies
  it as it stands.
*/
// BEGIN SPEC
spec fn b2n(x: bool) -> nat {
    if x { 1 } else { 0 }
}

spec fn pow2(n: nat) -> nat
    decreases n,
{
    if n == 0 { 1 } else { 2 * pow2((n - 1) as nat) }
}

spec fn signed(x: u32) -> int {
    if x < 0x8000_0000 { x as int } else { x as int - 0x1_0000_0000 }
}

spec fn bit(y: u32, i: nat) -> bool {
    (y as nat / pow2(i)) % 2 == 1
}

struct Booth {
    x: u32,
    y: u32,
    acc: int,
    i: nat,
    prev: bool,
}

spec fn init(x: u32, y: u32) -> Booth {
    Booth { x, y, acc: 0, i: 0, prev: false }
}

spec fn cycle(s: Booth) -> Booth {
    let yi = bit(s.y, s.i);
    Booth {
        x: s.x,
        y: s.y,
        acc: s.acc + (b2n(s.prev) - b2n(yi)) * signed(s.x) * pow2(s.i),
        i: s.i + 1,
        prev: yi,
    }
}

spec fn run(s: Booth, k: nat) -> Booth
    decreases k,
{
    if k == 0 { s } else { cycle(run(s, (k - 1) as nat)) }
}

proof fn booth_correct(x: u32, y: u32)
    ensures
        run(init(x, y), 32).acc == signed(x) * signed(y),
// END SPEC
{
    booth_inv(x, y, 32);
    // WHY: pow2(32) unfolds one level by itself, to 2 * pow2(31); pow2(31) needs the interpreter.
    assert(pow2(31) == 0x8000_0000) by (compute);
}

proof fn pow2_pos(n: nat)
    ensures
        pow2(n) > 0,
    decreases n,
{
    if n > 0 {
        pow2_pos((n - 1) as nat);
    }
}

proof fn lo_step(y: u32, m: nat)
    ensures
        (y as nat) % pow2(m + 1) == pow2(m) * b2n(bit(y, m)) + (y as nat) % pow2(m),
{
    // WHY: lemma_mod_breakdown requires a positive divisor.
    pow2_pos(m);
    vstd::arithmetic::div_mod::lemma_mod_breakdown(y as int, pow2(m) as int, 2);
}

proof fn booth_inv(x: u32, y: u32, k: nat)
    ensures
        run(init(x, y), k).x == x,
        run(init(x, y), k).y == y,
        run(init(x, y), k).i == k,
        run(init(x, y), k).prev == (k > 0 && bit(y, (k - 1) as nat)),
        run(init(x, y), k).acc
            == signed(x) * ((y as nat) % pow2(k) - b2n(run(init(x, y), k).prev) * pow2(k)),
    decreases k,
{
    if k == 0 {
        // WHY: the verifier does not evaluate the second factor inside the product by itself.
        assert((y as nat) % pow2(k) - b2n(run(init(x, y), k).prev) * pow2(k) == 0);
    } else {
        let m = (k - 1) as nat;
        let s = run(init(x, y), m);
        booth_inv(x, y, m);
        lo_step(y, m);
        let sx = signed(x);
        let c = b2n(s.prev);
        let b = b2n(bit(y, m));
        let p = pow2(m);
        let lo = (y as nat) % pow2(m);
        let lo2 = (y as nat) % pow2(k);
        // WHY: nonlinear_arith sees only its requires, and each let name as a plain unknown.
        assert(s.acc + (c - b) * sx * p == sx * (lo2 - b * pow2(k))) by (nonlinear_arith)
            requires s.acc == sx * (lo - c * p), lo2 == p * b + lo, pow2(k) == 2 * p;
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Prove what run(init(x, y), k) is for every k, by induction on k, with one clause per field
    the cycle reads (R1, W2). Then read it at k = 32 (R6).
H2. Two helpers first: pow2_pos by induction (R2), and lo_step from lemma_mod_breakdown (R3, W1).
    In booth_inv, base first: assert the zero factor (R5). Step: the hypothesis for k - 1, lo_step,
    `let` names for the parts, one nonlinear_arith assert (R4). In booth_correct: booth_inv(x, y, 32)
    and pow2(31) by compute.
H3. The last two clauses of booth_inv:
        run(init(x, y), k).prev == (k > 0 && bit(y, (k - 1) as nat)),
        run(init(x, y), k).acc
            == signed(x) * ((y as nat) % pow2(k) - b2n(run(init(x, y), k).prev) * pow2(k)),
    lo_step: pow2_pos(m); vstd::arithmetic::div_mod::lemma_mod_breakdown(y as int, pow2(m) as int, 2);
    step, with s = run(init(x, y), m) and the lets sx, c, b, p, lo, lo2:
        assert(s.acc + (c - b) * sx * p == sx * (lo2 - b * pow2(k))) by (nonlinear_arith)
            requires s.acc == sx * (lo - c * p), lo2 == p * b + lo, pow2(k) == 2 * p;
*/
