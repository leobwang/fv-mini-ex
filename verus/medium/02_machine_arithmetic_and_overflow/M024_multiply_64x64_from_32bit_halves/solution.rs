// M024 | 64×64→128 multiply from 32-bit halves | 15-20 min | split by / and % 2^32, partial-product bound lemma, nonlinear_arith expansion, column carries
// GOAL
//   For a, b: u64, return the full product a * b (up to 128 bits) as two u64 words: r.0 the high
//   word and r.1 the low word, so that r.0 * 2^64 + r.1 == a * b over unbounded integers. Use u64
//   arithmetic only, as on a machine whose widest multiply is 64 bits. The method is schoolbook
//   multiplication of two-digit numbers in base K = 2^32 (what Hacker's Delight's mulhu routine
//   and Knuth's Algorithm M do): split each input into 32-bit halves, a == a1 * K + a0 with
//   0 <= a0, a1 < K (the same for b). Each of the four partial products a1 * b1, a0 * b1, a1 * b0,
//   a0 * b0 fits in u64; add them column by column, carrying from the middle column into the high
//   word. No step may overflow u64.
//   Banned: u128 and i128, which would turn this into E083's one-line widening multiply; every
//   cast and conversion (`as`, `into`, `from`, `try_into`, `try_from`), which can reach u128
//   without naming it (`let mut p = 0u128; p = a as _;`); and the `nonlinear` attribute, which
//   turns on nonlinear reasoning for a whole function. Nothing here needs a cast: the halves come
//   from % and / (R2), and specs and asserts promote u64 names to int by themselves.
// BANNED: u128, i128, as, into, from, try_into, try_from, nonlinear
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

proof fn lemma_half_product(x: u64, y: u64)
    requires
        x < 0x1_0000_0000,
        y < 0x1_0000_0000,
    ensures
        x * y <= 0xFFFF_FFFE_0000_0001,
{
    // WHY: nonlinear_arith does not see this fn's requires; it needs them listed again.
    assert(x * y <= 0xFFFF_FFFE_0000_0001) by (nonlinear_arith)
        requires x < 0x1_0000_0000, y < 0x1_0000_0000;
}

/* SKELETON · mul_wide_halves
  K is 2^32, written 0x1_0000_0000 in code; K * K = 2^64 is 0x1_0000_0000_0000_0000.
  1. Above the spec, a helper lemma: a product of two halves fits in u64, with room to spare,
     (K - 1)^2 = 0xFFFF_FFFE_0000_0001. Its body is one nonlinear step:
       proof fn lemma_half_product(x: u64, y: u64)
           requires x < 0x1_0000_0000, y < 0x1_0000_0000,
           ensures x * y <= 0xFFFF_FFFE_0000_0001,
       assert(x * y <= 0xFFFF_FFFE_0000_0001) by (nonlinear_arith)
           requires x < 0x1_0000_0000, y < 0x1_0000_0000;                                     R1
  2. Split both inputs: a0 = a % K, a1 = a / K, the same for b (u64 locals, no casts). Verus
     knows a == a1 * K + a0 and a0, a1 < K by itself.                                         R2
  3. Call the lemma on (a0, b0), (a0, b1), (a1, b0), (a1, b1), then compute the four partial
     products p00 = a0 * b0, p01 = a0 * b1, p10 = a1 * b0, p11 = a1 * b1.                     R2
  4. Add column by column (a * b == p11 * K^2 + (p01 + p10) * K + p00):                       R4
       middle column  mid = p00 / K + p01 % K + p10 % K     (< 3 * K; never p01 + p10 whole)
       low word       mid's low half above p00's low half
       high word      p11, the high halves of p01 and p10, and the carry mid / K (at most 2)
     The high word fits exactly: from the lemma, p11 <= (K - 1)^2 and p01 / K, p10 / K <= K - 2.
  5. Multiply a * b out, then return (high, low):                                             R3
       assert(a * b == a1 * b1 * 0x1_0000_0000_0000_0000 + (a0 * b1 + a1 * b0) * 0x1_0000_0000
           + a0 * b0) by (nonlinear_arith)
           requires a == a1 * 0x1_0000_0000 + a0, b == b1 * 0x1_0000_0000 + b0;
  Checkpoints. The lemma with an empty body: "postcondition not satisfied" on its ensures
  x * y <= 0xFFFF_FFFE_0000_0001. Without one lemma call: "possible arithmetic
  underflow/overflow" on that call's product (without the (a1, b1) call, also on the hi sum).
  With all four calls gone, Verus reports three: on p00, p01 and p10. Without the R3 step, or
  without the carry mid / K in the high word: "postcondition not satisfied" on the ensures. The
  naive middle column p00 / K + p01 + p10: "possible arithmetic underflow/overflow" on it (and
  "postcondition not satisfied"). The naive body a * b: "possible arithmetic underflow/overflow"
  on a * b. Splitting with a >> 32: "precondition not satisfied" on the lemma call (failed
  precondition x < 0x1_0000_0000). Splitting with (a as u32) as u64, which the ban on `as` also
  rejects: "requires not satisfied" on a == a1 * 0x1_0000_0000 + a0 in the R3 step, and the note
  "value may be out of range".
*/
// BEGIN SPEC
fn mul_wide_halves(a: u64, b: u64) -> (r: (u64, u64))
    ensures
        r.0 * 0x1_0000_0000_0000_0000 + r.1 == a * b,
// END SPEC
{
    let a0 = a % 0x1_0000_0000;
    let a1 = a / 0x1_0000_0000;
    let b0 = b % 0x1_0000_0000;
    let b1 = b / 0x1_0000_0000;
    proof {
        lemma_half_product(a0, b0);
        lemma_half_product(a0, b1);
        lemma_half_product(a1, b0);
        lemma_half_product(a1, b1);
    }
    let p00 = a0 * b0;
    let p01 = a0 * b1;
    let p10 = a1 * b0;
    let p11 = a1 * b1;
    // WHY: p01 + p10 can exceed u64; only their low halves go into the middle column.
    let mid = p00 / 0x1_0000_0000 + p01 % 0x1_0000_0000 + p10 % 0x1_0000_0000;
    let lo = (mid % 0x1_0000_0000) * 0x1_0000_0000 + p00 % 0x1_0000_0000;
    let hi = p11 + p01 / 0x1_0000_0000 + p10 / 0x1_0000_0000 + mid / 0x1_0000_0000;
    assert(a * b == a1 * b1 * 0x1_0000_0000_0000_0000 + (a0 * b1 + a1 * b0) * 0x1_0000_0000
        + a0 * b0) by (nonlinear_arith)
        requires a == a1 * 0x1_0000_0000 + a0, b == b1 * 0x1_0000_0000 + b0;
    (hi, lo)
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Do on paper what you would do for 2-digit decimal numbers: four digit products, three columns,
    carries (W1 does it with one digit on one side). Verus needs a bound before each exec product
    (R1, R2) and one multiplied-out a * b at the end (R3).
H2. The halves come from % and / by 0x1_0000_0000 (R2). Prove the bound (2^32 - 1)^2 once in a
    lemma (R1) and call it for each of the four products. Add only the low halves of p01 and p10
    into the middle column, together with p00's high half (R4); everything else goes straight to
    the high word.
H3. let mid = p00 / 0x1_0000_0000 + p01 % 0x1_0000_0000 + p10 % 0x1_0000_0000;
    let lo = (mid % 0x1_0000_0000) * 0x1_0000_0000 + p00 % 0x1_0000_0000;
    let hi = p11 + p01 / 0x1_0000_0000 + p10 / 0x1_0000_0000 + mid / 0x1_0000_0000;
    then the R3 assert from step 5 of the SKELETON, and return (hi, lo).
*/
