// M123 | Bits to number | 10-15 min | Vec<bool>, pow2 bound invariant, by (compute), overflow
// GOAL
//   Interpret b as a binary number, most significant bit first (b[0] is the top bit), and
//   compute its value in a u64. At most 64 bits, so it always fits; prove that it does.
//
// GUIDE
//   Entries R1–R6: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · from_bits
  1. A result r: u64 (start 0) and one loop: for i in 0..b.len(). Each pass reads the next bit
     from the left (Horner's rule): r = 2 * r + (1 if b[i], else 0).
  2. Invariants. Inside the loop the `requires` are not known, so restate what you need (R1):
       b.len() <= 64                               restated from `requires`                    R1
       r is the value of the bits read so far:     r == bits_val(b@.subrange(0, …))            R2
       r is below a power of two, so the next      r < pow2(…)                                 R5
         Horner step still fits in a u64
  3. In the body: unfold bits_val one element on the longer prefix (R2). Then, in a proof block,
     bound pow2(i + 1) by pow2(64) with a call of lemma_pow2_mono (R3), and give the value of
     pow2(64), which is 2^64, with `by (compute)` (R4). Then the Horner step.
  4. After the loop the value invariant speaks about b@.subrange(0, b.len()); turn that into b@ (R6).
  Checkpoints. Without the restated b.len() <= 64: "precondition not satisfied" on the lemma call.
  Without the bound invariant, without the lemma call, or without the `by (compute)` assert:
  "possible arithmetic underflow/overflow" on the Horner step. Without the R2 step: "invariant not
  satisfied at end of loop body" on the value invariant. Without the value invariant, or without
  the R6 step: "postcondition not satisfied" on r == bits_val(b@).
*/
// BEGIN SPEC
spec fn pow2(n: nat) -> nat
    decreases n,
{
    if n == 0 { 1 } else { 2 * pow2((n - 1) as nat) }
}

proof fn lemma_pow2_mono(a: nat, b: nat)
    requires a <= b,
    ensures pow2(a) <= pow2(b),
    decreases b,
{
    if a < b {
        lemma_pow2_mono(a, (b - 1) as nat);
    }
}

spec fn bits_val(s: Seq<bool>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        2 * bits_val(s.drop_last()) + if s.last() { 1nat } else { 0nat }
    }
}

fn from_bits(b: &Vec<bool>) -> (r: u64)
    requires b.len() <= 64,
    ensures r == bits_val(b@),
// END SPEC
{
    let mut r: u64 = 0;
    for i in 0..b.len()
        invariant
            b.len() <= 64,
            r == bits_val(b@.subrange(0, i as int)),
            r < pow2(i as nat),
    {
        assert(b@.subrange(0, i + 1).drop_last() =~= b@.subrange(0, i as int));
        proof {
            lemma_pow2_mono(i as nat + 1, 64);
            assert(pow2(64) == 0x1_0000_0000_0000_0000) by (compute);
        }
        r = 2 * r + if b[i] { 1 } else { 0 };
    }
    assert(b@.subrange(0, b.len() as int) =~= b@);
    r
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Horner's rule: r = 2r + bit, scanning left to right; the loop has W1's shape with a value
    instead of a count. bits_val also peels from the right end, so the prefix of length i + 1 is
    the prefix of length i plus one bit (R2).
H2. Invariant: b.len() <= 64 restated (R1), r is bits_val of the prefix read so far (R2), and
    r < pow2(i) (R5). Then 2r + 1 < pow2(i + 1), and pow2(i + 1) <= pow2(64) = 2^64 by
    lemma_pow2_mono (R3) and a computed constant (R4). After the loop the prefix is all of b (R6).
H3. invariant b.len() <= 64, r == bits_val(b@.subrange(0, i as int)), r < pow2(i as nat)
    body: assert(b@.subrange(0, i + 1).drop_last() =~= b@.subrange(0, i as int));
          proof { lemma_pow2_mono(i as nat + 1, 64);
                  assert(pow2(64) == 0x1_0000_0000_0000_0000) by (compute); }
*/
