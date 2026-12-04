// M171 | QUIC variable-length integer | 15-20 min | Option of a tuple, matches, 2-bit length prefix, pow2 lemmas, overflow bound invariant
// GOAL
//   Decode the QUIC variable-length integer at the front of a byte buffer b (RFC 9000 §16), the
//   encoding QUIC uses for stream IDs, offsets and frame lengths. The two high bits of b[0], the
//   prefix b[0] / 64 (0 to 3), give the encoded length n = 2^(b[0] / 64) bytes: 1, 2, 4 or 8.
//   pow2(e) is vstd's 2^e, so varint_len(b[0]) = pow2(b[0] / 64). The value is the big-endian
//   integer of the first n bytes, b[0] up to and including b[n - 1], with the prefix bits cleared
//   from b[0] (b[0] % 64): varint_value(b, k) is b[0] % 64 for k == 1, and
//   varint_value(b, k - 1) * 256 + b[k - 1] for k > 1. Return Some((value, n)) exactly when b is
//   nonempty and holds all n bytes, and None otherwise. The value has at most 8n - 2 bits, so it
//   fits in a u64; the ensures also states value < pow2(8n - 2).
//   Subset: one integer at offset 0, decoding only; a value need not use its shortest encoding
//   (RFC 9000 allows that), so the bytes 0x40 0x25 decode to (37, 2).
//
// GUIDE
//   Entries R1–R4 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use vstd::arithmetic::power2::{pow2, lemma2_to64, lemma_pow2_adds, lemma_pow2_strictly_increases};

verus! {

/* SKELETON · decode_varint
  1. An empty b gives None (R2). Otherwise the prefix p = b[0] / 64 picks n with an `if` chain:
     1, 2, 4, 8 for p = 0, 1, 2, 3. Call lemma2_to64() first: until then the verifier knows no
     value of pow2, so it cannot match n with varint_len(b[0]).                                R1
  2. b.len() < n gives None. After that test every b[j] with j < n is in bounds.               R2
  3. v: u64 starts as b[0] % 64 (the first byte without its prefix bits), and i: usize at 1.
     One loop, while i < n: v = v * 256 + b[i] (widened to u64), then i = i + 1. Write one loop
     for all four lengths, not one case per length: its bound invariant is what this problem
     practises.
  4. Invariants. The loop does not see the facts from before it, so restate what it needs:
       n is at most b.len() and at most 8        the read b[i]; the R4 step's requires        W1
       i runs from 1 up to n                     the loop exits at i == n                     W1
       v is varint_value of the first i bytes    the running value                            W1
       v is below pow2(8 * i - 2)                the bound: the postcondition's at i == n,
                                                 and what rules out overflow in step 5        R3, R4
     decreases n - i.
  5. In the body, a proof block before the update: lemma2_to64() again (its facts from before
     the loop are not known inside it); R3 relates pow2(8 * i + 6) to pow2(8 * i - 2) * 256,
     which keeps the bound; R4 compares pow2(8 * i + 6) with pow2(64), so v * 256 + b[i] fits
     in a u64.                                                                                R1, R3, R4
  6. Return Some((v, n)).
  Checkpoints (try them on a copy with `tools/check-file <copy>`). Without the first
  lemma2_to64: "postcondition not satisfied" on the `r is Some <==>` clause, at the `None` exit
  of the length test, and "invariant not satisfied before loop" on the bound, with the note
  "function body check: not all errors may have been reported". Without `n <= 8`:
  "precondition not satisfied" on the R4 call. Without `n <= b.len()`: "precondition not met:
  index in bounds for this access" on b[i]. Without the value invariant: "postcondition not
  satisfied" on the `r matches` clause. Without the bound invariant: "possible arithmetic
  underflow/overflow" on v * 256, and "postcondition not satisfied" on the `r matches` clause.
  Without lemma2_to64 in the body, or without the R3 call: "invariant not satisfied at end of
  loop body" on the bound and the same overflow error, with the note "while loop: not all errors
  may have been reported; rerun with a higher value for --multiple-errors". Without the R4 call:
  the overflow error alone.
*/
// BEGIN SPEC
spec fn varint_len(b0: u8) -> nat {
    pow2((b0 / 64) as nat)
}

spec fn varint_value(b: Seq<u8>, k: int) -> int
    decreases k,
{
    if k <= 1 { (b[0] % 64) as int } else { varint_value(b, k - 1) * 256 + b[k - 1] }
}

fn decode_varint(b: &[u8]) -> (r: Option<(u64, usize)>)
    ensures
        r is Some <==> b.len() > 0 && varint_len(b@[0]) <= b.len(),
        r matches Some((v, n)) ==> n == varint_len(b@[0]) && v == varint_value(b@, n as int)
            && v < pow2((8 * n - 2) as nat),
// END SPEC
{
    if b.len() == 0 {
        return None;
    }
    let p = b[0] / 64;
    proof {
        lemma2_to64();
    }
    let n: usize = if p == 0 { 1 } else if p == 1 { 2 } else if p == 2 { 4 } else { 8 };
    if b.len() < n {
        return None;
    }
    let mut v: u64 = (b[0] % 64) as u64;
    let mut i: usize = 1;
    while i < n
        invariant
            n <= b.len(),
            n <= 8,
            1 <= i <= n,
            v == varint_value(b@, i as int),
            v < pow2((8 * i - 2) as nat),
        decreases n - i,
    {
        proof {
            lemma2_to64();  // WHY: lemma facts from before the loop are not known inside it
            lemma_pow2_adds((8 * i - 2) as nat, 8);
            // WHY: lemma2_to64 gives no number for pow2(38) .. pow2(62) (8 * i + 6 for i = 4 .. 7):
            // compare with pow2(64) instead
            lemma_pow2_strictly_increases((8 * i + 6) as nat, 64);
        }
        v = v * 256 + b[i] as u64;
        i = i + 1;
    }
    Some((v, n))
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Two early None returns (R2), an `if` chain for n after lemma2_to64 (R1), then a loop that
    shifts in one byte per pass (W1 has the loop's shape, with 4-bit digits instead of bytes).
H2. Invariant: n <= b.len() and n <= 8 restated; 1 <= i <= n; v is varint_value of the first i
    bytes; v < pow2(8 * i - 2). In the body call lemma2_to64 again, then lemma_pow2_adds with
    exponents 8 * i - 2 and 8 (R3), then lemma_pow2_strictly_increases from 8 * i + 6 to 64 (R4).
H3. invariant n <= b.len(), n <= 8, 1 <= i <= n, v == varint_value(b@, i as int),
        v < pow2((8 * i - 2) as nat),
    decreases n - i,
    body: proof { lemma2_to64(); lemma_pow2_adds((8 * i - 2) as nat, 8);
                  lemma_pow2_strictly_increases((8 * i + 6) as nat, 64); }
          v = v * 256 + b[i] as u64; i = i + 1;
*/
