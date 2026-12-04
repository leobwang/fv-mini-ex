// M167 | Internet checksum of a buffer | 10-15 min | step-2 while loop, recursive spec over a word count, odd-length tail, bit_vector `!`
// GOAL
//   Compute the RFC 1071 Internet checksum of a byte buffer b of at most 65535 bytes (an IPv4
//   total length). b is read as big-endian 16-bit words: word k is b[2k] * 256 + b[2k + 1], and an
//   odd last byte is padded on the right with a zero byte. oc_add(a, x) is one's-complement
//   addition (a carry out of bit 15 is added back in, so a + x - 0xFFFF when a + x > 0xFFFF);
//   ocsum_words(b, k) folds oc_add over words 0 .. k-1, starting from 0. The checksum is 0xFFFF
//   minus ocsum_words(b, (len + 1) / 2), the one's-complement sum of all the words. RFC 1071's
//   speedups (deferred carries, byte swapping) are not required.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · inet_checksum
  1. n = b.len(); a running sum acc: u32 (start 0; u32, so acc + word cannot overflow); a byte
     position i: usize (start 0). One loop: while i < n, stepping i by 2.                      R1
  2. Invariants. Inside the loop the `requires` and `n == b.len()` are not known: restate them.
       n == b.len(), n <= 0xFFFF                 restated: the index checks and `i + 2`        R2
       i % 2 == 0, i <= n + 1                    i sits on a word boundary; an odd n ends at n + 1   R1
       acc == ocsum_words(b@, i as int / 2)      the sum of the words before position i        R3
       acc <= 0xFFFF                             a range the verifier cannot derive itself     R3
     decreases n + 1 - i   (not n - i: the last pass may step i to n + 1)                       R1
  3. In the body: read b[i]; read b[i + 1] only when i + 1 < n, else use 0 (R2). The word is
     hi * 256 + lo. Add it to acc with the end-around carry: when the sum exceeds 0xFFFF,
     subtract 0xFFFF.                                                                          R3
  4. After the loop i / 2 == (n + 1) / 2, so acc is the sum of all the words. Narrow it to u16
     and return its bitwise not `!`, after a bit_vector assert that `!x == 0xFFFF - x`.         R4
  Checkpoints (try them on a copy with `tools/check-file <copy>`). Without `i % 2 == 0`:
  "invariant not satisfied at end of loop body" on the acc invariant, and "postcondition not
  satisfied". Without `acc <= 0xFFFF`: "possible arithmetic underflow/overflow" on the addition,
  and "postcondition not satisfied". Without the restated `n == b.len()`: "precondition not met:
  index in bounds for this access" on the reads, and "invariant not satisfied at end of loop
  body" on the acc invariant. Without the R4 assert: "postcondition not satisfied".
*/
// BEGIN SPEC
spec fn oc_add(a: int, b: int) -> int {
    if a + b > 0xFFFF { a + b - 0xFFFF } else { a + b }
}

spec fn word_at(b: Seq<u8>, k: int) -> int {
    b[2 * k] * 256 + if 2 * k + 1 < b.len() { b[2 * k + 1] as int } else { 0 }
}

spec fn ocsum_words(b: Seq<u8>, k: int) -> int
    decreases k,
{
    if k <= 0 { 0 } else { oc_add(ocsum_words(b, k - 1), word_at(b, k - 1)) }
}

fn inet_checksum(b: &[u8]) -> (r: u16)
    requires b.len() <= 0xFFFF,
    ensures r as int == 0xFFFF - ocsum_words(b@, (b.len() as int + 1) / 2),
// END SPEC
{
    let n = b.len();
    let mut acc: u32 = 0;
    let mut i: usize = 0;
    while i < n
        invariant
            n == b.len(),
            n <= 0xFFFF,
            i % 2 == 0,
            i <= n + 1,
            acc <= 0xFFFF,
            acc == ocsum_words(b@, i as int / 2),
        decreases n + 1 - i,  // WHY: an odd n ends with i == n + 1, where n - i would be negative
    {
        let hi = b[i] as u32;
        let lo: u32 = if i + 1 < n { b[i + 1] as u32 } else { 0 };
        let s = acc + (hi * 256 + lo);
        acc = if s > 0xFFFF { s - 0xFFFF } else { s };
        i = i + 2;
    }
    let a = acc as u16;
    assert(!a == 0xFFFFu16 - a) by (bit_vector);
    !a
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. One loop over the words, two bytes per pass, with a guarded read for the odd last byte (R1,
    R2); return the complement of the running sum (R4). R1 in the guide has the loop's shape.
H2. Invariant: i is even and at most n + 1 (R1); n == b.len() and the length bound restated (R2);
    acc is the sum of the first i / 2 words, and acc <= 0xFFFF on its own line, because the
    verifier cannot prove that range of ocsum_words without an induction (R3). decreases n + 1 - i.
H3. invariant n == b.len(), n <= 0xFFFF, i % 2 == 0, i <= n + 1, acc <= 0xFFFF,
        acc == ocsum_words(b@, i as int / 2),
    decreases n + 1 - i,
    after the loop: let a = acc as u16; assert(!a == 0xFFFFu16 - a) by (bit_vector); !a
*/
