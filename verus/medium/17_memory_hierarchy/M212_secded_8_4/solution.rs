// M212 | SECDED Hamming(8,4) | 15-20 min | learner-written spec fns under frozen theorems, enum results, by (bit_vector) over unfolded spec fns, u8 shifts and XOR, exec shift bound, ECC [R38]
// GOAL
//   Memory ECC. A SECDED code (single error correction, double error detection) stores 4 data bits
//   d < 16 in an 8-bit codeword c: u8. bit(c, k) = (c >> k) & 1 is bit k of c, bit 0 the least
//   significant; c ^ (1u8 << i) is c with bit i flipped, an error at position i < 8. Use the
//   extended Hamming(8,4) layout: the data bits d0..d3 (d = d0 + 2*d1 + 4*d2 + 8*d3) sit at positions
//   3, 5, 6, 7; the Hamming parity bit at position 1 << k (k = 0, 1, 2: positions 1, 2, 4) makes
//   the XOR of the bits at the positions p = 1 to 7 with bit k of p set equal to 0 (position 1 covers
//   1, 3, 5, 7; position 2 covers 2, 3, 6, 7; position 4 covers 4, 5, 6, 7); the overall parity bit
//   at position 0 makes the XOR of all 8 bits equal to 0.
//   1. Write enc(d), the codeword, and dec(c), the decoder's verdict: Clean(data) when it sees no
//      error, Corrected(data) after correcting one error, DoubleError when it cannot correct.
//   2. secded: for d < 16 and positions i != j < 8, dec(enc(d)) == Clean(d), one error at i gives
//      Corrected(d), and two errors at i and j give DoubleError (never wrong data). These three facts
//      hold for other codes too, so the given lemma enc_layout checks the layout above.
//   3. decode: exec code with the same result as dec.
//
// GUIDE
//   Entries R1–R7 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below with a hole has a SKELETON: the order in which those entries are used.
//   enc and dec are spec fns whose bodies you write; the frozen lemmas enc_layout and secded pin down
//   what they mean.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
pub enum Decoded {
    Clean(u8),
    Corrected(u8),
    DoubleError,
}

pub open spec fn bit(c: u8, k: u8) -> u8 {
    (c >> k) & 1
}
// END SPEC

/* SKELETON · enc
  1. Name the four data bits: let d0 = bit(d, 0); … let d3 = bit(d, 3); (a spec fn body may use let).
  2. Each Hamming parity bit is the XOR of the data bits in its group: position 1 covers 3, 5, 7, so
     it is d0 ^ d1 ^ d3. Work out positions 2 and 4 the same way. Position 0 is the XOR of the other
     seven bits; simplify it to an XOR of data bits.
  3. Place each bit with << and join them with |: b0 | (b1 << 1u8) | … | (d3 << 7u8).
  4. Optional, before proving: test two values in a scratch proof fn with one bit_vector assert,
     assert(enc(1) == 0x0F && enc(2) == 0x33) by (bit_vector); a wrong enc gives "bitvector
     assertion not satisfied" there. Without `by (bit_vector)`: "assertion failed" even when
     enc is right.                                                                              R1
  Checkpoint. With position 0 left out of enc: "bitvector assertion not satisfied" on the last assert
  of enc_layout and on all three asserts of secded.
*/
// BEGIN SPEC
pub open spec fn enc(d: u8) -> u8
// END SPEC
{
    let d0 = bit(d, 0);
    let d1 = bit(d, 1);
    let d2 = bit(d, 2);
    let d3 = bit(d, 3);
    (d0 ^ d1 ^ d2) | ((d0 ^ d1 ^ d3) << 1u8) | ((d0 ^ d2 ^ d3) << 2u8) | (d0 << 3u8)
        | ((d1 ^ d2 ^ d3) << 4u8) | (d1 << 5u8) | (d2 << 6u8) | (d3 << 7u8)
}

/* Given: a check, not an exercise. It fixes where enc puts each bit. If it fails, change enc. */
// BEGIN SPEC
proof fn enc_layout(d: u8)
    requires
        d < 16,
    ensures
        bit(enc(d), 3) == bit(d, 0) && bit(enc(d), 5) == bit(d, 1),
        bit(enc(d), 6) == bit(d, 2) && bit(enc(d), 7) == bit(d, 3),
        bit(enc(d), 1) ^ bit(enc(d), 3) ^ bit(enc(d), 5) ^ bit(enc(d), 7) == 0,
        bit(enc(d), 2) ^ bit(enc(d), 3) ^ bit(enc(d), 6) ^ bit(enc(d), 7) == 0,
        bit(enc(d), 4) ^ bit(enc(d), 5) ^ bit(enc(d), 6) ^ bit(enc(d), 7) == 0,
        bit(enc(d), 0) ^ bit(enc(d), 1) ^ bit(enc(d), 2) ^ bit(enc(d), 3) ^ bit(enc(d), 4) ^ bit(enc(d), 5)
            ^ bit(enc(d), 6) ^ bit(enc(d), 7) == 0,
{
    assert(bit(enc(d), 3) == bit(d, 0) && bit(enc(d), 5) == bit(d, 1) && bit(enc(d), 6) == bit(d, 2)
        && bit(enc(d), 7) == bit(d, 3)) by (bit_vector)
        requires d < 16;
    assert(bit(enc(d), 1) ^ bit(enc(d), 3) ^ bit(enc(d), 5) ^ bit(enc(d), 7) == 0) by (bit_vector);
    assert(bit(enc(d), 2) ^ bit(enc(d), 3) ^ bit(enc(d), 6) ^ bit(enc(d), 7) == 0) by (bit_vector);
    assert(bit(enc(d), 4) ^ bit(enc(d), 5) ^ bit(enc(d), 6) ^ bit(enc(d), 7) == 0) by (bit_vector);
    assert(bit(enc(d), 0) ^ bit(enc(d), 1) ^ bit(enc(d), 2) ^ bit(enc(d), 3) ^ bit(enc(d), 4) ^ bit(enc(d), 5)
        ^ bit(enc(d), 6) ^ bit(enc(d), 7) == 0) by (bit_vector);
}
// END SPEC

// Helpers for dec (not frozen: change, rename or delete them).
// syn(c): the syndrome, a 3-bit number whose bit k re-checks the parity group of position 1 << k.
pub open spec fn syn(c: u8) -> u8 {
    (bit(c, 1) ^ bit(c, 3) ^ bit(c, 5) ^ bit(c, 7))
        | ((bit(c, 2) ^ bit(c, 3) ^ bit(c, 6) ^ bit(c, 7)) << 1u8)
        | ((bit(c, 4) ^ bit(c, 5) ^ bit(c, 6) ^ bit(c, 7)) << 2u8)
}

// par(c): the XOR of all 8 bits of c.
pub open spec fn par(c: u8) -> u8 {
    bit(c, 0) ^ bit(c, 1) ^ bit(c, 2) ^ bit(c, 3) ^ bit(c, 4) ^ bit(c, 5) ^ bit(c, 6) ^ bit(c, 7)
}

// data(c): the bits at positions 3, 5, 6, 7 of c, packed as a number below 16.
pub open spec fn data(c: u8) -> u8 {
    bit(c, 3) | (bit(c, 5) << 1u8) | (bit(c, 6) << 2u8) | (bit(c, 7) << 3u8)
}

/* SKELETON · dec
  The bit-vector solver cannot see an enum (R4), so dec is a plain if-chain on u8-valued helper
  spec fns, and the proofs talk about the helpers. The stub declares three (change them freely):
  1. syn(c): bit k is the XOR of the bits in the parity group of position 1 << k (bit 0: positions
     1, 3, 5, 7). It is 0 on a codeword; one error at position p changes exactly the groups that
     contain p, so syn is then p (for p = 1 to 7) or 0 (for p = 0).
  2. par(c): the XOR of all 8 bits. 0 on a codeword; what is it after one error, after two?
  3. data(c): the bits at positions 3, 5, 6, 7 packed back into d's order.
  4. dec(c): one if per row of this table, which you fill in. Which helper tells one error from
     two? (R3, R5 in the guide show what one and two flips do to a parity.)
       par(c)   syn(c)   verdict
       …        …        Clean(data(c))
       …        s        Corrected(data(…))       (flip which bit back? s = 0 means position 0)
       …        …        DoubleError
  Checkpoint. With the Corrected branch returning data(c) (no flip back): "postcondition not
  satisfied" on secded's Corrected clause, though its asserts (about the helpers) still verify,
  and on decode's ensures (its exec code still flips).
*/
// BEGIN SPEC
pub open spec fn dec(c: u8) -> Decoded
// END SPEC
{
    if par(c) == 1 {
        // WHY: one error makes par 1 and syn its position; flip it back before reading the data.
        Decoded::Corrected(data(c ^ (1u8 << syn(c))))
    } else if syn(c) == 0 {
        Decoded::Clean(data(c))
    } else {
        Decoded::DoubleError
    }
}

/* SKELETON · secded
  Each postcondition is an enum equation. One bit_vector assert per clause states the u8 facts that
  make dec's if-chain take the right branch and return the right payload (R4); the ordinary solver
  then unfolds dec. The bit-vector solver sees neither the `requires` nor `let`s: restate the bounds
  in each assert's own `requires` (R2), and write each received word out in full.
  Below, c1 = enc(d) ^ (1u8 << i) and c2 = c1 ^ (1u8 << j) name the received words in this text
  only: inside the asserts write them out in full.
                                                                                  clause
  1. For enc(d): the par, syn and data facts of the Clean row.         R2 R4      Clean
  2. For c1: the par fact, and data of c1 with the bit syn(c1) flipped  R3 R4      Corrected
     back is d (requires d < 16, i < 8).
  3. For c2: the par and syn facts of the DoubleError row (requires   R5 R4      DoubleError
     d < 16, i < 8, j < 8, i != j).
  Checkpoints. Without step 2: "postcondition not satisfied" on the Corrected clause. With i != j
  left out of step 3's requires: "bitvector assertion not satisfied" on that assert (at i == j
  the second flip undoes the first). Without step 1's requires: "bitvector assertion not
  satisfied". With a plain assert (no `by (bit_vector)`) in step 1: "assertion failed" there.
*/
// BEGIN SPEC
proof fn secded(d: u8, i: u8, j: u8)
    requires
        d < 16,
        i < 8,
        j < 8,
        i != j,
    ensures
        dec(enc(d)) == Decoded::Clean(d),
        dec(enc(d) ^ (1u8 << i)) == Decoded::Corrected(d),
        dec(enc(d) ^ (1u8 << i) ^ (1u8 << j)) == Decoded::DoubleError,
// END SPEC
{
    assert(par(enc(d)) == 0 && syn(enc(d)) == 0 && data(enc(d)) == d) by (bit_vector)
        requires d < 16;
    assert(par(enc(d) ^ (1u8 << i)) == 1
        && data((enc(d) ^ (1u8 << i)) ^ (1u8 << syn(enc(d) ^ (1u8 << i)))) == d) by (bit_vector)
        requires d < 16, i < 8;
    // WHY: i != j is what makes two flips two errors; at i == j they cancel.
    assert(par(enc(d) ^ (1u8 << i) ^ (1u8 << j)) == 0 && syn(enc(d) ^ (1u8 << i) ^ (1u8 << j)) != 0)
        by (bit_vector)
        requires d < 16, i < 8, j < 8, i != j;
}

/* SKELETON · decode
  Exec code cannot call spec fns, but exec >> & ^ | are the spec operators: write each helper's body
  again, with bit(c, k) spelled (c >> k) & 1, and the ensures follows by unfolding (R7).
  1. The eight bits of c as lets, then s (syn's body) and p (par's body).                    R7
  2. Before 1u8 << s, a proof block with a bit_vector assert that syn(c) < 8: s mirrors syn(c),
     so the bound carries over to s.                                                          R6
  3. dec's if-chain, building the Decoded values; data of the flipped word from its own bits.  R7
  Checkpoints. Without step 2: "possible bit shift underflow/overflow" on 1u8 << s. With bit 0
  written c & 1 (equal, but not bit(c, 0)'s body (c >> 0) & 1): "postcondition not satisfied"
  on r == dec(c).
*/
// BEGIN SPEC
fn decode(c: u8) -> (r: Decoded)
    ensures
        r == dec(c),
// END SPEC
{
    let b0 = (c >> 0u8) & 1;
    let b1 = (c >> 1u8) & 1;
    let b2 = (c >> 2u8) & 1;
    let b3 = (c >> 3u8) & 1;
    let b4 = (c >> 4u8) & 1;
    let b5 = (c >> 5u8) & 1;
    let b6 = (c >> 6u8) & 1;
    let b7 = (c >> 7u8) & 1;
    let s = (b1 ^ b3 ^ b5 ^ b7) | ((b2 ^ b3 ^ b6 ^ b7) << 1u8) | ((b4 ^ b5 ^ b6 ^ b7) << 2u8);
    let p = b0 ^ b1 ^ b2 ^ b3 ^ b4 ^ b5 ^ b6 ^ b7;
    if p == 1 {
        proof {
            // WHY: the exec shift needs s < 8; only the bit-vector solver can bound syn.
            assert(syn(c) < 8) by (bit_vector);
        }
        let f = c ^ (1u8 << s);
        Decoded::Corrected(((f >> 3u8) & 1) | (((f >> 5u8) & 1) << 1u8) | (((f >> 6u8) & 1) << 2u8)
            | (((f >> 7u8) & 1) << 3u8))
    } else if s == 0 {
        Decoded::Clean(b3 | (b5 << 1u8) | (b6 << 2u8) | (b7 << 3u8))
    } else {
        Decoded::DoubleError
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The bit-vector solver (R1) checks every d, i, j at once, but it sees no enum, no `requires`
    and no `let`: dec is an if-chain on u8 helpers (R4), and each secded assert restates its
    bounds (R2, R3, R5). In decode the only new goal is the shift bound (R6).
H2. One error flips par to 1 and leaves syn = its position; two errors leave par 0 and make syn
    the XOR of two different positions, never 0. So test par first: 1 means correct (flip bit syn
    back), else syn == 0 means clean, else DoubleError.
H3. enc: position 0 is d0 ^ d1 ^ d2, position 1 is d0 ^ d1 ^ d3, position 2 is d0 ^ d2 ^ d3,
      position 4 is d1 ^ d2 ^ d3.
    dec: if par(c) == 1 { Decoded::Corrected(data(c ^ (1u8 << syn(c)))) }
         else if syn(c) == 0 { Decoded::Clean(data(c)) } else { Decoded::DoubleError }
    secded, the Corrected clause:
      assert(par(enc(d) ^ (1u8 << i)) == 1
          && data((enc(d) ^ (1u8 << i)) ^ (1u8 << syn(enc(d) ^ (1u8 << i)))) == d) by (bit_vector)
          requires d < 16, i < 8;
    decode: proof { assert(syn(c) < 8) by (bit_vector); } before let f = c ^ (1u8 << s);
*/
