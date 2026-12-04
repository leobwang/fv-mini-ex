// H069 | Table-driven CRC-32 | 45-90 min | GF(2) linearity by bit_vector, induction over a front-peeled recursion, variable-width masks, table built by nested loops, table lookup by a masked byte
// GOAL
//   CRC-32/ISO-HDLC (the CRC of zlib, PNG and Ethernet), one byte per step with a 256-entry table,
//   as zlib computes it. The register c is a u32; bit 0 is its least significant bit, and bits are
//   consumed LSB first. The spec is M131's, unchanged: crc_step(c) shifts c right by one and, if
//   the bit shifted out was 1, xors the reflected polynomial 0xEDB88320; crc_bits(c, k) is k steps,
//   the first step applied first; crc_byte(c, b) xors the byte b into the low 8 bits of c, then
//   takes 8 steps; crc_raw(c, s) is crc_byte for each byte of s in order; crc32(s) is crc_raw from
//   0xFFFFFFFF, then xor 0xFFFFFFFF. Check value (given, proved): crc32("123456789") == 0xCBF43926.
//   1. lemma_table_step, for every table width k < 32: k steps from c equal k steps from the low
//      k bits of c, xor c >> k. The mask of the low k bits is sub(1u32 << k, 1), where sub(a, b)
//      is a - b computed in u32. (k < 32 only keeps k to real table widths; it is not needed for
//      the shift: spec code has no shift check, and bit_vector takes 1u32 << 32 to be 0.)
//   2. make_table: t[i] == crc_bits(i, 8) for every i < 256.
//   3. crc32_table: crc32(data@) with one lookup per byte, c = t[(c ^ b) & 0xFF] ^ (c >> 8).
//
// GUIDE
//   Entries R1–R6 and worked combinations W1–W3: one per construct, each an experiment (toggle
//   its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The lemma and the two functions below have a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
spec fn crc_step(c: u32) -> u32 {
    if c & 1 == 1 { (c >> 1) ^ 0xEDB8_8320 } else { c >> 1 }
}

spec fn crc_bits(c: u32, k: nat) -> u32
    decreases k,
{
    if k == 0 { c } else { crc_bits(crc_step(c), (k - 1) as nat) }
}

spec fn crc_byte(c: u32, b: u8) -> u32 {
    crc_bits(c ^ (b as u32), 8)
}

spec fn crc_raw(c: u32, s: Seq<u8>) -> u32
    decreases s.len(),
{
    if s.len() == 0 { c } else { crc_byte(crc_raw(c, s.drop_last()), s.last()) }
}

spec fn crc32(s: Seq<u8>) -> u32 {
    crc_raw(0xFFFF_FFFF, s) ^ 0xFFFF_FFFF
}

proof fn crc32_check_value()
    ensures
        crc32(seq![0x31u8, 0x32u8, 0x33u8, 0x34u8, 0x35u8, 0x36u8, 0x37u8, 0x38u8, 0x39u8]) == 0xCBF4_3926u32,
        crc32(Seq::<u8>::empty()) == 0u32,
{
    assert(crc32(seq![0x31u8, 0x32u8, 0x33u8, 0x34u8, 0x35u8, 0x36u8, 0x37u8, 0x38u8, 0x39u8]) == 0xCBF4_3926u32) by (compute);
    assert(crc32(Seq::<u8>::empty()) == 0u32) by (compute);
}
// END SPEC

/* SKELETON · lemma_table_step
  The count k is a variable. bit_vector unfolds crc_bits only at a literal count (R1); an assert
  by (bit_vector) that mentions crc_bits(c, k) had no answer after 400 s. So the proof goes
  through three milestones, below the lemma: GF(2) linearity (k steps of an xor are the xor of
  the k steps) and "a word whose low k bits are 0 only shifts".
  1. lemma_step_xor: one step is linear, crc_step(a ^ b) == crc_step(a) ^ crc_step(b). Its body is
     one bit_vector assert of the ensures: bit_vector puts in crc_step's body by itself.       R1
  2. lemma_bits_xor: k steps are linear. Induction on k (`decreases k`): for k > 0, call
     lemma_step_xor(a, b), then lemma_bits_xor itself at the two STEPPED words and k - 1.    R2, W1
  3. lemma_high_shift: if c's low k bits are 0, then crc_bits(c, k) == c >> k. Induction on k
     again. For k > 0, name c1 = c >> 1, and get three facts in one bit_vector assert:
       crc_step(c) == c1                          bit 0 of c is 0, so the step only shifts
       c1's low k - 1 bits are 0                  the hypothesis of the recursive call
       c1 >> sub(k, 1) == c >> k                  so the call's ensures gives c >> k        R3
     Its requires, three lines (R3):
       hypothesis                       why                                          entry
       c1 == c >> 1                     bit_vector does not see the `let`            R3
       0 < k                            the branch condition; sub(k, 1) wraps at 0   R3
       c & sub(1u32 << k, 1) == 0       the lemma's own requires                     R3
     Then the recursive call at (c1, k - 1). For k == 0, c >> 0 == c needs bit_vector too.   R3
  4. lemma_table_step: split c into lo, its low k bits, and hi = c & !sub(1u32 << k, 1), the rest.
     One bit_vector assert: c == lo ^ hi, hi's low k bits are 0, and hi >> k == c >> k. Its two
     requires are the definitions of lo and hi (the shift bound k < 32 is not needed there). R5
     Then lemma_bits_xor(lo, hi, k as nat) and lemma_high_shift(hi, k). Keep lo first in both
     the split and the call, as in the ensures: the ordinary solver does not know that xor
     commutes, so with hi first (c == hi ^ lo, lemma_bits_xor(hi, lo, …)) the two sides come out
     in the other order. That order also works if you then name the crc_bits term with a `let`
     and swap the sides with one bit_vector assert (optional).                               R4
  Checkpoints. Without the bit_vector assert in lemma_step_xor, or without either call in
  lemma_bits_xor: "postcondition not satisfied" there. In lemma_high_shift, without the recursive
  call or without the k == 0 assert: "postcondition not satisfied" on
  `crc_bits(c, k as nat) == c >> k`; without any one of the three requires: "bitvector assertion
  not satisfied". In lemma_table_step, without either requires of the split: "bitvector
  assertion not satisfied"; without either milestone call, or with hi first in the split and
  the call and no swap: "postcondition not satisfied" on the ensures.
*/
// BEGIN SPEC
proof fn lemma_table_step(c: u32, k: u32)
    requires
        k < 32,
    ensures
        crc_bits(c, k as nat) == crc_bits(c & sub(1u32 << k, 1), k as nat) ^ (c >> k),
// END SPEC
{
    let lo = c & sub(1u32 << k, 1);
    let hi = c & !sub(1u32 << k, 1);
    assert(c == lo ^ hi && hi & sub(1u32 << k, 1) == 0 && hi >> k == c >> k) by (bit_vector)
        requires
            lo == c & sub(1u32 << k, 1),
            hi == c & !sub(1u32 << k, 1),
        ;
    // WHY: lo first, as in the ensures: the call then gives crc_bits(lo, k) ^ crc_bits(hi, k), in
    // the ensures' order. With (hi, lo) the sides come out swapped, and the ordinary solver does
    // not know that xor commutes (R4).
    lemma_bits_xor(lo, hi, k as nat);
    lemma_high_shift(hi, k);
}

// MILESTONE (optional: change or delete)
proof fn lemma_step_xor(a: u32, b: u32)
    ensures
        crc_step(a ^ b) == crc_step(a) ^ crc_step(b),
{
    assert(crc_step(a ^ b) == crc_step(a) ^ crc_step(b)) by (bit_vector);
}

// MILESTONE (optional: change or delete)
proof fn lemma_bits_xor(a: u32, b: u32, k: nat)
    ensures
        crc_bits(a ^ b, k) == crc_bits(a, k) ^ crc_bits(b, k),
    decreases k,
{
    if k > 0 {
        lemma_step_xor(a, b);
        lemma_bits_xor(crc_step(a), crc_step(b), (k - 1) as nat);
    }
}

// MILESTONE (optional: change or delete)
proof fn lemma_high_shift(c: u32, k: u32)
    requires
        k < 32,
        c & sub(1u32 << k, 1) == 0,
    ensures
        crc_bits(c, k as nat) == c >> k,
    decreases k,
{
    if k > 0 {
        let c1 = c >> 1;
        assert(crc_step(c) == c1 && c1 & sub(1u32 << sub(k, 1), 1) == 0 && c1 >> sub(k, 1) == c >> k) by (bit_vector)
            requires
                c1 == c >> 1,
                0 < k,
                c & sub(1u32 << k, 1) == 0,
            ;
        lemma_high_shift(c1, (k - 1) as u32);
    } else {
        assert(c >> 0u32 == c) by (bit_vector);
    }
}

/* SKELETON · make_table
  1. An empty Vec t, and an outer loop for n in 0..256u32 that pushes one entry per pass.
     Its invariants (M037's "every entry pushed so far is right"):                            W2
       t.len() == n                               where the next push lands
       forall|i: int| 0 <= i < n ==> t[i] == …    the entries so far, the ensures with 256 → n
  2. In the body: c = n, then M131's inner loop, for k in 0..8u32, one crc_step per pass with
     crc_step's own `if` (c & 1 == 1) and its own expressions. Its invariant is remaining work,
     crc_bits(c, (8 - k) as nat) == crc_bits(n, 8).                                          W2
     The inner loop does not modify t or n, so the outer facts about them are known again after
     it, with nothing restated. Then push c.
  Checkpoints. Without the inner invariant: "invariant not satisfied at end of loop body" on the
  outer forall invariant. With the done-work form c == crc_bits(n, k as nat) instead: the same
  error on that inner invariant. Without `t.len() == n`: the error on the forall invariant, and
  "postcondition not satisfied" on `t.len() == 256`. Without the forall invariant:
  "postcondition not satisfied" on the forall ensures.
*/
// BEGIN SPEC
fn make_table() -> (t: Vec<u32>)
    ensures
        t.len() == 256,
        forall|i: int| 0 <= i < 256 ==> t[i] == crc_bits(i as u32, 8),
// END SPEC
{
    let mut t: Vec<u32> = Vec::new();
    for n in 0..256u32
        invariant
            t.len() == n,
            forall|i: int| 0 <= i < n ==> t[i] == crc_bits(i as u32, 8),
    {
        let mut c = n;
        for k in 0..8u32
            invariant
                crc_bits(c, (8 - k) as nat) == crc_bits(n, 8),
        {
            if c & 1 == 1 {
                c = (c >> 1) ^ 0xEDB8_8320;
            } else {
                c = c >> 1;
            }
        }
        t.push(c);
    }
    t
}

/* SKELETON · crc32_table
  1. The register c: u32 = 0xFFFF_FFFF and a loop for i in 0..data.len(), with M131's outer
     invariant (c is crc_raw from 0xFFFF_FFFF of data@.subrange(0, i as int)). Inside the loop
     the requires about t are not known (loop isolation): restate both in the invariant.      W3
  2. In the body: unfold crc_raw one byte on the longer prefix (M037's `=~=` step). Then
     b = data[i], x = c ^ (b as u32) and idx = x & 0xFF.
  3. In a proof block, lemma_table_step(x, 8): crc_byte(c, b) is crc_bits(x, 8), and the lemma
     rewrites that as crc_bits(x & sub(1u32 << 8, 1), 8) ^ (x >> 8).
  4. One bit_vector assert of three facts that tie the lemma's terms to the code's (R6, R5):
       idx < 256                                  for the index goal of t[idx as usize]       R6
       idx == x & sub(1u32 << 8u32, 1)            the lemma's mask is the code's 0xFF
       x >> 8u32 == c >> 8u32                     b touches only the low 8 bits
     Its requires, two lines (R3):
       hypothesis                       why                                          entry
       x == c ^ (b as u32)              bit_vector does not see the `let`            R3
       idx == x & 0xFF                  the same, for idx                            R3
  5. c = t[idx as usize] ^ (c >> 8): the requires' forall fires at t[idx as usize] (R6). After
     the loop, turn the full prefix into data@ (`=~=`) and return c ^ 0xFFFF_FFFF.
  Checkpoints. Without the restated t.len() == 256: "precondition not satisfied" on
  t[idx as usize]. Without the restated forall, the unfold step, the lemma call, or the
  x >> 8 / mask facts: "invariant not satisfied at end of loop body" on the crc_raw invariant.
  Without idx < 256: that error and "precondition not satisfied" on t[idx as usize]. Without
  either requires of the assert: "bitvector assertion not satisfied". Without the final `=~=`:
  "postcondition not satisfied" on `r == crc32(data@)`.
*/
// BEGIN SPEC
fn crc32_table(t: &Vec<u32>, data: &[u8]) -> (r: u32)
    requires
        t.len() == 256,
        forall|i: int| 0 <= i < 256 ==> t[i] == crc_bits(i as u32, 8),
    ensures
        r == crc32(data@),
// END SPEC
{
    let mut c: u32 = 0xFFFF_FFFF;
    for i in 0..data.len()
        invariant
            t.len() == 256,
            forall|j: int| 0 <= j < 256 ==> t[j] == crc_bits(j as u32, 8),
            c == crc_raw(0xFFFF_FFFF, data@.subrange(0, i as int)),
    {
        assert(data@.subrange(0, i + 1).drop_last() =~= data@.subrange(0, i as int));
        let b = data[i];
        let x = c ^ (b as u32);
        let idx = x & 0xFF;
        proof {
            lemma_table_step(x, 8);
        }
        // WHY: the lemma speaks of x & sub(1 << 8, 1) and x >> 8; the code reads t at x & 0xFF and
        // shifts c. Only bit_vector links them, and only from its own requires.
        assert(idx < 256 && idx == x & sub(1u32 << 8u32, 1) && x >> 8u32 == c >> 8u32) by (bit_vector)
            requires
                x == c ^ (b as u32),
                idx == x & 0xFF,
            ;
        c = t[idx as usize] ^ (c >> 8);
    }
    assert(data@.subrange(0, data.len() as int) =~= data@);
    c ^ 0xFFFF_FFFF
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. lemma_table_step is linearity plus a shift. Write c as hi ^ lo, lo its low k bits (R5); by
    linearity, k steps of c are k steps of hi xor k steps of lo; and hi, whose low k bits are 0,
    only shifts: k steps of hi are hi >> k == c >> k. Both facts are inductions on k (R2; W1 is
    the same pattern for rot and `|`), each resting on one bit_vector assert (R1, R3).
    make_table is W2 with crc_step for rot and 8 for 4; crc32_table is W3's loop with M131's
    crc_raw invariant and the lemma at k = 8.
H2. lemma_step_xor: one bit_vector assert. lemma_bits_xor: for k > 0, lemma_step_xor(a, b) and
    lemma_bits_xor(crc_step(a), crc_step(b), k - 1). lemma_high_shift: for k > 0, with
    c1 = c >> 1, a bit_vector assert of crc_step(c) == c1, c1's low k - 1 bits zero, and
    c1 >> sub(k, 1) == c >> k, then lemma_high_shift(c1, k - 1); for k == 0, c >> 0 == c by
    bit_vector. lemma_table_step: split as c == lo ^ hi, then both milestone calls, with lo
    first in lemma_bits_xor, so that the xor comes out in the ensures' order (else swap it, R4).
    crc32_table: x = c ^ b, idx = x & 0xFF, lemma_table_step(x, 8), and a bit_vector assert of
    idx < 256, idx == x & sub(1u32 << 8u32, 1) and x >> 8 == c >> 8.
H3. lemma_table_step:
      let lo = c & sub(1u32 << k, 1);  let hi = c & !sub(1u32 << k, 1);
      assert(c == lo ^ hi && hi & sub(1u32 << k, 1) == 0 && hi >> k == c >> k) by (bit_vector)
          requires lo == c & sub(1u32 << k, 1), hi == c & !sub(1u32 << k, 1);
      lemma_bits_xor(lo, hi, k as nat);  lemma_high_shift(hi, k);
    lemma_high_shift, k > 0:
      let c1 = c >> 1;
      assert(crc_step(c) == c1 && c1 & sub(1u32 << sub(k, 1), 1) == 0 && c1 >> sub(k, 1) == c >> k)
          by (bit_vector) requires c1 == c >> 1, 0 < k, c & sub(1u32 << k, 1) == 0;
      lemma_high_shift(c1, (k - 1) as u32);
    make_table: invariant t.len() == n, forall|i: int| 0 <= i < n ==> t[i] == crc_bits(i as u32, 8);
      inner: invariant crc_bits(c, (8 - k) as nat) == crc_bits(n, 8)
    crc32_table body: assert(data@.subrange(0, i + 1).drop_last() =~= data@.subrange(0, i as int));
      let b = data[i]; let x = c ^ (b as u32); let idx = x & 0xFF;
      proof { lemma_table_step(x, 8); }
      assert(idx < 256 && idx == x & sub(1u32 << 8u32, 1) && x >> 8u32 == c >> 8u32) by (bit_vector)
          requires x == c ^ (b as u32), idx == x & 0xFF;
      c = t[idx as usize] ^ (c >> 8);
*/
