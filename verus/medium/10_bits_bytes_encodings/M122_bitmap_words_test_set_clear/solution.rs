// M122 | Bitmap over words | 5-10 min | bit(x, i), word/offset split i / 64 and i % 64, Vec::set, Seq::new view, bit_vector forall
// GOAL
//   A bitmap of w.len() * 64 bits is stored in a Vec<u64> w: bitmap bit i is bit i % 64 of word
//   w[i / 64], and bit(x, i) is bit i of the word x (bit 0 is the least significant). bits_view(w)
//   is the whole bitmap as a Seq<bool>. test_bit reads bitmap bit i; set_bit and clear_bit make it
//   true / false, keep every other bit and keep the number of words. This is Linux's test_bit and
//   the non-atomic __set_bit and __clear_bit on an unsigned long array with 64-bit words: word
//   BIT_WORD(i) = i / 64, mask BIT_MASK(i) = 1 << (i % 64). No concurrency is modeled.
//
// GUIDE
//   Entries R1–R5 and worked combinations W1–W2: one per construct, each an experiment (toggle its
//   step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The three functions below have a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
spec fn bit(x: u64, i: u64) -> bool {
    (x >> i) & 1 == 1
}
// END SPEC

// BEGIN SPEC
spec fn bits_view(w: Seq<u64>) -> Seq<bool> {
    Seq::new((w.len() * 64) as nat, |i: int| bit(w[i / 64], (i % 64) as u64))
}
// END SPEC

/* SKELETON · test_bit
  1. Split the index: the word is i / 64, the offset inside it i % 64. The requires
     i < w.len() * 64 then gives i / 64 < w.len(), so the read w[i / 64] is in bounds with no
     proof.                                                                                   R1
  2. The offset as a u64, k = (i % 64) as u64: bit's index is a u64. The `% 64` by a literal
     makes k < 64 known, so an exec shift by k is safe (R2).                                  R2
  3. Return bit k of the word. Spelled exactly as bit's body, (word >> k) & 1 == 1, it needs no
     proof at all. Another spelling (a mask test, W1) needs one bit_vector assert.            R3
  Checkpoints. Shifting by i as u64 instead of the offset: "possible bit shift underflow/overflow".
  Returning a constant: "postcondition not satisfied".
*/
// BEGIN SPEC
fn test_bit(w: &Vec<u64>, i: usize) -> (r: bool)
    requires
        i < w.len() * 64,
    ensures
        r == bits_view(w@)[i as int],
// END SPEC
{
    let k = (i % 64) as u64;
    // WHY: this is bit's own body on word i / 64, so it needs no proof.
    (w[i / 64] >> k) & 1 == 1
}

/* SKELETON · set_bit
  1. Word index and offset as in test_bit; read the old word x of that index.              R1 R2
  2. The new word y: x with bit k set, x | (1u64 << k).
  3. One bit_vector assert about the new word, both facts joined with &&: bit k of y is set,
     and every other bit j < 64 of y is bit j of x (R4). Its requires, exactly two:
       hypothesis                why                                                       entry
       the definition of y       the bit-vector solver does not see the `let`                 R4
       k < 64                    for k >= 64 the bit-vector 1u64 << k is 0, and then          R4
                                 bit k of y is not set
     In spec code `|`, `<<`, `&`, `!` on a u64 stay u64 (only `-`, `+`, `*` become int), so the
     `let` is restated exactly as written.
  4. Write the word back with Vec::set (R5). The postcondition compares two views with ==, which
     the verifier proves entry by entry: entries in other words are unchanged by Vec::set, and
     the entries of word i / 64 come from step 3. No =~= and no assert forall needed.         R5
  Checkpoints. Without the bit_vector assert: "postcondition not satisfied" on the bits_view
  ensures. Without either of its two requires: "bitvector assertion not satisfied". Without the
  Vec::set: "postcondition not satisfied" on the bits_view ensures.
*/
// BEGIN SPEC
fn set_bit(w: &mut Vec<u64>, i: usize)
    requires
        i < old(w).len() * 64,
    ensures
        final(w).len() == old(w).len(),
        bits_view(final(w)@) == bits_view(old(w)@).update(i as int, true),
// END SPEC
{
    let wi = i / 64;
    let k = (i % 64) as u64;
    let x = w[wi];
    let y = x | (1u64 << k);
    // WHY: the bit-vector solver sees only these requires; without k < 64 the shift may be 0.
    assert(bit(y, k) && forall|j: u64| j < 64 && j != k ==> bit(y, j) == bit(x, j)) by (bit_vector)
        requires
            y == x | (1u64 << k),
            k < 64,
            ;
    w.set(wi, y);
}

/* SKELETON · clear_bit
  1. Word index, offset and old word x as in set_bit.                                      R1 R2
  2. The new word y: x with bit k cleared, and with the complement of the one-bit mask,
     x & !(1u64 << k).
  3. One bit_vector assert, as in set_bit: bit k of y is clear, and every other bit j < 64 of y
     is bit j of x (R4). Its requires, exactly one:
       hypothesis                why                                                       entry
       the definition of y       the bit-vector solver does not see the `let`                 R4
     No k < 64 this time: for k >= 64 bit k of any word is 0 in the bit-vector solver, so
     "bit k of y is clear" holds anyway. Adding the line does no harm.
  4. Write the word back with Vec::set, as in set_bit.                                        R5
  Checkpoints. Without the bit_vector assert: "postcondition not satisfied" on the bits_view
  ensures. Without its requires: "bitvector assertion not satisfied".
*/
// BEGIN SPEC
fn clear_bit(w: &mut Vec<u64>, i: usize)
    requires
        i < old(w).len() * 64,
    ensures
        final(w).len() == old(w).len(),
        bits_view(final(w)@) == bits_view(old(w)@).update(i as int, false),
// END SPEC
{
    let wi = i / 64;
    let k = (i % 64) as u64;
    let x = w[wi];
    let y = x & !(1u64 << k);
    assert(!bit(y, k) && forall|j: u64| j < 64 && j != k ==> bit(y, j) == bit(x, j)) by (bit_vector)
        requires
            y == x & !(1u64 << k),
            ;
    w.set(wi, y);
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Bitmap bit i lives in word i / 64 at offset i % 64 (R1, R2). test_bit is bit's own formula on
    that word (R3). set_bit and clear_bit change one word and write it back with Vec::set (R5);
    W2 is the same shape with a toggle.
H2. For set_bit and clear_bit, one bit_vector assert about the new word y is the whole proof
    (R4): bit k of y is set (clear), and every other bit j < 64 of y equals bit j of the old word.
    The bitmap equality in the ensures then follows entry by entry, with nothing more to write.
H3. The key line of set_bit, after `let y = x | (1u64 << k);`:
        assert(bit(y, k) && forall|j: u64| j < 64 && j != k ==> bit(y, j) == bit(x, j)) by (bit_vector)
            requires y == x | (1u64 << k), k < 64, ;
    clear_bit: the same assert with !bit(y, k) in place of bit(y, k), and the single requires
    y == x & !(1u64 << k),
*/
