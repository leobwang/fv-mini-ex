// M144 | Little-endian loads and stores with traps | 15-20 min | Result for precise traps in spec order, bit_vector facts about lanes (lane identity, masked-value bound), byte-enable merge with variable shifts, assert forall frame over a Seq::new view
// GOAL
//   RV32I loads LW, LB and the store SB (RISC-V Unprivileged ISA 20191213; byte-addressed,
//   little-endian, no other loads or stores). The ISA sees MEM = 4096 bytes. The hardware RAM is
//   word-wide: m holds MEM / 4 = 1024 u32 words, and byte address i is lane i % 4 of word i / 4.
//   lane(x, k) is the value of bits 8k..8k+7 of x (k = 0 is the least significant byte), and
//   bytes(m@) is the sequence of byte values (each 0..255) the ISA sees. lw_spec(b, a) is the
//   little-endian value of b[a..a+4]: b[a] + 2^8 b[a+1] + 2^16 b[a+2] + 2^24 b[a+3]. sext8(x) is
//   the byte x read as signed (x - 256 when x >= 128), and signed(r) is the two's-complement value
//   of a u32 r (r if r < 2^31, else r - 2^32). Traps: the ISA leaves misaligned accesses to the
//   execution environment; this machine traps every misaligned word access (a % 4 != 0) as
//   Misaligned and reports that before AccessFault, which a word access gets when it does not fit
//   in memory (a > MEM - 4) and a byte access when a >= MEM. Implement lw (the word at a), lb (the
//   byte at a, sign-extended to 32 bits) and sb (store the low byte of v at a; every other byte
//   unchanged). Each returns exactly the trap word_trap/byte_trap gives, and a trap leaves memory
//   unchanged.
//
// GUIDE
//   Entries R1–R5 and worked combinations W1–W2, each an experiment (toggle its step, see the
//   error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The functions below have a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
const MEM: u32 = 4096;

enum Trap { Misaligned, AccessFault }

spec fn signed(x: u32) -> int {
    if x < 0x8000_0000 { x as int } else { x as int - 0x1_0000_0000 }
}

spec fn lane(x: u32, k: int) -> u32 {
    (x >> (8 * k) as u32) & 0xFF
}

spec fn bytes(w: Seq<u32>) -> Seq<nat> {
    Seq::new(4 * w.len(), |i: int| lane(w[i / 4], i % 4) as nat)
}

spec fn word_trap(a: u32) -> Option<Trap> {
    if a % 4 != 0 {
        Some(Trap::Misaligned)
    } else if a > MEM - 4 {
        Some(Trap::AccessFault)
    } else {
        None
    }
}

spec fn byte_trap(a: u32) -> Option<Trap> {
    if a >= MEM { Some(Trap::AccessFault) } else { None }
}

spec fn lw_spec(b: Seq<nat>, a: int) -> nat {
    b[a] + 0x100 * b[a + 1] + 0x1_0000 * b[a + 2] + 0x100_0000 * b[a + 3]
}

spec fn sext8(x: nat) -> int {
    if x < 0x80 { x as int } else { x as int - 0x100 }
}
// END SPEC

/* SKELETON · lw
  1. The traps, in word_trap's order: misaligned first, then out of range, each an early
     `return Err(..)`. Write the range test so that it cannot overflow.                      R1
  2. With a % 4 == 0, the bytes a .. a + 3 are lanes 0..3 of the word at index
     `(a / 4) as usize`. Return that word as it is: exec code assembles nothing.
  3. The proof is about the view. bytes(m@)[a + k] unfolds to lane(x, k) by itself, so what
     is left is a fact about the one word x: x is the sum of its four lanes, weighted by
     1, 0x100, 0x1_0000, 0x100_0000. That is a bit-vector fact, and it may name lane itself.   R3
  Checkpoints. Without step 3: "postcondition not satisfied" on the match clause (the ✘ line
  is `r.0 == lw_spec(…)`). With step 3 as a plain `assert` (no `by (bit_vector)`): "assertion
  failed" on it. With the range test written `a + 4 > MEM`: "possible arithmetic
  underflow/overflow" on it.
  Try a checkpoint on a copy of this file: `tools/check-file <copy>` verifies it as it stands.
*/
// BEGIN SPEC
fn lw(m: &Vec<u32>, a: u32) -> (r: Result<u32, Trap>)
    requires
        m.len() == MEM / 4,
    ensures
        match word_trap(a) {
            Some(t) => r == Err::<u32, Trap>(t),
            None => r is Ok && r->Ok_0 == lw_spec(bytes(m@), a as int),
        },
// END SPEC
{
    if a % 4 != 0 { return Err(Trap::Misaligned); }
    // WHY: `a + 4 > MEM` overflows u32 near 2^32; MEM - 4 is a constant.
    if a > MEM - 4 { return Err(Trap::AccessFault); }
    let x = m[(a / 4) as usize];
    // WHY: by (bit_vector) unfolds lane itself; without it the ordinary solver cannot read `>>`, `&`.
    assert(x == lane(x, 0) + 0x100 * lane(x, 1) + 0x1_0000 * lane(x, 2) + 0x100_0000 * lane(x, 3)) by (bit_vector);
    Ok(x)
}

/* SKELETON · lb
  1. One trap: out of range. A byte access is never misaligned.                               R1
  2. Lane steering: the byte is lane a % 4 of the word at index a / 4. Shift the word right by
     8 times the lane and mask 8 bits.
  3. The masked byte's bound, before step 4's `+`: nothing outside bit_vector knows it. Either
     way of holding the byte needs it: kept as a u32, the `+` of step 4 is an overflow goal;
     cast `as u8`, the cast keeps the value only if it fits (W2).                             R2
  4. Sign-extend: a byte below 0x80 is the result itself; otherwise bits 8..31 become ones. Fill
     them with `+` (the ordinary solver reads `+`, not `|`).
  Checkpoints. Without step 3: "possible arithmetic underflow/overflow" on the addition (byte
  kept as a u32), or "postcondition not satisfied" on the match clause (byte cast `as u8`). With
  the fill written with `|`: "postcondition not satisfied" on the match clause.
*/
// BEGIN SPEC
fn lb(m: &Vec<u32>, a: u32) -> (r: Result<u32, Trap>)
    requires
        m.len() == MEM / 4,
    ensures
        match byte_trap(a) {
            Some(t) => r == Err::<u32, Trap>(t),
            None => r is Ok && signed(r->Ok_0) == sext8(bytes(m@)[a as int]),
        },
// END SPEC
{
    if a >= MEM { return Err(Trap::AccessFault); }
    let x = m[(a / 4) as usize];
    let sh = 8 * (a % 4);
    let b = (x >> sh) & 0xFF;
    // WHY: outside bit_vector a masked value has no known bound, so `b + 0xFFFF_FF00` could overflow.
    assert((x >> sh) & 0xFF < 0x100) by (bit_vector);
    if b < 0x80 { Ok(b) } else { Ok(b + 0xFFFF_FF00) }
}

/* SKELETON · sb
  1. The trap before any write. Returning early leaves m as it was, so the trap arm needs
     nothing more.                                                                            W1
  2. A byte enable: read the word at index a / 4, clear lane a % 4 with a mask, OR in v's low
     byte shifted to the same lane, and `set` the word back. Name the old word and the shift
     amount; the proof needs them.
  3. The view equality, byte by byte: an `assert forall` over every index j < MEM, split on
     whether j lies in the written word (j / 4 == a / 4).                                     R5
       another word: `set` left it alone; nothing to add
       the written word: one bit-vector fact with two shift amounts, the written lane's and
       j's lane's: lane j of the new word is v's low byte if the lanes are the same, and the
       old lane otherwise. Its `requires` say what the two shift amounts can be. Spell the
       stored word out in it with typed literals (`0xFFu32 << sh`): inside bit_vector an
       untyped `0xFF << sh` is a compile error, "type annotations needed".                    R4
  Checkpoints. Without the `assert forall`: "postcondition not satisfied" on the match
  clause, with ✘ on `bytes(…) =~= bytes(…).update(…)`. Without the `requires` of the
  bit-vector fact: "bitvector assertion not satisfied".
*/
// BEGIN SPEC
fn sb(m: &mut Vec<u32>, a: u32, v: u32) -> (r: Result<(), Trap>)
    requires
        old(m).len() == MEM / 4,
    ensures
        match byte_trap(a) {
            Some(t) => r == Err::<(), Trap>(t) && final(m)@ == old(m)@,
            None => r is Ok && bytes(final(m)@) == bytes(old(m)@).update(a as int, (v & 0xFF) as nat),
        },
// END SPEC
{
    if a >= MEM { return Err(Trap::AccessFault); }
    let i = (a / 4) as usize;
    let sh = 8 * (a % 4);
    let x = m[i];
    m.set(i, (x & !(0xFFu32 << sh)) | ((v & 0xFF) << sh));
    proof {
        let ghost o = old(m)@;
        assert forall|j: int| 0 <= j < MEM implies #[trigger] bytes(m@)[j] == bytes(o).update(a as int, (v & 0xFF) as nat)[j] by {
            if j / 4 == a / 4 {
                let t = (8 * (j % 4)) as u32;
                // WHY: sh and t are let names; bit_vector sees only its own requires (E111).
                assert(((((x & !(0xFFu32 << sh)) | ((v & 0xFF) << sh)) >> t) & 0xFF)
                    == if t == sh { v & 0xFF } else { (x >> t) & 0xFF }) by (bit_vector)
                    requires sh % 8 == 0 && sh <= 24, t % 8 == 0 && t <= 24;
            }
        }
    }
    Ok(())
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Traps are early returns in the spec's order (R1). The view hides the RAM's words behind
    lane(x, k), and each proof is a bit-vector fact about one word: its lanes' sum (R3), a
    masked lane's bound (R2), a merged word's lanes (R4). sb adds an `assert forall` that
    splits the bytes into the written word and the rest (R5).
H2. lw: the word itself is the answer; prove it is the weighted sum of lane(x, 0..3) (R3).
    lb: shift by 8 * (a % 4), mask, add 0xFFFF_FF00 when the byte is >= 0x80, with the mask's
    bound for the overflow goal (R2). sb: new word = (x & !(0xFFu32 << sh)) | ((v & 0xFF) << sh);
    in the forall, the case j / 4 == a / 4 needs the merge fact for t = 8 * (j % 4), with sh
    and t multiples of 8 up to 24 (R4, R5).
H3. lw: assert(x == lane(x, 0) + 0x100 * lane(x, 1) + 0x1_0000 * lane(x, 2) + 0x100_0000 * lane(x, 3))
            by (bit_vector);
    lb: with sh = 8 * (a % 4) and b = (x >> sh) & 0xFF:
        assert((x >> sh) & 0xFF < 0x100) by (bit_vector);
    sb: assert forall|j: int| 0 <= j < MEM implies #[trigger] bytes(m@)[j]
                == bytes(o).update(a as int, (v & 0xFF) as nat)[j] by {
            if j / 4 == a / 4 { let t = (8 * (j % 4)) as u32;
                assert(((new_word_expr >> t) & 0xFF) == if t == sh { v & 0xFF } else { (x >> t) & 0xFF })
                    by (bit_vector) requires sh % 8 == 0 && sh <= 24, t % 8 == 0 && t <= 24; } }
        where o = old(m)@ (a `let ghost`) and new_word_expr is the word you stored, spelled out
        with the typed literal 0xFFu32 (an untyped 0xFF under `<<` does not compile in bit_vector).
*/
