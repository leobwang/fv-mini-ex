// E120 | End-around carry | 1-3 min | widening to u32, narrowing as u16 when it fits, if on the sum, spec fn over int, one's-complement add (RFC 1071)
// GOAL
//   The Internet checksum (RFC 1071; IPv4, TCP and UDP use it) adds 16-bit words in one's
//   complement: when a + b exceeds 0xFFFF, the carry out of bit 15 (worth 2^16) is not dropped but
//   added back in at bit 0, so the sum is a + b - 2^16 + 1 = a + b - 0xFFFF (the end-around
//   carry). The frozen spec fn oc_add(a, b) states this over int; for words a, b <= 0xFFFF the
//   result is again at most 0xFFFF. Implement oc_add_exec: for u16 words a and b, return the u16
//   r with r == oc_add(a, b). Subset: the addition of two words only (no buffer, no final
//   complement). oc_add is this topic's one's-complement addition; later problems reuse it.
//
// GUIDE
//   Entries R1–R3 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · oc_add_exec
  1. Add in a wider type: widen both words to u32 and add them. The sum s is at most 0x1FFFE,
     which fits in u32, so there is no overflow.                                              R1
  2. Follow the spec's case split with an exec if on s: the carry case s > 0xFFFF, and the
     rest.                                                                                    R3
  3. In the carry case subtract 0xFFFF (the carry 2^16 removed, 1 added back): the condition
     makes the subtraction safe and leaves a value <= 0xFFFF. In the other case s itself is
     <= 0xFFFF. Either way cast the value back with `as u16`, which is exact because it fits.  R2
  Checkpoints. Adding a + b in u16 (no widening): "possible arithmetic underflow/overflow" on the
  addition. Without the if (always s as u16): "postcondition not satisfied", with the note
  "value may be out of range of the target type". Without the if the other way (always
  (s - 0xFFFF) as u16): "possible arithmetic underflow/overflow" on the subtraction, and
  "postcondition not satisfied". Subtracting 0x10000 (dropping the carry instead of adding it
  back), or testing s >= 0xFFFF: "postcondition not satisfied".
*/
// BEGIN SPEC
spec fn oc_add(a: int, b: int) -> int {
    if a + b > 0xFFFF { a + b - 0xFFFF } else { a + b }
}

fn oc_add_exec(a: u16, b: u16) -> (r: u16)
    ensures
        r as int == oc_add(a as int, b as int),
// END SPEC
{
    // WHY: a + b in u16 can overflow; in u32 the sum is at most 0x1FFFE.
    let s: u32 = a as u32 + b as u32;
    if s > 0xFFFF { (s - 0xFFFF) as u16 } else { s as u16 }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. a + b does not fit in u16, so add in u32 (R1), then bring the result back into range, as W1
    does for addition mod 251 on bytes.
H2. One exec if on the u32 sum mirrors the if in oc_add (R3). In each branch the value is at
    most 0xFFFF, so `as u16` keeps it exactly (R2). The carry case subtracts 0xFFFF, not 0x10000.
H3. let s: u32 = a as u32 + b as u32;
    then: if s > 0xFFFF { (s - 0xFFFF) as u16 } else { … }
*/
