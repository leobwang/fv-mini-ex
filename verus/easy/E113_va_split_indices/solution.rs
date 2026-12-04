// E113 | Split a virtual address | 2-3 min | x86-64 4-level paging, page-table indices, >> and & instead of / and %, by (bit_vector) with requires, spec fn inside bit_vector
// GOAL
//   x86-64 4-level paging with 4 KiB pages reads a virtual address va (a u64) as four 9-bit table
//   indices and a 12-bit page offset: bits 47..39 index the PML4 (level 4), 38..30 the PDPT
//   (level 3), 29..21 the PD (level 2), 20..12 the PT (level 1), and bits 11..0 are the byte
//   offset in the page. The spec defines them arithmetically: l4i(va) = (va / 2^39) % 512,
//   l3i(va) = (va / 2^30) % 512, l2i(va) = (va / 2^21) % 512, l1i(va) = (va / 2^12) % 512 and
//   offset(va) = va % 4096. Return all five, computed with >> and & as a kernel does. / and %
//   (and checked_div, checked_rem and their _euclid forms) are banned: with them the spec's own
//   formulas verify with no proof at all.
// BANNED: /, %, checked_div, checked_rem, checked_div_euclid, checked_rem_euclid
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · split_va
  1. The five fields, each with a shift and a mask (0x1ff = 2^9 - 1 keeps 9 bits, one table
     index; 0xfff = 2^12 - 1 keeps the 12 offset bits):
       l4 = (va >> 39) & 0x1ff,  l3 = (va >> 30) & 0x1ff,  l2 = (va >> 21) & 0x1ff,
       l1 = (va >> 12) & 0x1ff,  off = va & 0xfff.
  2. The verifier knows nothing about the values of >> and &. Prove all five postconditions in
     ONE bit_vector assert, a conjunction of `field == spec fn of va`. The spec fns l4i … offset
     may appear inside it: the solver unfolds them (R1). Its `requires` says what each field is,
     one line per field (R2): the solver does not see the `let` lines above it.            R1 R2
  3. Return (l4, l3, l2, l1, off).
  Checkpoints. Without the step 2 assert: "postcondition not satisfied" on the ensures clauses
  (the first two are reported, with a ✘ tree for r.0 … r.3). Step 2 without one of its
  `requires` lines: "bitvector assertion not satisfied".
*/
// BEGIN SPEC
spec fn l4i(va: u64) -> nat { (va as nat / 0x80_0000_0000) % 512 }  // PML4 index: bits 47..39
spec fn l3i(va: u64) -> nat { (va as nat / 0x4000_0000) % 512 }  // PDPT index: bits 38..30
spec fn l2i(va: u64) -> nat { (va as nat / 0x20_0000) % 512 }  // PD index: bits 29..21
spec fn l1i(va: u64) -> nat { (va as nat / 0x1000) % 512 }  // PT index: bits 20..12
spec fn offset(va: u64) -> nat { va as nat % 0x1000 }  // byte in the 4 KiB page: bits 11..0

fn split_va(va: u64) -> (r: (u64, u64, u64, u64, u64))
    ensures
        r.0 == l4i(va),
        r.1 == l3i(va),
        r.2 == l2i(va),
        r.3 == l1i(va),
        r.4 == offset(va),
// END SPEC
{
    let l4 = (va >> 39) & 0x1ff;
    let l3 = (va >> 30) & 0x1ff;
    let l2 = (va >> 21) & 0x1ff;
    let l1 = (va >> 12) & 0x1ff;
    let off = va & 0xfff;
    // WHY: the bit-vector solver sees only the assert's own `requires`, not the `let` lines.
    assert(l4 == l4i(va) && l3 == l3i(va) && l2 == l2i(va) && l1 == l1i(va) && off == offset(va))
        by (bit_vector)
        requires
            l4 == (va >> 39) & 0x1ff,
            l3 == (va >> 30) & 0x1ff,
            l2 == (va >> 21) & 0x1ff,
            l1 == (va >> 12) & 0x1ff,
            off == va & 0xfff,
    ;
    (l4, l3, l2, l1, off)
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Five `let` lines (one shift and one mask each), one bit_vector assert, and the return. Outside
    `by (bit_vector)` the verifier knows nothing about >> or & (R1).
H2. Assert l4 == l4i(va) && … && off == offset(va) by (bit_vector): the spec fns may be named
    inside, and their / and % by a constant are bit-vector operations too (R1). The assert's
    `requires` names every field (R2).
H3. assert(l4 == l4i(va) && l3 == l3i(va) && l2 == l2i(va) && l1 == l1i(va) && off == offset(va))
        by (bit_vector)
        requires
            l4 == (va >> 39) & 0x1ff,
            l3 == (va >> 30) & 0x1ff,
            l2 == (va >> 21) & 0x1ff,
            l1 == (va >> 12) & 0x1ff,
            off == va & 0xfff,
    ;
*/
