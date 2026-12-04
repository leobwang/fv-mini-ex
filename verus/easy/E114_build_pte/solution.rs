// E114 | Build a page-table entry | 2-3 min | x86-64 PTE bit layout, bool flags as if-expressions, alignment and bound as bit facts, by (bit_vector) with requires
// GOAL
//   An x86-64 page-table entry (PTE) is a u64 word. This topic's subset of its bits: P (present)
//   is bit 0, RW (writable) bit 1, US (user-accessible) bit 2, PS (2 MiB page) bit 7, NX
//   (no-execute) bit 63, and the physical address field is bits 12..51 (mask 0x000F_FFFF_FFFF_F000).
//   Bit 0 is the least significant; the pte_* spec fns below read these fields. Given a 4 KiB-
//   aligned physical address addr < 2^52 and permissions w (writable), u (user), x (executable),
//   return the present 4 KiB entry e for addr with those permissions, and every bit outside
//   {P, RW, US, NX, address} 0 (bits 3..11 and 52..62: e & 0x7FF0_0000_0000_0FF8 == 0).
//
// GUIDE
//   Entries R1–R2 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · make_pte
  1. One flag word per permission, built with an if-expression on the bool: the RW bit when w,
     the US bit when u, and the NX bit when NOT x (NX forbids execution).                     R1
  2. e is addr OR the P bit OR the three flag words.                                          W1
  3. One bit-vector assert whose fact is all seven postconditions joined with &&. It sees
     nothing outside the assert, so its `requires` restate what e and each flag word are (R1),
     and the function's two facts about addr: aligned (low 12 bits 0) and below 2^52 (R2).  R1 R2 W1
  4. Return e.
  Checkpoints. Without step 3: "postcondition not satisfied" on pte_addr(e) == addr and on
  pte_present(e). With step 3 but without any one hypothesis (a flag word, the alignment, the
  bound): "bitvector assertion not satisfied".
*/
// BEGIN SPEC
spec fn pte_present(e: u64) -> bool {
    e & 1 == 1
}

spec fn pte_rw(e: u64) -> bool {
    (e >> 1) & 1 == 1
}

spec fn pte_us(e: u64) -> bool {
    (e >> 2) & 1 == 1
}

spec fn pte_ps(e: u64) -> bool {
    (e >> 7) & 1 == 1
}

spec fn pte_nx(e: u64) -> bool {
    (e >> 63) & 1 == 1
}

spec fn pte_addr(e: u64) -> u64 {
    e & 0x000F_FFFF_FFFF_F000
}

fn make_pte(addr: u64, w: bool, u: bool, x: bool) -> (e: u64)
    requires
        addr & 0xfff == 0,
        addr < 0x10_0000_0000_0000,
    ensures
        pte_addr(e) == addr,
        pte_present(e),
        pte_rw(e) == w,
        pte_us(e) == u,
        pte_nx(e) == !x,
        !pte_ps(e),
        e & 0x7FF0_0000_0000_0FF8 == 0,
// END SPEC
{
    let rw: u64 = if w { 2 } else { 0 };
    let us: u64 = if u { 4 } else { 0 };
    let nx: u64 = if x { 0 } else { 0x8000_0000_0000_0000 };
    let e = addr | 1 | rw | us | nx;
    // WHY: the bit-vector solver sees only its own requires: not the fn's `requires`, not the lets.
    assert(pte_addr(e) == addr && pte_present(e) && pte_rw(e) == w && pte_us(e) == u
        && pte_nx(e) == !x && !pte_ps(e) && e & 0x7FF0_0000_0000_0FF8 == 0) by (bit_vector)
        requires
            e == addr | 1 | rw | us | nx,
            rw == if w { 2u64 } else { 0u64 },
            us == if u { 4u64 } else { 0u64 },
            nx == if x { 0u64 } else { 0x8000_0000_0000_0000u64 },
            addr & 0xfff == 0,
            addr < 0x10_0000_0000_0000,
    ;
    e
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. A bool becomes a bit through an if-expression that gives the bit's mask or 0 (R1). The
    ordinary solver knows nothing about | or >>, so the postconditions need the bit-vector solver.
H2. One `by (bit_vector)` assert can prove all seven clauses at once (W1). Its `requires` must say
    what e and each flag word are (R1), and restate addr & 0xfff == 0 and addr < 2^52 from the
    function's `requires` (R2). Literals in an if inside those `requires` need the u64 suffix.
H3. let rw: u64 = if w { 2 } else { 0 };
    let us: u64 = if u { 4 } else { 0 };
    let nx: u64 = if x { 0 } else { 0x8000_0000_0000_0000 };
    let e = addr | 1 | rw | us | nx;
    assert(pte_addr(e) == addr && pte_present(e) && … && e & 0x7FF0_0000_0000_0FF8 == 0) by (bit_vector)
        requires e == addr | 1 | rw | us | nx, addr & 0xfff == 0, addr < 0x10_0000_0000_0000,
            rw == if w { 2u64 } else { 0u64 }, …;
*/
