// M145 | Translate a virtual address | 15-20 min | page-table walk, bit_vector index bridge, u64 as usize indexing, Option ensures, permission AND
// GOAL
//   Do in exec code what the x86-64 MMU does (paging subset '4KP+2MP': 4 levels of 512-entry
//   tables, 4 KiB pages, 2 MiB pages at L2). mem is physical memory as 8-byte words, cr3 the frame
//   number of the top (L4) table, va a lower-half virtual address (< 2^47), and lvl a ghost map
//   from each page-table frame to its level (wf, below). Return Some((pa, w, u, x)), the physical
//   address and the write/user/execute permission, exactly when walk(mem@, cr3, va) is that
//   translation, and None exactly when walk gives None. Use shifts and masks, as the MMU does.
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · translate
  Follow walk level by level: L4, L3, L2, then L1 unless the L2 entry has PS set. At each level:
  1. The table index by shift and mask, (va >> 39) & 0x1ff at L4 (then >> 30, >> 21, >> 12), and
     one bit_vector assert that it equals the spec's index, l4i(va) = (va / 2^39) % 512.      R1
  2. Read entry i of table f as mem[(f * 512 + i) as usize]. The index is below mem@.len() by wf
     ((f + 1) * 512 <= mem@.len() for every table frame f; wf's facts about lower tables fire
     by themselves). Before the FIRST read, also assert the index is below mem.len(), so that
     the usize cast is exact.                                                                 R3
  3. P = 0: return None.                                                                      R4
  4. The next table's frame: (e & 0x000F_FFFF_FFFF_F000) >> 12, the same text as pte_frame.
  5. The permission: AND RW, AND US, AND (NX == 0) over every entry read.                     R5
  6. At the leaf (L2 with PS = 1, else L1): pa = frame * 4096 + offset. A bit_vector bound,
     frame < 2^40, for the multiplication (R2); a bit_vector bridge for the offset, va & 0x1f_ffff
     == va % 2^21 for a 2 MiB page or va & 0xfff == va % 4096 for a 4 KiB page (R1).
  Checkpoints. Without the L4 index bridge: "possible arithmetic underflow/overflow" on
  `cr3 * 512 + i4` and "assertion failed" on the mem.len() assert; without a lower level's bridge:
  overflow and "precondition not satisfied" on that level's read. Without the mem.len() assert:
  "postcondition not satisfied" at the first `return None`, and overflow on `f3 * 512`, the
  product inside the L3 read's index `f3 * 512 + i3`. Without a frame bound: overflow on
  `frame * 4096` (at the 2 MiB leaf a second one on the whole sum `frame * 4096 + offset`).
  Without an offset bridge: "postcondition not satisfied" and overflow on the pa sum.
*/
// BEGIN SPEC
// ---- Paging model 'x86-64 4KP+2MP' (the same text in every page-table problem of this topic) ----
// Entry bits: P = bit 0, RW = bit 1, US = bit 2, PS = bit 7 (read at L2 only), NX = bit 63,
// address = bits 12..51. The frame number of an entry is its address >> 12. A 2 MiB entry has
// address bits 12..20 zero (wf), so its frame is a multiple of 512: x86 reads its address from
// bits 21..51 (bit 12 is PAT, bits 13..20 reserved), which here is the same number.
spec fn pte_present(e: u64) -> bool { e & 0x1u64 != 0 }
spec fn pte_rw(e: u64) -> bool { e & 0x2u64 != 0 }
spec fn pte_us(e: u64) -> bool { e & 0x4u64 != 0 }
spec fn pte_ps(e: u64) -> bool { e & 0x80u64 != 0 }
spec fn pte_nx(e: u64) -> bool { e & 0x8000_0000_0000_0000u64 != 0 }
spec fn pte_frame(e: u64) -> nat { ((e & 0x000F_FFFF_FFFF_F000u64) >> 12u64) as nat }

// Table indices of a virtual address: PML4 (L4), PDPT (L3), PD (L2), PT (L1).
spec fn l4i(va: nat) -> nat { (va / 0x80_0000_0000) % 512 }
spec fn l3i(va: nat) -> nat { (va / 0x4000_0000) % 512 }
spec fn l2i(va: nat) -> nat { (va / 0x20_0000) % 512 }
spec fn l1i(va: nat) -> nat { (va / 0x1000) % 512 }

// Physical memory is a flat sequence of 8-byte words; frame f holds table words f*512 .. f*512+511.
spec fn ent(mem: Seq<u64>, f: nat, i: nat) -> u64 { mem[(f * 512 + i) as int] }

pub struct Perm { pub w: bool, pub u: bool, pub x: bool }
pub struct Tr { pub pa: nat, pub perm: Perm }

spec fn pte_perm(e: u64) -> Perm { Perm { w: pte_rw(e), u: pte_us(e), x: !pte_nx(e) } }
spec fn and_perm(a: Perm, b: Perm) -> Perm { Perm { w: a.w && b.w, u: a.u && b.u, x: a.x && b.x } }

// The MMU's walk: L4, L3, L2, then L1 unless the L2 entry is a 2 MiB page (PS = 1). None on any
// non-present entry. The permission is the AND over every level visited.
spec fn walk(mem: Seq<u64>, cr3: nat, va: nat) -> Option<Tr> {
    let e4 = ent(mem, cr3, l4i(va));
    if !pte_present(e4) { None } else {
        let e3 = ent(mem, pte_frame(e4), l3i(va));
        if !pte_present(e3) { None } else {
            let e2 = ent(mem, pte_frame(e3), l2i(va));
            let p2 = and_perm(and_perm(pte_perm(e4), pte_perm(e3)), pte_perm(e2));
            if !pte_present(e2) {
                None
            } else if pte_ps(e2) {
                Some(Tr { pa: pte_frame(e2) * 4096 + va % 0x20_0000, perm: p2 })
            } else {
                let e1 = ent(mem, pte_frame(e2), l1i(va));
                if !pte_present(e1) { None } else {
                    Some(Tr { pa: pte_frame(e1) * 4096 + va % 4096, perm: and_perm(p2, pte_perm(e1)) })
                }
            }
        }
    }
}

// Structural well-formedness. lvl maps each page-table frame to its level (cr3 is level 4); every
// table lies inside mem; every present non-leaf entry of a level-l table points to a level l-1 table;
// every 2 MiB entry (present, PS = 1, in a level-2 table) has address bits 12..20 zero.
spec fn wf(mem: Seq<u64>, cr3: nat, lvl: Map<nat, nat>) -> bool {
    &&& mem.len() <= 0x2_0000_0000_0000
    &&& lvl.contains_key(cr3) && lvl[cr3] == 4
    &&& forall|f: nat| #[trigger] lvl.contains_key(f) ==> 1 <= lvl[f] <= 4 && (f + 1) * 512 <= mem.len()
    &&& forall|f: nat, i: nat|
        lvl.contains_key(f) && 2 <= lvl[f] && i < 512 && pte_present(#[trigger] ent(mem, f, i))
            && !(lvl[f] == 2 && pte_ps(ent(mem, f, i)))
            ==> lvl.contains_key(pte_frame(ent(mem, f, i))) && lvl[pte_frame(ent(mem, f, i))] == lvl[f] - 1
    &&& forall|f: nat, i: nat|
        lvl.contains_key(f) && lvl[f] == 2 && i < 512 && pte_present(#[trigger] ent(mem, f, i))
            && pte_ps(ent(mem, f, i))
            ==> ent(mem, f, i) & 0x1F_F000u64 == 0
}

fn translate(mem: &Vec<u64>, cr3: u64, va: u64, Ghost(lvl): Ghost<Map<nat, nat>>) -> (r: Option<(u64, bool, bool, bool)>)
    requires
        wf(mem@, cr3 as nat, lvl),
        va < 0x8000_0000_0000,
    ensures
        match r {
            Some(t) => walk(mem@, cr3 as nat, va as nat) == Some(Tr { pa: t.0 as nat, perm: Perm { w: t.1, u: t.2, x: t.3 } }),
            None => walk(mem@, cr3 as nat, va as nat) is None,
        },
// END SPEC
{
    // L4: the index, read, present check.
    let i4 = (va >> 39) & 0x1ff;
    assert((va >> 39u64) & 0x1ffu64 == (va / 0x80_0000_0000u64) % 512u64) by (bit_vector);
    let k4 = cr3 * 512 + i4;
    // WHY: `k4 as usize` keeps its value only when k4 is known to fit a usize. wf bounds mem@.len(),
    // a Seq length; comparing with the Vec's length mem.len() (a usize) gives it, here and below.
    assert(k4 < mem.len());
    let e4 = mem[k4 as usize];
    if e4 & 1 == 0 { return None; }
    // L3
    let f3 = (e4 & 0x000F_FFFF_FFFF_F000) >> 12;
    let i3 = (va >> 30) & 0x1ff;
    assert((va >> 30u64) & 0x1ffu64 == (va / 0x4000_0000u64) % 512u64) by (bit_vector);
    let e3 = mem[(f3 * 512 + i3) as usize];
    if e3 & 1 == 0 { return None; }
    // L2
    let f2 = (e3 & 0x000F_FFFF_FFFF_F000) >> 12;
    let i2 = (va >> 21) & 0x1ff;
    assert((va >> 21u64) & 0x1ffu64 == (va / 0x20_0000u64) % 512u64) by (bit_vector);
    let e2 = mem[(f2 * 512 + i2) as usize];
    if e2 & 1 == 0 { return None; }
    // WHY: the permission is the AND over every level visited, not the leaf's bits.
    let w = e4 & 2 != 0 && e3 & 2 != 0 && e2 & 2 != 0;
    let u = e4 & 4 != 0 && e3 & 4 != 0 && e2 & 4 != 0;
    let x = e4 & 0x8000_0000_0000_0000 == 0 && e3 & 0x8000_0000_0000_0000 == 0 && e2 & 0x8000_0000_0000_0000 == 0;
    let f1 = (e2 & 0x000F_FFFF_FFFF_F000) >> 12;
    if e2 & 0x80 != 0 {
        // A 2 MiB page: f1 is the page's first frame, and the offset is va % 2^21.
        assert(((e2 & 0x000F_FFFF_FFFF_F000u64) >> 12u64) < 0x100_0000_0000u64) by (bit_vector);
        assert(va & 0x1f_ffffu64 == va % 0x20_0000u64) by (bit_vector);
        return Some((f1 * 4096 + (va & 0x1f_ffff), w, u, x));
    }
    // L1: a 4 KiB page.
    let i1 = (va >> 12) & 0x1ff;
    assert((va >> 12u64) & 0x1ffu64 == (va / 0x1000u64) % 512u64) by (bit_vector);
    let e1 = mem[(f1 * 512 + i1) as usize];
    if e1 & 1 == 0 { return None; }
    let f0 = (e1 & 0x000F_FFFF_FFFF_F000) >> 12;
    assert(((e1 & 0x000F_FFFF_FFFF_F000u64) >> 12u64) < 0x100_0000_0000u64) by (bit_vector);
    assert(va & 0xfffu64 == va % 0x1000u64) by (bit_vector);
    Some((f0 * 4096 + (va & 0xfff), w && e1 & 2 != 0, u && e1 & 4 != 0, x && e1 & 0x8000_0000_0000_0000 == 0))
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Write the walk out level by level, as W1 does for two levels: index (R1), read (R3), present
    check (R4). The model's spec fns are text you can copy into exec code: pte_frame's
    (e & 0x000F_FFFF_FFFF_F000) >> 12 compiles as it is.
H2. Every fact about >>, & and the masked frame comes from a bit_vector assert on u64: four index
    bridges, two offset bridges, and a frame < 2^40 bound at each leaf (R2). The only other step is
    `assert(k4 < mem.len());` before the first read (R3). Compute w, u, x as the AND over the
    entries read (R5); the 2 MiB branch returns before L1.
H3. assert((va >> 39u64) & 0x1ffu64 == (va / 0x80_0000_0000u64) % 512u64) by (bit_vector);
    assert(((e2 & 0x000F_FFFF_FFFF_F000u64) >> 12u64) < 0x100_0000_0000u64) by (bit_vector);
    assert(va & 0x1f_ffffu64 == va % 0x20_0000u64) by (bit_vector);
    2 MiB leaf: return Some((f * 4096 + (va & 0x1f_ffff), w, u, x));
*/
