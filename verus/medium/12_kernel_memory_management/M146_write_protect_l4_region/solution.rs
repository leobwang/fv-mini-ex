// M146 | Write-protect 512 GiB with one bit | 8-12 min | bit clear, bit_vector field preservation, Vec::set, assert forall frame step, permission AND
// GOAL
//   Make the 512 GiB region under one user-half L4 (PML4) entry read-only by clearing that
//   entry's RW bit (bit 1), as a kernel does to write-protect a whole region with one write. The
//   paging model is M145's: mem is physical memory as 8-byte words, cr3 the frame number of the
//   L4 table, lvl the ghost map from each page-table frame to its level (wf), and i < 256 the L4
//   entry to change (entries 0..255 map the lower half va < 2^47, 512 GiB each). The word at
//   cr3*512 + i becomes its old value with RW cleared (& !2) and no other word changes. Keep wf
//   and prove the effect on every va < 2^47: walk is ro(the old walk) when l4i(va) == i, where ro
//   keeps pa, u and x and sets w = false, and walk is unchanged otherwise. The model assumes
//   CR0.WP = 1, as Linux sets it: with WP = 0 the CPU ignores RW for supervisor-mode writes.
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · write_protect_l4
  1. The slot k = cr3 * 512 + i (wf puts table cr3 inside mem, so this cannot overflow). As in
     M145, assert(k < mem.len()); before reading e = mem[k as usize], so the usize cast is exact
     (measured: this exercise verifies without it too; keep it anyway, see Traps).           M145 R3
  2. Write e with RW cleared: mem.set(k as usize, e & !2). Nothing else is written, so the first
     ensures clause holds as it stands.                                                           R1
  3. One bit_vector fact about e & !2: RW is now 0, and every other field of an L4 entry that
     walk or wf reads is the same as in e. Which fields those are, read off walk and wf (H2
     lists them). Put the u64 suffix on every literal. The fact may come before or after the
     write: the order is free.                                                                    R1
  4. The frame step, built from R2's assert forall over (f, j) with j < 512 and trigger
     ent(mem@, f, j). R2 leaves the written entry out, which is right there because the write
     lies outside the quantified table. Here the written entry sits in table cr3, which wf
     quantifies over: decide what the frame step must say about that entry too (Traps).           R2
  5. Nothing more: the walk clause follows by itself. A lower table has level 3, 2 or 1, never
     4, so it is never cr3 and none of its entries changed; at L4 the AND of RW over the
     levels (M145 R5) makes w false for everything below entry i.
  Checkpoints. Without the bit fact: "postcondition not satisfied" on
  `wf(final(mem)@, cr3 as nat, lvl)` and on the walk clause `forall|va: nat| …`. Without the frame
  step, or with R2's form unchanged (the written entry excluded): "postcondition not satisfied" on
  `wf(final(mem)@, cr3 as nat, lvl)`. Without `j < 512` in the frame step: "assertion failed" on
  the assert forall itself.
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

// A translation made read-only: the same physical address, user and execute rights; no write.
spec fn ro(t: Option<Tr>) -> Option<Tr> {
    match t {
        Some(t) => Some(Tr { pa: t.pa, perm: Perm { w: false, u: t.perm.u, x: t.perm.x } }),
        None => None,
    }
}

fn write_protect_l4(mem: &mut Vec<u64>, cr3: u64, i: u64, Ghost(lvl): Ghost<Map<nat, nat>>)
    requires
        wf(old(mem)@, cr3 as nat, lvl),
        i < 256,
    ensures
        final(mem)@ == old(mem)@.update(cr3 * 512 + i, old(mem)@[cr3 * 512 + i] & !2u64),
        wf(final(mem)@, cr3 as nat, lvl),
        forall|va: nat| va < 0x8000_0000_0000 ==> #[trigger] walk(final(mem)@, cr3 as nat, va) ==
            if l4i(va) == i { ro(walk(old(mem)@, cr3 as nat, va)) } else { walk(old(mem)@, cr3 as nat, va) },
// END SPEC
{
    let k = cr3 * 512 + i;
    // WHY: as in M145, comparing with the Vec's length makes `k as usize` exact (a 32-bit usize
    // is possible). This exercise happens to verify without it; a read elsewhere may not.
    assert(k < mem.len());
    let e = mem[k as usize];
    mem.set(k as usize, e & !2);
    // WHY: `&` means nothing outside bit_vector. List every field walk and wf read, not only RW:
    // P and the address keep wf's table links, US and NX the permissions (PS matters only at L2).
    assert(e & !2u64 & 0x1u64 == e & 0x1u64 && e & !2u64 & 0x2u64 == 0u64 && e & !2u64 & 0x4u64 == e & 0x4u64
        && e & !2u64 & 0x8000_0000_0000_0000u64 == e & 0x8000_0000_0000_0000u64
        && e & !2u64 & 0x000F_FFFF_FFFF_F000u64 == e & 0x000F_FFFF_FFFF_F000u64) by (bit_vector);
    // WHY: wf(final) quantifies over ent(new mem, f, j), and wf(old) fires only on ent(old mem, ..).
    // This links the two for every entry. The written one is in table cr3, inside wf's range, so
    // it gets its own branch, also through the old entry: with `e` there the proof is fragile.
    assert forall|f: nat, j: nat| j < 512 implies #[trigger] ent(mem@, f, j) ==
        if f == cr3 && j == i { ent(old(mem)@, f, j) & !2u64 } else { ent(old(mem)@, f, j) } by {}
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Read the entry, clear RW with `e & !2` and write it back (R1). The work is proving that wf
    survives the write: a bit fact about the new word (R1) and a frame step for memory (R2).
H2. The bit fact covers every field wf and walk read in an L4 entry: P (0x1), RW (0x2, now 0),
    US (0x4), NX (bit 63) and the address field (0x000F_FFFF_FFFF_F000), each `e & !2u64 & m ==
    e & m`. PS (0x80) can be left out: walk and wf read it only at L2. The frame step is R2's assert forall with trigger ent(mem@, f, j), but its antecedent
    does not exclude the written entry: an `if` describes that one through ent(old(mem)@, f, j).
H3. assert(e & !2u64 & 0x1u64 == e & 0x1u64 && e & !2u64 & 0x2u64 == 0u64 && … ) by (bit_vector);
    assert forall|f: nat, j: nat| j < 512 implies #[trigger] ent(mem@, f, j) ==
        if f == cr3 && j == i { ent(old(mem)@, f, j) & !2u64 } else { ent(old(mem)@, f, j) } by {}
*/
