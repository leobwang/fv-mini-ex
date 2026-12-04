// M150 | Share the kernel half | 15-20 min | two-range loop invariant, frame argument with #[trigger], bit_vector constant, Map insert, walk clauses from wf (no step)
// GOAL
//   Give a new process its own top (L4) table that shares the kernel: a simplified pgd_alloc
//   (PGD, "page global directory", is Linux's name for the L4 table; Linux clones the kernel
//   entries from slot pgd_index(PAGE_OFFSET), 273 by default, not 256). Paging subset '4KP+2MP',
//   as in M145. mem is physical memory as 8-byte words, kpml4 the frame
//   of the kernel's L4 table, lvl a ghost map from each page-table frame to its level (wf, below),
//   and n a frame inside mem that is not a page table (n is not in lvl). Write frame n and nothing
//   else: entries 0..255 become 0 (the user half, va < 2^47, maps nothing) and entries 256..511
//   become copies of kpml4's (the kernel half, 0xFFFF_8000_0000_0000 <= va < 2^64, is shared).
//   The model has no canonical-address check: for 2^47 <= va < 0xFFFF_8000_0000_0000 (a fault on
//   x86) walk still reads L4 entry l4i(va), and the spec says nothing about those addresses.
//   Then prove that both tables are well-formed once n is added to lvl as a level-4 table, that
//   walks from n give None in the user half and the kernel's translations in the kernel half,
//   and that walks from kpml4 have not changed.
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · new_address_space
  1. Name the memory at the start, let ghost m0 = mem@;, and the two frame bases as u64,
     base = n * 512 and kbase = kpml4 * 512 (wf bounds mem@.len() by 2^49: neither overflows).
  2. One loop, for i in 0..512u64. Word base + i gets 0 when i < 256. Otherwise read the
     kernel's word kbase + i first, then write it to base + i.
  3. Invariants. Inside the loop only the invariant is known (loop isolation):
       mem@.len() == m0.len()                         `set` and the reads need the length    R2
       base == n * 512, kbase == kpml4 * 512,         the bases and both frames in range,
       (n + 1) * 512 <= m0.len(), and the same        restated                               R3
       for kpml4
       every word outside [base, base + i) is m0's    the untouched part; it is also why the
                                                      kernel word you read is the original
                                                      (#[trigger] mem@[k] is optional: Verus
                                                      picks it by itself)                    R2
       every word k in [base, base + i) is right      one forall over the word index k, with
                                                      an `if` for the two halves; the copy
                                                      half reads m0 at kbase + (k - base)    R1
  4. After the loop, two facts, in either order. The word 0 is not present: one bit_vector
     assert about 0u64 & 0x1u64 (R4). The frame argument: one assert forall over every table f
     of lvl.insert(n as nat, 4) and every i < 512 that says what ent(mem@, f, i) is now, in
     terms of m0: a case for f == n (the two halves) and a case for f != n (unchanged). Mark
     the new memory's ent with #[trigger] (R5). W1 does steps 2-3 (with old(mem) where you write
     m0) and the bit fact for a table that maps nothing; step 1, the copy half, and R5 widened
     to the new table (the f == n case) are yours to add.
  5. The three walk clauses need nothing more: an upper-half va has l4i(va) >= 256 by itself,
     and walks from kpml4 read only frames of lvl, which the loop did not touch. So no step here
     reasons about walks or about l4i: the work is the loop and the frame argument.
  Checkpoints (rlimit = "Resource limit (rlimit) exceeded" on the function). Without the length
    invariant: "postcondition not satisfied" on `final(mem)@.len() == old(mem)@.len(),` and on
    `wf(final(mem)@, n as nat, lvl.insert(n as nat, 4)),`, "invariant not satisfied at end of
    loop body" on the untouched part, and "precondition not satisfied" on
    `mem.set((base + i) as usize, 0);`. Without `base == n * 512`: "possible arithmetic
    underflow/overflow" and "precondition not satisfied" on `mem.set((base + i) as usize, 0);`.
    Without `kbase == kpml4 * 512`: the same two on `let e = mem[(kbase + i) as usize];`, and
    rlimit. Without kpml4's range: "invariant not satisfied at end of loop body" on the written
    part and "precondition not satisfied" on `let e = mem[(kbase + i) as usize];`. Without the
    untouched part: "invariant not satisfied at end of loop body" on the written part,
    "assertion failed" on the R5 assert forall, and rlimit. Without the written part: rlimit
    only. Without the bit fact: "postcondition not satisfied" on
    `wf(final(mem)@, n as nat, lvl.insert(n as nat, 4)),` and on
    `wf(final(mem)@, kpml4 as nat, lvl.insert(n as nat, 4)),` (that map contains n, so the
    kernel table's wf covers n's zero entries too). Without the assert forall: "postcondition
    not satisfied" on `wf(final(mem)@, n as nat, lvl.insert(n as nat, 4)),` and rlimit. With an
    assert forall over the frames of lvl only (no f == n case): rlimit only. When rlimit comes
    with a named error, fix the named error first; whether rlimit also shows can change with
    small edits elsewhere in the body.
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

fn new_address_space(mem: &mut Vec<u64>, kpml4: u64, n: u64, Ghost(lvl): Ghost<Map<nat, nat>>)
    requires
        wf(old(mem)@, kpml4 as nat, lvl),
        !lvl.contains_key(n as nat),
        (n + 1) * 512 <= old(mem)@.len(),
    ensures
        final(mem)@.len() == old(mem)@.len(),
        forall|k: int| 0 <= k < old(mem)@.len() && !(n * 512 <= k < n * 512 + 512) ==> final(mem)@[k] == old(mem)@[k],
        forall|i: nat| i < 512 ==> #[trigger] ent(final(mem)@, n as nat, i) == if i < 256 { 0u64 } else { ent(old(mem)@, kpml4 as nat, i) },
        wf(final(mem)@, n as nat, lvl.insert(n as nat, 4)),
        wf(final(mem)@, kpml4 as nat, lvl.insert(n as nat, 4)),
        forall|va: nat| va < 0x8000_0000_0000 ==> walk(final(mem)@, n as nat, va) is None,
        forall|va: nat| 0xFFFF_8000_0000_0000 <= va < 0x1_0000_0000_0000_0000 ==> walk(final(mem)@, n as nat, va) == walk(old(mem)@, kpml4 as nat, va),
        forall|va: nat| walk(final(mem)@, kpml4 as nat, va) == walk(old(mem)@, kpml4 as nat, va),
// END SPEC
{
    let ghost m0 = mem@;
    let base = n * 512;
    let kbase = kpml4 * 512;
    for i in 0..512u64
        invariant
            mem@.len() == m0.len(),
            base == n * 512,
            kbase == kpml4 * 512,
            (n + 1) * 512 <= m0.len(),
            (kpml4 + 1) * 512 <= m0.len(),
            forall|k: int| 0 <= k < m0.len() && !(base <= k < base + i) ==> #[trigger] mem@[k] == m0[k],
            forall|k: int| base <= k < base + i ==> mem@[k] == if k < base + 256 { 0u64 } else { m0[kbase + (k - base)] },
    {
        if i < 256 {
            mem.set((base + i) as usize, 0);
        } else {
            let e = mem[(kbase + i) as usize];
            mem.set((base + i) as usize, e);
        }
    }
    assert(0u64 & 0x1u64 == 0u64) by (bit_vector);
    // WHY: wf's quantifiers are triggered by ent(mem, f, i). The new memory's ent unfolds to a
    // word, so nothing mentions m0's ent until this assert does, per table, case by case.
    assert forall|f: nat, i: nat| lvl.insert(n as nat, 4).contains_key(f) && i < 512 implies
        #[trigger] ent(mem@, f, i) == if f == n { if i < 256 { 0u64 } else { ent(m0, kpml4 as nat, i) } } else { ent(m0, f, i) } by {}
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Two jobs. Write the 512 words in one loop: W1 is the zero half, and the copy half reads the
    kernel's word before writing it. Then supply the two facts that let wf's quantifiers fire on
    the new memory: the word 0 is not present (R4) and the frame argument (R5).
H2. Invariants: the length (R2), the bases and both frames in range (R3), the untouched part
    (R2), and the written part over the word index k, with `if k < base + 256` choosing 0 or the
    kernel's word (R1). After the loop, the R5 assert forall ranges over lvl.insert(n as nat, 4),
    not lvl: without a case for f == n, wf(final(mem)@, n as nat, ..) has nothing to fire on for
    the new table's entries.
H3. invariant
        forall|k: int| base <= k < base + i ==> mem@[k] == if k < base + 256 { 0u64 } else { m0[kbase + (k - base)] },
    after the loop:
    assert forall|f: nat, i: nat| lvl.insert(n as nat, 4).contains_key(f) && i < 512 implies
        #[trigger] ent(mem@, f, i) == if f == n { if i < 256 { 0u64 } else { ent(m0, kpml4 as nat, i) } } else { ent(m0, f, i) } by {}
*/
