// M148 | Split a 2 MiB page | 15-20 min | push loop with a per-entry invariant, bit_vector with requires, clear a bit and OR into an aligned field, struct-valued spec fns and bit_vector
// GOAL
//   Do what Linux's split_huge_pmd does when it builds the new page table (paging subset '4KP+2MP',
//   below). h is a present 2 MiB entry of an L2 table: P = 1, PS = 1, address bits 12..20 zero (so
//   its frame pte_frame(h) is a multiple of 512), and no bit outside the subset (pte_clean). Return
//   the 512 entries t of an L1 table that maps the same 2 MiB with 4 KiB pages: entry i is present,
//   has PS = 0, names frame pte_frame(h) + i, has h's permission (RW, US, NX), and is clean. Then
//   for every virtual address va, the 4 KiB translation through t[l1i(va)] is the 2 MiB one
//   through h (the last ensures, in walk's own formulas).
//
// GUIDE
//   Entries R1–R5 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · split_huge
  1. An empty Vec t, and one loop over a u64 counter i from 0 to 512 (i goes into the
     entry, so make it a u64: `for i in 0..512u64`).                                          R4
  2. Entry i in exec code: h with PS cleared (R1), OR i shifted into the address field
     (R2). h's address bits 12..20 are zero: that keeps i apart from the frame's bits.     R1 R2
  3. Before the push, one bit_vector assert about that entry. Its fact: present, not PS,
     clean, frame pte_frame(h) + i, and RW, US and NX equal to h's. pte_frame may appear
     in it; pte_perm, which returns a struct, may not: state its three bits instead (R3).
     Its `requires`: what the entry is, i < 512, and the facts about h it depends on.   R1 R2 R3
  4. Invariants: t.len() == i, and every entry pushed so far is right (the first forall
     of the ensures, with 512 replaced by i) (R4). Also restate the facts about h that
     step 3's `requires` names: those `requires` are goals at the assert, and inside the
     loop the function's `requires` are not known (R5).                                    R4 R5
  5. After the loop: nothing more. The last ensures (the translation) follows by itself
     from the per-entry frames: l1i(va) * 4096 + va % 4096 == va % 2^21 is arithmetic
     the solver knows.
  The order of step 3 and the push is free: the assert verifies after `t.push(e)` as well.
  Checkpoints. Without step 3: "invariant not satisfied at end of loop body" on the every-entry
  invariant. Without any one of the assert's `requires` (what e is, i < 512, the alignment, P,
  clean): "bitvector assertion not satisfied" on the assert. Without the restated facts about h:
  "requires not satisfied" on the assert's `requires` that name h (Verus may list only two).
  Without t.len() == i: "postcondition not satisfied" on `t.len() == 512` and "invariant not
  satisfied at end of loop body" on the every-entry invariant. With `pte_perm(e) == pte_perm(h)`
  inside the bit_vector fact: "unsupported for bit-vector: expression conversion Ctor(…)",
  pointing at pte_perm's definition, and the run stops before the results line.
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

// A clean entry has no bit outside the subset: every bit except P, RW, US, PS, NX and the address
// field (bits 3..6, 8..11 and 52..62) is 0.
spec fn pte_clean(e: u64) -> bool { e & 0x7FF0_0000_0000_0F78u64 == 0 }

fn split_huge(h: u64) -> (t: Vec<u64>)
    requires
        pte_present(h),
        pte_ps(h),
        h & 0x1F_F000u64 == 0,
        pte_clean(h),
    ensures
        t.len() == 512,
        forall|i: int| 0 <= i < 512 ==> {
            &&& pte_present(#[trigger] t[i]) && !pte_ps(t[i]) && pte_clean(t[i])
            &&& pte_frame(t[i]) == pte_frame(h) + i
            &&& pte_perm(t[i]) == pte_perm(h)
        },
        forall|va: nat| pte_frame(#[trigger] t[l1i(va) as int]) * 4096 + va % 4096 == pte_frame(h) * 4096 + va % 0x20_0000,
// END SPEC
{
    let mut t: Vec<u64> = Vec::new();
    for i in 0..512u64
        invariant
            t.len() == i,
            // WHY: the assert's `requires` below are goals there, and a loop does not see the
            // function's `requires`.
            pte_present(h),
            h & 0x1F_F000u64 == 0,
            pte_clean(h),
            forall|k: int| 0 <= k < i ==> {
                &&& pte_present(#[trigger] t[k]) && !pte_ps(t[k]) && pte_clean(t[k])
                &&& pte_frame(t[k]) == pte_frame(h) + k
                &&& pte_perm(t[k]) == pte_perm(h)
            },
    {
        // Entry i: PS cleared, i in address bits 12..20 (zero in h, so OR adds i to the frame).
        let e = (h & !0x80) | (i << 12);
        // WHY: pte_perm returns a struct, which bit_vector rejects; its three bits are enough.
        assert(pte_present(e) && !pte_ps(e) && pte_clean(e) && pte_frame(e) == pte_frame(h) + i
            && pte_rw(e) == pte_rw(h) && pte_us(e) == pte_us(h) && pte_nx(e) == pte_nx(h)) by (bit_vector)
            requires
                e == (h & !0x80u64) | (i << 12u64),
                i < 512u64,
                h & 0x1F_F000u64 == 0,
                pte_present(h),
                pte_clean(h),
        ;
        t.push(e);
    }
    t
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Build t with a push loop (R4), one entry per pass. W1 is the fact you need about one entry,
    on a 32-bit word; inside the loop the same kind of assert needs the facts about h restated (R5).
H2. Entry i is (h & !0x80) | (i << 12). One bit_vector assert before the push proves its
    decoders, from what the entry is, i < 512, and h's alignment, P bit and cleanness (R1, R2).
    pte_frame may appear in a bit_vector fact; pte_perm may not (R3): assert pte_rw, pte_us and
    pte_nx of the entry equal h's, and the struct equality follows.
H3. invariant t.len() == i, pte_present(h), h & 0x1F_F000u64 == 0, pte_clean(h),
        forall|k: int| 0 <= k < i ==> (the ensures' per-entry body, with k);
    the assert's fact is that body for e and i, with pte_perm(e) == pte_perm(h) written as its
    three bit equalities; its requires are e == <the entry>, i < 512u64, and the three facts
    about h in the invariant above.
*/
