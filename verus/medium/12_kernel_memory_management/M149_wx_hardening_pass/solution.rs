// M149 | W^X hardening pass | 8-12 min | for loop with Vec::set, old(t) in invariants, per-case invariants, bit_vector on OR, W^X under AND semantics
// GOAL
//   W^X ("write XOR execute") is the kernel rule that no page is both writable and executable
//   (W+X; Linux checks it with CONFIG_DEBUG_WX). t is one level-1 page table (a leaf table: each
//   entry maps one 4 KiB page): 512 x86-64 entries, with P (present) = bit 0, RW (writable) =
//   bit 1, NX (no-execute) = bit 63. In one pass, set NX in every present entry with RW = 1 and
//   NX = 0 (the spec fixes this policy: remove execute, never write), and leave every other entry
//   exactly as it was. Then no present entry of t is W+X. The pass is for level-1 tables only: it
//   does not test PS, so on a level-2 table it would also set NX in entries that point to level-1
//   tables and take execute away from every 4 KiB page below them. wx_view (already proved) says
//   why hardening the leaf entries (level-1 entries, and the 2 MiB PS = 1 entries of level-2
//   tables) is enough: the walk ANDs the permissions over the levels, so a translation is W+X only
//   if its leaf entry is.
//
// GUIDE
//   Entries R1–R6: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · enforce_wx
  wx_view is already proved: its body is empty because the verifier unfolds walk by itself (R6).
  The hole is enforce_wx.
  1. One loop, for i in 0..512, that reads e = t[i] (i is a usize: no cast needed).
  2. Invariants (their order is free):
       t.len() == 512               t is changed by the loop, so even its length is forgotten  R1
       the entries not reached yet are the originals: t[j] == old(t)[j] for i <= j < 512       R2
       the entries done are right, one invariant per case: the second and third
         postconditions, with 512 replaced by i and final(t) by t                              R3
       no entry done is W+X: the fourth postcondition, with the same replacements              R5
  3. In the body: test P = 1, RW = 1 and NX = 0 with the spec's own text (e & 0x1 != 0, …), and
     only then write e | NX with t.set. Before the write, one bit_vector assert that NX is set
     in e | NX: without it the verifier does not know what `|` does.                           R4
  4. After the loop the invariants at i = 512 are the postconditions: nothing to add.
  Checkpoints. Without the bit_vector assert: "invariant not satisfied at end of loop body" on
  the W+X invariant. Without the W+X invariant: "postcondition not satisfied" on the fourth
  postcondition. Without the untouched-entries invariant: "invariant not satisfied at end of
  loop body" on both case invariants. Without `t.len() == 512`: "precondition not satisfied" on
  `let e = t[i];` and on the `t.set(..)` line, and "postcondition not satisfied" on
  `final(t).len() == 512`.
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

// ---- W^X (write XOR execute) ----
// An entry is W^X-safe when it does not grant write (RW = 1) and execute (NX = 0) together.
spec fn wx_safe(e: u64) -> bool { !(pte_rw(e) && !pte_nx(e)) }

// Every present leaf entry (an entry of a level-1 table, or a PS = 1 entry of a level-2 table) of
// every table in lvl is W^X-safe.
spec fn leaves_wx(mem: Seq<u64>, lvl: Map<nat, nat>) -> bool {
    forall|f: nat, i: nat|
        lvl.contains_key(f) && i < 512 && pte_present(#[trigger] ent(mem, f, i))
            && (lvl[f] == 1 || (lvl[f] == 2 && pte_ps(ent(mem, f, i))))
            ==> wx_safe(ent(mem, f, i))
}

// Why hardening the leaves is enough: walk ANDs w and x over the levels, so no translation is both
// writable and executable once no leaf is. Already proved: the verifier needs no steps.
proof fn wx_view(mem: Seq<u64>, cr3: nat, lvl: Map<nat, nat>, va: nat)
    requires
        wf(mem, cr3, lvl),
        leaves_wx(mem, lvl),
    ensures
        walk(mem, cr3, va) matches Some(tr) ==> !(tr.perm.w && tr.perm.x),
{
}

// One pass over a level-1 (leaf) table t of 512 entries: every present entry that is writable and
// executable gets NX set (execute is removed, never write); every other entry is left as it is.
fn enforce_wx(t: &mut Vec<u64>)
    requires
        old(t).len() == 512,
    ensures
        final(t).len() == 512,
        forall|i: int| 0 <= i < 512 && !(pte_present(old(t)[i]) && !wx_safe(old(t)[i]))
            ==> #[trigger] final(t)[i] == old(t)[i],
        forall|i: int| 0 <= i < 512 && pte_present(old(t)[i]) && !wx_safe(old(t)[i])
            ==> #[trigger] final(t)[i] == old(t)[i] | 0x8000_0000_0000_0000u64,
        forall|i: int| 0 <= i < 512 && pte_present(#[trigger] final(t)[i]) ==> wx_safe(final(t)[i]),
// END SPEC
{
    for i in 0..512usize
        invariant
            // WHY: t is changed by the loop, so the loop forgets everything about it that the
            // invariant does not say, even its length (needed by t[i] and t.set).
            t.len() == 512,
            forall|j: int| i <= j < 512 ==> t[j] == old(t)[j],
            forall|j: int| 0 <= j < i && !(pte_present(old(t)[j]) && !wx_safe(old(t)[j]))
                ==> #[trigger] t[j] == old(t)[j],
            forall|j: int| 0 <= j < i && pte_present(old(t)[j]) && !wx_safe(old(t)[j])
                ==> #[trigger] t[j] == old(t)[j] | 0x8000_0000_0000_0000u64,
            // WHY: the bit fact below is about this pass's e only; the case invariant above does
            // not give it back for earlier entries, so it is kept here.
            forall|j: int| 0 <= j < i && pte_present(#[trigger] t[j]) ==> wx_safe(t[j]),
    {
        let e = t[i];
        if e & 1 != 0 && e & 2 != 0 && e & 0x8000_0000_0000_0000 == 0 {
            assert((e | 0x8000_0000_0000_0000u64) & 0x8000_0000_0000_0000u64 != 0) by (bit_vector);
            t.set(i, e | 0x8000_0000_0000_0000);
        }
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. W1 is the loop shape: a conditional t.set, the length (R1), the untouched rest (R2), and one
    invariant per case (R3). What W1 lacks is the fourth postcondition: it is a fact about the
    NEW value e | NX, which needs a bit_vector step (R4) and its own invariant (R5).
H2. Invariants: t.len() == 512; t[j] == old(t)[j] for i <= j < 512; and the three forall
    postconditions with 512 -> i and final(t) -> t. The test `e & 1 != 0 && e & 2 != 0 &&
    e & 0x8000_0000_0000_0000 == 0` is the text of pte_present, pte_rw and !pte_nx, so it needs
    no bridge. The bit fact is needed only in the branch that writes.
H3. invariant forall|j: int| 0 <= j < i && pte_present(#[trigger] t[j]) ==> wx_safe(t[j]),
    body: assert((e | 0x8000_0000_0000_0000u64) & 0x8000_0000_0000_0000u64 != 0) by (bit_vector);
          t.set(i, e | 0x8000_0000_0000_0000);
*/
