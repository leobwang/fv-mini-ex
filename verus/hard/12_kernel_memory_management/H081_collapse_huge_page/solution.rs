// H081 | Collapse 512 pages into 2 MiB | 1-2 h | collapse to a 2 MiB page, check loop with early false, bit_vector mask equivalence, zeroing loop with a ghost snapshot, frame step over table entries, trigger by mention, case split on the rewritten slot, IMap extensionality, Ghost field update, free list, milestones
// GOAL
//   The in-place case of Linux's khugepaged (collapse_pte_mapped_thp; one CPU, no concurrent
//   faults): the 512 small pages an L1 table maps already form one aligned 2 MiB block, so no
//   data is copied and only the tables change. The model is M145's 'x86-64 4KP+2MP' (4 levels of
//   512-entry tables, 4 KiB pages, 2 MiB pages at L2; entry bits P = bit 0 present, RW = bit 1
//   writable, US = bit 2 user, PS = bit 7 2 MiB page, NX = bit 63 no-execute). A PageTable owns
//   physical memory mem (8-byte words), cr3 (the frame number of the L4 table), a free list of
//   frame numbers, and lvl, a ghost map from each page-table frame to its level 1..4. Its wf() is
//   the model's wf plus four add-ons: tree (no two links, i.e. present non-leaf entries, name the
//   same table), isolation (no leaf maps a page-table frame), permissive_upper (every link has
//   RW = 1, US = 1, NX = 0) and free_ok (a free frame is no table, lies in mem, is all zero, is
//   listed once and is mapped by no leaf). For a 2 MiB-aligned lower-half va: when
//   collapsible(mem, cr3, va), i.e. va's L4, L3 and L2 entries are present, the L2 entry links
//   (PS = 0) to an L1 table t, and t is uniform (512 present entries naming frames base,
//   base + 1, ..., base + 511 with base % 512 == 0, all with one permission), write one 2 MiB
//   entry (PS = 1) for base with that permission into t's L2 slot, zero t, keep every other word
//   of mem and its length, remove t from lvl, push t on free and return Ok. Otherwise return Err
//   and change nothing. Either way keep wf() and the view, the map from page number va / 4096 to
//   walk's translation, exactly.
//
// GUIDE
//   Entries R1–R8 and worked combinations W1–W2, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use vstd::imap::IMap;

verus! {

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

// ---- Add-ons for a page table that owns its frames (named the same in every problem that uses them) ----
// Entry i of table f is a link: present, in a table of level 2..4, and not a 2 MiB leaf. By wf it
// points to a table one level down.
spec fn link(mem: Seq<u64>, lvl: Map<nat, nat>, f: nat, i: nat) -> bool {
    &&& lvl.contains_key(f) && 2 <= lvl[f] && i < 512 && pte_present(ent(mem, f, i))
    &&& !(lvl[f] == 2 && pte_ps(ent(mem, f, i)))
}

// Entry i of table f is a leaf that maps physical frame g: a present entry of a level-1 table
// naming g, or a present 2 MiB entry of a level-2 table whose 512 frames include g.
spec fn leaf_maps(mem: Seq<u64>, lvl: Map<nat, nat>, f: nat, i: nat, g: nat) -> bool {
    &&& lvl.contains_key(f) && i < 512 && pte_present(ent(mem, f, i))
    &&& {
        ||| lvl[f] == 1 && pte_frame(ent(mem, f, i)) == g
        ||| lvl[f] == 2 && pte_ps(ent(mem, f, i)) && pte_frame(ent(mem, f, i)) <= g < pte_frame(ent(mem, f, i)) + 512
    }
}

// tree: no two links point to the same table (each table has one parent; cr3 has none by wf).
spec fn tree(mem: Seq<u64>, lvl: Map<nat, nat>) -> bool {
    forall|f1: nat, i1: nat, f2: nat, i2: nat|
        #[trigger] link(mem, lvl, f1, i1) && #[trigger] link(mem, lvl, f2, i2)
            && pte_frame(ent(mem, f1, i1)) == pte_frame(ent(mem, f2, i2))
            ==> f1 == f2 && i1 == i2
}

// isolation: no leaf maps a page-table frame.
spec fn isolation(mem: Seq<u64>, lvl: Map<nat, nat>) -> bool {
    forall|f: nat, i: nat, g: nat| #[trigger] leaf_maps(mem, lvl, f, i, g) ==> !lvl.contains_key(g)
}

// permissive_upper: every link has RW = 1, US = 1, NX = 0 (Linux's convention), so the leaf alone
// decides the permission.
spec fn permissive_upper(mem: Seq<u64>, lvl: Map<nat, nat>) -> bool {
    forall|f: nat, i: nat| #[trigger] link(mem, lvl, f, i)
        ==> pte_rw(ent(mem, f, i)) && pte_us(ent(mem, f, i)) && !pte_nx(ent(mem, f, i))
}

// The abstract view: virtual page number vpn = va / 4096 (vpn < 2^35, the lower half) -> its
// translation, for every page that walk maps.
spec fn view(mem: Seq<u64>, cr3: nat) -> IMap<nat, Tr> {
    IMap::new(
        |vpn: nat| vpn < 0x8_0000_0000 && walk(mem, cr3, vpn * 4096) is Some,
        |vpn: nat| walk(mem, cr3, vpn * 4096)->Some_0,
    )
}

// The tables a walk of va reads at L2 and L1 (meaningful when the entries above are present).
spec fn l2_table(mem: Seq<u64>, cr3: nat, va: nat) -> nat {
    pte_frame(ent(mem, pte_frame(ent(mem, cr3, l4i(va))), l3i(va)))
}
spec fn l1_table(mem: Seq<u64>, cr3: nat, va: nat) -> nat {
    pte_frame(ent(mem, l2_table(mem, cr3, va), l2i(va)))
}

// L1 table t can become one 2 MiB page: its 512 entries are present, name the contiguous frames
// base, base + 1, ..., base + 511 with base a multiple of 512, and carry the same permission.
spec fn uniform(mem: Seq<u64>, t: nat) -> bool {
    &&& pte_frame(ent(mem, t, 0)) % 512 == 0
    &&& forall|i: nat| i < 512 ==> {
        &&& pte_present(#[trigger] ent(mem, t, i))
        &&& pte_frame(ent(mem, t, i)) == pte_frame(ent(mem, t, 0)) + i
        &&& pte_perm(ent(mem, t, i)) == pte_perm(ent(mem, t, 0))
    }
}

// The 2 MiB region at va can be collapsed: its L4, L3 and L2 entries are present, the L2 entry
// links to an L1 table (PS = 0), and that table is uniform.
spec fn collapsible(mem: Seq<u64>, cr3: nat, va: nat) -> bool {
    &&& pte_present(ent(mem, cr3, l4i(va)))
    &&& pte_present(ent(mem, pte_frame(ent(mem, cr3, l4i(va))), l3i(va)))
    &&& pte_present(ent(mem, l2_table(mem, cr3, va), l2i(va)))
    &&& !pte_ps(ent(mem, l2_table(mem, cr3, va), l2i(va)))
    &&& uniform(mem, l1_table(mem, cr3, va))
}

// The free list: every free frame is no table, lies inside mem, is all zero, is listed once, and
// is mapped by no leaf.
spec fn free_ok(mem: Seq<u64>, lvl: Map<nat, nat>, free: Seq<u64>) -> bool {
    &&& forall|k: int| 0 <= k < free.len() ==> !lvl.contains_key(#[trigger] free[k] as nat) && (free[k] + 1) * 512 <= mem.len()
    &&& forall|k: int, j: nat| 0 <= k < free.len() && j < 512 ==> #[trigger] ent(mem, free[k] as nat, j) == 0
    &&& forall|a: int, b: int| 0 <= a < b < free.len() ==> free[a] != free[b]
    &&& forall|k: int, f: nat, i: nat| 0 <= k < free.len() ==> !#[trigger] leaf_maps(mem, lvl, f, i, free[k] as nat)
}

// A page table that owns its frames: memory, the L4 frame, a free list of frames, and the ghost
// level map.
struct PageTable {
    mem: Vec<u64>,
    cr3: u64,
    free: Vec<u64>,
    lvl: Ghost<Map<nat, nat>>,
}

impl PageTable {
    spec fn wf(&self) -> bool {
        let (mem, lvl) = (self.mem@, self.lvl@);
        &&& wf(mem, self.cr3 as nat, lvl) && tree(mem, lvl) && isolation(mem, lvl) && permissive_upper(mem, lvl)
        &&& free_ok(mem, lvl, self.free@)
    }
// END SPEC

    /* SKELETON · collapse
      Most of the proof lives in the five MILESTONE helpers after the impl: collapse walks,
      checks, writes and calls them. Proving the new tables inside collapse itself runs out of
      resources (rlimit). Exec code never mentions lvl.
      1. Walk down to the L2 entry as in M145: index by shift and mask, with one bit_vector
         bridge per level and no `requires` on it. For L4:
           let i4 = (va >> 39) & 0x1ff;
           assert((va >> 39u64) & 0x1ffu64 == (va / 0x80_0000_0000u64) % 512u64) by (bit_vector);
         (L3: 30u64 and 0x4000_0000u64; L2: 21u64 and 0x20_0000u64). Then, with
         k4 = cr3 * 512 + i4, assert(k4 < self.mem.len()) before the first read, and
         `return Err(())` when an entry is not present, or (at L2) when PS is set. Each
         early Err proves !collapsible from its own branch.                     M145 R1 R3 R4
      2. t = the L2 entry's frame; `if !l1_uniform(&self.mem, t) { return Err(()); }`.
         l1_uniform: read entry 0 as g0, bound its frame base by bit_vector,
           assert(((g0 & 0x000F_FFFF_FFFF_F000u64) >> 12u64) < 0x100_0000_0000u64) by (bit_vector);
         and test base % 512; then a check loop over the 512 entries (R2): present, frame ==
         base + i, and RW, US, NX equal to entry 0's, compared as one masked word (R1).
         Loop isolation: the invariant restates every fact from before the loop that the
         body uses, not only g0 == ent(mem@, t as nat, 0) as in W1 but also
         base == pte_frame(g0), base < 0x100_0000_0000 and, if you name the row start b,
         b == t * 512 (the table after W1 in cheatsheet.md).                       R1 R2 W1
      3. h = entry 0 of t with PS set, `g0 | 0x80`, and lemma_huge_entry(g0): one bit_vector
         fact with `requires pte_present(g), pte_frame(g) % 512 == 0` for P, PS, the frame,
         RW, US and NX one by one, and wf's 2 MiB clause `h & 0x1F_F000 == 0`. The decoders
         and pte_frame may appear inside the fact (u64 arguments: the solver unfolds them);
         pte_perm may not (it builds a struct: "unsupported for bit-vector"), and its ensures
         follows from the three bit equalities.                                   M148 R1 R3
      4. A ghost snapshot of mem (`let ghost`), the write of h into the L2 slot, then
         zero_frame(&mut self.mem, t): M150's loop with its two invariants. The order of the
         write and the zeroing is free. zero_frame's "the rest is untouched" ensures and the
         one `set` give collapse's clause on every other word of mem with no further step.
                                                                                  M150 R1 R2
      5. Ghost state: drop t from lvl (a Ghost field update, with remove) and push t on
         free.                                                                            R7
      6. One proof block: assert same_except(old mem, new mem, t, L2 table, L2 index, h)
         once (R6); then the view, an assert forall over va that calls lemma_walk_same
         (R8); then lemma_tables_after. free_ok and the other ensures need no step.     R6 R8
      lemma_walk_same: split on whether va's walk reaches, at L2, a link other than entry
      i2 of f2. In that case write it, link(mem, lvl, <its table>, l2i(va)): tree then says
      its L1 table is not t (R3, W2). That one `if`, with no `else`, is the whole split: the
      other cases need nothing written. In particular a walk through the rewritten slot
      needs no link mention for its L4 and L3 entries (both walks read the same words
      there) nor for the L2 entry (the requires already holds link(mem, lvl, f2, i2), which
      fires permissive_upper); uniform gives t's entry. Recommended for robustness, not needed on
      the default run: put l1i(va) * 4096 + va % 4096 == va % 0x20_0000 in a lemma of your
      own (empty body) and call it (see Traps in cheatsheet.md).                             R3
      lemma_tables_after, three assert foralls: every link of the new tables is an old,
      unchanged link that does not name t (trigger link(mem2, ..)); wf's link clause
      restated with trigger ent(mem2, ..) (R4); isolation, where a 2 MiB frame g that no
      old leaf of the same entry mapped is old entry g - base of t, written as a
      leaf_maps(..) witness (R5).                                                   R3 R4 R5
      Checkpoints (measured by deleting the step from the solution; `tools/check-file <copy>`
      verifies such a copy with the learner settings).
      In collapse: without the L4 bridge: "possible arithmetic underflow/overflow" on
      `let k4 = cr3 * 512 + i4;` and "Resource limit (rlimit) exceeded" on collapse. Without
      assert(k4 < self.mem.len()): "postcondition not satisfied" on `r is Ok <==>
      collapsible(..)` at the first `return Err(())`, and "possible arithmetic
      underflow/overflow" on `let e3 = self.mem[(f3 * 512 + i3) as usize];`. Without the L3
      bridge: "precondition not satisfied" and "possible arithmetic underflow/overflow",
      both on that line. Without the L2 bridge: "possible arithmetic underflow/overflow" on
      `let k2 = f2 * 512 + i2;` and "precondition not satisfied" on `let e2 =
      self.mem[k2 as usize];`. Without the same_except assert: "postcondition not satisfied"
      on `final(self).wf()`, with free_ok ✘ in the tree. Without the lemma_huge_entry call,
      the walk assert forall, the lemma_tables_after call, the lvl update or the push:
      only "Resource limit (rlimit) exceeded" on collapse.
      In lemma_walk_same: without the link mention, "postcondition not satisfied" on
      `walk(mem2, cr3, va) == walk(mem, cr3, va)`.
      In lemma_tables_after: without the first forall, "postcondition not satisfied" on
      `tree(mem2, lvl.remove(t))` and "assertion failed" on the second forall (`implies
      l2.contains_key(pte_frame(#[trigger] ent(mem2, f, i))) && ..`); without the second,
      "postcondition not satisfied" on `wf(mem2, cr3, lvl.remove(t))`; without the witness,
      "assertion failed" on the isolation forall.
      In l1_uniform: without the `g == ent(..)` assert, "postcondition not satisfied" at the
      first two `return false`s; without the mask fact, "postcondition not satisfied" at the
      third and "invariant not satisfied at end of loop body"; without the frame bound,
      "invariant not satisfied before loop" on `base < 0x100_0000_0000`; without that
      invariant line, "possible arithmetic underflow/overflow" on `base + i`; without
      `base == pte_frame(g0)` in the invariant, "postcondition not satisfied" at the frame
      test's `return false`.
      In lemma_huge_entry: without the assert's `requires`, "bitvector assertion not
      satisfied".
    */
    // BEGIN SPEC
    fn collapse(&mut self, va: u64) -> (r: Result<(), ()>)
        requires
            old(self).wf(),
            va < 0x8000_0000_0000,
            va % 0x20_0000 == 0,
        ensures
            final(self).wf(),
            final(self).cr3 == old(self).cr3,
            view(final(self).mem@, final(self).cr3 as nat) == view(old(self).mem@, old(self).cr3 as nat),
            r is Ok <==> collapsible(old(self).mem@, old(self).cr3 as nat, va as nat),
            r is Err ==> *final(self) == *old(self),
            r is Ok ==> {
                let (mem, cr3) = (old(self).mem@, old(self).cr3 as nat);
                let (f2, i2, t) = (l2_table(mem, cr3, va as nat), l2i(va as nat), l1_table(mem, cr3, va as nat));
                &&& pte_ps(ent(final(self).mem@, f2, i2))
                &&& final(self).mem@.len() == mem.len()
                &&& forall|k: int| 0 <= k < mem.len() && k != f2 * 512 + i2 && !(t * 512 <= k < t * 512 + 512)
                    ==> #[trigger] final(self).mem@[k] == mem[k]
                &&& final(self).lvl@ == old(self).lvl@.remove(t)
                &&& final(self).free@ == old(self).free@.push(t as u64)
            },
    // END SPEC
    {
        let cr3 = self.cr3;
        let i4 = (va >> 39) & 0x1ff;
        assert((va >> 39u64) & 0x1ffu64 == (va / 0x80_0000_0000u64) % 512u64) by (bit_vector);
        let k4 = cr3 * 512 + i4;
        // WHY: comparing with the Vec's length makes every later `as usize` cast exact (a
        // 32-bit usize is possible); wf's bound on mem@.len() alone does not.
        assert(k4 < self.mem.len());
        let e4 = self.mem[k4 as usize];
        if e4 & 1 == 0 {
            return Err(());
        }
        let f3 = (e4 & 0x000F_FFFF_FFFF_F000) >> 12;
        let i3 = (va >> 30) & 0x1ff;
        assert((va >> 30u64) & 0x1ffu64 == (va / 0x4000_0000u64) % 512u64) by (bit_vector);
        let e3 = self.mem[(f3 * 512 + i3) as usize];
        if e3 & 1 == 0 {
            return Err(());
        }
        let f2 = (e3 & 0x000F_FFFF_FFFF_F000) >> 12;
        let i2 = (va >> 21) & 0x1ff;
        assert((va >> 21u64) & 0x1ffu64 == (va / 0x20_0000u64) % 512u64) by (bit_vector);
        let k2 = f2 * 512 + i2;
        let e2 = self.mem[k2 as usize];
        if e2 & 1 == 0 || e2 & 0x80 != 0 {
            return Err(());
        }
        let t = (e2 & 0x000F_FFFF_FFFF_F000) >> 12;
        if !l1_uniform(&self.mem, t) {
            return Err(());
        }
        let g0 = self.mem[(t * 512) as usize];
        let h = g0 | 0x80;
        proof { lemma_huge_entry(g0); }
        let ghost mem0 = self.mem@;
        let ghost lvl0 = self.lvl@;
        self.mem.set(k2 as usize, h);
        zero_frame(&mut self.mem, t);
        proof { self.lvl@ = self.lvl@.remove(t as nat); }
        self.free.push(t);
        proof {
            // WHY: a lemma's `requires` is only a goal at the call. Asserted here, the frame fact
            // is also known to the postcondition (old free frames are still all zero).
            assert(same_except(mem0, self.mem@, t as nat, f2 as nat, i2 as nat, h));
            assert forall|va: nat| #[trigger] walk(self.mem@, cr3 as nat, va) == walk(mem0, cr3 as nat, va) by {
                lemma_walk_same(mem0, self.mem@, cr3 as nat, lvl0, f2 as nat, i2 as nat, t as nat, h, va);
            }
            lemma_tables_after(mem0, self.mem@, cr3 as nat, lvl0, f2 as nat, i2 as nat, t as nat, h);
        }
        Ok(())
    }
}

// mem2 is mem with entry i2 of table f2 set to h, in every table inside mem except t.
spec fn same_except(mem: Seq<u64>, mem2: Seq<u64>, t: nat, f2: nat, i2: nat, h: u64) -> bool {
    &&& mem2.len() == mem.len()
    &&& forall|f: nat, i: nat| (f + 1) * 512 <= mem.len() && f != t && i < 512 ==>
        #[trigger] ent(mem2, f, i) == if f == f2 && i == i2 { h } else { ent(mem, f, i) }
}

// MILESTONE (optional: change or delete)
// The check: is table t uniform? Exec code, shifts and masks.
fn l1_uniform(mem: &Vec<u64>, t: u64) -> (ok: bool)
    requires
        (t + 1) * 512 <= mem.len(),
    ensures
        ok == uniform(mem@, t as nat),
{
    let b = t * 512;
    let g0 = mem[b as usize];
    let base = (g0 & 0x000F_FFFF_FFFF_F000) >> 12;
    assert(((g0 & 0x000F_FFFF_FFFF_F000u64) >> 12u64) < 0x100_0000_0000u64) by (bit_vector);
    if base % 512 != 0 {
        return false;
    }
    for i in 0..512u64
        invariant
            (t + 1) * 512 <= mem.len(),
            b == t * 512,
            g0 == ent(mem@, t as nat, 0),
            base == pte_frame(g0),
            base < 0x100_0000_0000,
            forall|k: nat| k < i ==> {
                &&& pte_present(#[trigger] ent(mem@, t as nat, k))
                &&& pte_frame(ent(mem@, t as nat, k)) == base + k
                &&& pte_perm(ent(mem@, t as nat, k)) == pte_perm(g0)
            },
    {
        let g = mem[(b + i) as usize];
        // WHY: writes the trigger ent(mem@, t, i), the counterexample each `return false` needs.
        assert(g == ent(mem@, t as nat, i as nat));
        if g & 1 == 0 {
            return false;
        }
        if (g & 0x000F_FFFF_FFFF_F000) >> 12 != base + i {
            return false;
        }
        assert(g & 0x8000_0000_0000_0006u64 == g0 & 0x8000_0000_0000_0006u64 <==>
            pte_rw(g) == pte_rw(g0) && pte_us(g) == pte_us(g0) && pte_nx(g) == pte_nx(g0)) by (bit_vector);
        if g & 0x8000_0000_0000_0006 != g0 & 0x8000_0000_0000_0006 {
            return false;
        }
    }
    true
}

// MILESTONE (optional: change or delete)
// Zero the 512 words of frame t and nothing else.
fn zero_frame(mem: &mut Vec<u64>, t: u64)
    requires
        (t + 1) * 512 <= old(mem).len(),
    ensures
        final(mem).len() == old(mem).len(),
        forall|k: int| t * 512 <= k < t * 512 + 512 ==> final(mem)@[k] == 0,
        forall|k: int| 0 <= k < old(mem).len() && !(t * 512 <= k < t * 512 + 512) ==> final(mem)@[k] == old(mem)@[k],
{
    for j in 0..512u64
        invariant
            mem.len() == old(mem).len(),
            (t + 1) * 512 <= old(mem).len(),
            forall|k: int| t * 512 <= k < t * 512 + j ==> mem@[k] == 0,
            forall|k: int| 0 <= k < old(mem).len() && !(t * 512 <= k < t * 512 + j) ==> mem@[k] == old(mem)@[k],
    {
        mem.set((t * 512 + j) as usize, 0);
    }
}

// MILESTONE (optional: change or delete)
// g | 0x80 (PS set) is a present 2 MiB entry with g's frame and permission, aligned as wf asks.
proof fn lemma_huge_entry(g: u64)
    requires
        pte_present(g),
        pte_frame(g) % 512 == 0,
    ensures
        pte_present(g | 0x80) && pte_ps(g | 0x80),
        pte_frame(g | 0x80) == pte_frame(g),
        pte_perm(g | 0x80) == pte_perm(g),
        (g | 0x80) & 0x1F_F000u64 == 0,
{
    assert(pte_present(g | 0x80u64) && pte_ps(g | 0x80u64) && pte_frame(g | 0x80u64) == pte_frame(g)
        && pte_rw(g | 0x80u64) == pte_rw(g) && pte_us(g | 0x80u64) == pte_us(g) && pte_nx(g | 0x80u64) == pte_nx(g)
        && (g | 0x80u64) & 0x1F_F000u64 == 0) by (bit_vector)
        requires pte_present(g), pte_frame(g) % 512 == 0;
}

// MILESTONE (optional: change or delete)
// After the collapse (entry i2 of L2 table f2 now h, table t zeroed), every walk is unchanged.
proof fn lemma_walk_same(mem: Seq<u64>, mem2: Seq<u64>, cr3: nat, lvl: Map<nat, nat>, f2: nat, i2: nat, t: nat, h: u64, va: nat)
    requires
        wf(mem, cr3, lvl),
        tree(mem, lvl),
        permissive_upper(mem, lvl),
        link(mem, lvl, f2, i2),
        lvl[f2] == 2,
        t == pte_frame(ent(mem, f2, i2)),
        uniform(mem, t),
        pte_present(h) && pte_ps(h),
        pte_frame(h) == pte_frame(ent(mem, t, 0)),
        pte_perm(h) == pte_perm(ent(mem, t, 0)),
        same_except(mem, mem2, t, f2, i2, h),
    ensures
        walk(mem2, cr3, va) == walk(mem, cr3, va),
{
    let e4 = ent(mem, cr3, l4i(va));
    let e3 = ent(mem, pte_frame(e4), l3i(va));
    let e2 = ent(mem, pte_frame(e3), l2i(va));
    if pte_present(e4) && pte_present(e3) && pte_present(e2) && !pte_ps(e2) && !(pte_frame(e3) == f2 && l2i(va) == i2) {
        // WHY: tree fires only on link(..) terms. This mention makes it say that the L1 table this
        // walk reaches is not t, so the walk reads no zeroed word.
        assert(link(mem, lvl, pte_frame(e3), l2i(va)));
    }
    // The rewritten slot needs no other step: uniform and permissive_upper give the same pa and
    // perm. WHY the call: it is for robustness, not for the default run. Without it this lemma
    // still verifies on the default solver seed, but exceeds the rlimit on 4 of 16 random seeds
    // (smt.random_seed 0..15); with it, on none.
    lemma_offset(va);
}

proof fn lemma_offset(va: nat)
    ensures
        l1i(va) * 4096 + va % 4096 == va % 0x20_0000,
{
}

// MILESTONE (optional: change or delete)
// After the collapse, with t dropped from lvl, the four table invariants hold, and every leaf
// of the new tables maps a frame that an old leaf mapped (the old one, or entry g - base of t).
proof fn lemma_tables_after(mem: Seq<u64>, mem2: Seq<u64>, cr3: nat, lvl: Map<nat, nat>, f2: nat, i2: nat, t: nat, h: u64)
    requires
        wf(mem, cr3, lvl),
        tree(mem, lvl),
        isolation(mem, lvl),
        permissive_upper(mem, lvl),
        link(mem, lvl, f2, i2),
        lvl[f2] == 2,
        t == pte_frame(ent(mem, f2, i2)),
        uniform(mem, t),
        pte_present(h) && pte_ps(h),
        pte_frame(h) == pte_frame(ent(mem, t, 0)),
        h & 0x1F_F000u64 == 0,
        same_except(mem, mem2, t, f2, i2, h),
    ensures
        wf(mem2, cr3, lvl.remove(t)),
        tree(mem2, lvl.remove(t)),
        isolation(mem2, lvl.remove(t)),
        permissive_upper(mem2, lvl.remove(t)),
        forall|f: nat, i: nat, g: nat| #[trigger] leaf_maps(mem2, lvl.remove(t), f, i, g) ==>
            leaf_maps(mem, lvl, f, i, g) || leaf_maps(mem, lvl, t, (g - pte_frame(ent(mem, t, 0))) as nat, g),
{
    let l2 = lvl.remove(t);
    // The links of the new tables are old links, unchanged, and none of them names t (tree: the
    // only link to t was entry i2 of f2, now a leaf).
    assert forall|f: nat, i: nat| #[trigger] link(mem2, l2, f, i) implies link(mem, lvl, f, i)
        && ent(mem2, f, i) == ent(mem, f, i) && pte_frame(ent(mem, f, i)) != t by {}
    // WHY: wf's link clause is triggered by ent(..), the facts above by link(..). This restates it
    // with ent as its trigger, so that it meets the goal wf(mem2, ..).
    assert forall|f: nat, i: nat| link(mem2, l2, f, i) implies
        l2.contains_key(pte_frame(#[trigger] ent(mem2, f, i))) && l2[pte_frame(ent(mem2, f, i))] == l2[f] - 1 by {}
    assert forall|f: nat, i: nat, g: nat| #[trigger] leaf_maps(mem2, l2, f, i, g) implies !l2.contains_key(g) by {
        if !leaf_maps(mem, lvl, f, i, g) {
            // The new 2 MiB leaf maps g = base + k, which old 4 KiB entry k of t mapped.
            assert(leaf_maps(mem, lvl, t, (g - pte_frame(ent(mem, t, 0))) as nat, g));
        }
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Do the milestones first, each on its own: l1_uniform is W1 at 512 entries plus a frame
    test; zero_frame is M150's W1 loop; lemma_huge_entry is one M148-style bit_vector assert.
    The two lemmas are where the proof is: lemma_walk_same (W2 with a second case, the
    rewritten slot) and lemma_tables_after (R3, R4, R5). collapse then calls them (R6, R8).
H2. lemma_walk_same: let e4, e3, e2 be the old walk's entries; if e4, e3, e2 are present,
    e2 is not PS, and (pte_frame(e3), l2i(va)) != (f2, i2), assert the link (R3). For
    robustness across solver seeds, also call a lemma (empty body) for l1i(va) * 4096 +
    va % 4096 == va % 0x20_0000; the default run passes without it. lemma_tables_after:
    with l2 = lvl.remove(t), (1) links of mem2 under l2 are old links with the same entry and
    a frame != t; (2) wf's link clause with trigger ent(mem2, f, i); (3) isolation, where the
    case that is no old leaf uses the entry (g - base) of t (R5).
H3. collapse's proof block, after the ghost updates and the push:
      assert(same_except(mem0, self.mem@, t as nat, f2 as nat, i2 as nat, h));
      assert forall|va: nat| #[trigger] walk(self.mem@, cr3 as nat, va) == walk(mem0, cr3 as nat, va) by {
          lemma_walk_same(mem0, self.mem@, cr3 as nat, lvl0, f2 as nat, i2 as nat, t as nat, h, va);
      }
      lemma_tables_after(mem0, self.mem@, cr3 as nat, lvl0, f2 as nat, i2 as nat, t as nat, h);
    lemma_tables_after:
      assert forall|f: nat, i: nat| #[trigger] link(mem2, l2, f, i) implies link(mem, lvl, f, i)
          && ent(mem2, f, i) == ent(mem, f, i) && pte_frame(ent(mem, f, i)) != t by {}
      assert forall|f: nat, i: nat| link(mem2, l2, f, i) implies
          l2.contains_key(pte_frame(#[trigger] ent(mem2, f, i))) && l2[pte_frame(ent(mem2, f, i))] == l2[f] - 1 by {}
      … isolation: if !leaf_maps(mem, lvl, f, i, g) { assert(leaf_maps(mem, lvl, t, (g - pte_frame(ent(mem, t, 0))) as nat, g)); }
*/
