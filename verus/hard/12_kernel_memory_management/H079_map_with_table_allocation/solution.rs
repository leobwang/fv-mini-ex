// H079 | Map a page, allocating tables | 1.5-2 h | exec page-table walk that allocates tables from a free list, Ghost<Map> level-map update, two-state lemmas with let ghost pre = *self, frame step after Vec::set, a zeroed entry is not present (bit_vector), tree uniqueness, IMap view refinement, frame and no-leak conditions, ? on Result, milestones
// GOAL
//   Map one 4 KiB page the way a kernel's map_page does, creating the page tables that are missing
//   on the way down. The paging model is M145's (subset 'x86-64 4KP+2MP'): mem is physical memory
//   as 8-byte words, cr3 the frame number of the top (L4) table, and lvl a ghost (proof-only) map
//   from each page-table frame to its level 1..4 (wf). Three predicates follow wf: tree (no table
//   has two parent entries), isolation (no leaf entry maps a page-table frame; leaf_maps(e, l, g):
//   entry e of a level-l table maps frame g) and permissive_upper (every non-leaf entry has
//   RW = US = 1 and NX = 0). view(mem, cr3) maps each lower-half virtual page number
//   vpn = va / 4096 < 2^35 to walk's translation of vpn * 4096. walk_reads(mem, cr3, va, f, j):
//   entry j of frame f is one of the (at most four) entries that va's walk reads. missing(mem, cr3,
//   va): how many tables (0..3) that walk lacks. A PageTable also owns free, a list of free frame
//   numbers: no repeats, each zeroed, inside mem, not a table, mapped by no leaf.
//   map_4k(va, pa, w, x) maps the page at va (4 KiB aligned, va < 2^47) to the frame at pa (4 KiB
//   aligned, pa < 2^52, pa / 4096 neither a table nor free) with write permission w, user access
//   and execute permission x. Each missing table on the way down is a frame popped off the end of
//   free. With m = missing(mem, cr3, va) before the call, exactly one result applies:
//     Ok(())                 vpn was unmapped and m <= free.len(): view gains exactly
//                            vpn -> (pa, w, u = true, x), and exactly m frames were taken.
//     Err(AlreadyMapped)     vpn was already mapped (also by a 2 MiB page); nothing changed.
//     Err(OutOfFrames)       free.len() < m: view is unchanged and free is now empty (the empty
//                            tables made on the way stay, linked).
//   Always: wf() holds, cr3 and mem's length are the same, the only entries that change are
//   non-present ones that va's walk reads, free keeps a prefix of itself, every frame taken off it
//   is now a table, and every new table came off it. The three MILESTONE helpers are optional;
//   lemma_install is given, proved. Model: Linux/NrOS map_page on one core; no TLB, no concurrency.
//
// GUIDE
//   Entries R1–R7 and worked combinations W1, W2: one per construct, each an experiment (toggle
//   its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries and the milestones are
//   used.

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

// ---- Added after wf (named predicates; later page-table problems copy this text) ----
// tree: every page table has at most one parent. Two present non-leaf entries never name the
// same frame. (Nothing names cr3: by wf a link from a level-l table names a level l-1 <= 3 table.)
spec fn tree(mem: Seq<u64>, lvl: Map<nat, nat>) -> bool {
    forall|f: nat, i: nat, g: nat, j: nat|
        lvl.contains_key(f) && 2 <= lvl[f] && i < 512 && pte_present(#[trigger] ent(mem, f, i))
            && !(lvl[f] == 2 && pte_ps(ent(mem, f, i)))
            && lvl.contains_key(g) && 2 <= lvl[g] && j < 512 && pte_present(#[trigger] ent(mem, g, j))
            && !(lvl[g] == 2 && pte_ps(ent(mem, g, j)))
            && pte_frame(ent(mem, f, i)) == pte_frame(ent(mem, g, j))
            ==> f == g && i == j
}

// A leaf entry e of a level-l table maps frame g: a present L1 entry maps its frame; a present
// PS = 1 L2 entry (a 2 MiB page) maps the 512 frames from its frame on.
spec fn leaf_maps(e: u64, l: nat, g: nat) -> bool {
    pte_present(e) && ((l == 1 && pte_frame(e) == g) || (l == 2 && pte_ps(e) && pte_frame(e) <= g < pte_frame(e) + 512))
}

// isolation: no leaf maps a page-table frame, so no user mapping can rewrite a page table.
spec fn isolation(mem: Seq<u64>, lvl: Map<nat, nat>) -> bool {
    forall|f: nat, i: nat, g: nat|
        lvl.contains_key(f) && i < 512 && #[trigger] leaf_maps(ent(mem, f, i), lvl[f], g) ==> !lvl.contains_key(g)
}

// permissive_upper (the Linux convention): every present non-leaf entry has RW = 1, US = 1 and
// NX = 0, so the leaf alone decides a translation's permission.
spec fn permissive_upper(mem: Seq<u64>, lvl: Map<nat, nat>) -> bool {
    forall|f: nat, i: nat|
        lvl.contains_key(f) && 2 <= lvl[f] && i < 512 && pte_present(#[trigger] ent(mem, f, i))
            && !(lvl[f] == 2 && pte_ps(ent(mem, f, i)))
            ==> pte_rw(ent(mem, f, i)) && pte_us(ent(mem, f, i)) && !pte_nx(ent(mem, f, i))
}

// The abstract view: each lower-half virtual page number vpn = va / 4096 (vpn < 2^35) that walk
// translates, mapped to the translation of its first byte.
spec fn view(mem: Seq<u64>, cr3: nat) -> IMap<nat, Tr> {
    IMap::new(
        |vpn: nat| vpn < 0x8_0000_0000 && walk(mem, cr3, vpn * 4096) is Some,
        |vpn: nat| walk(mem, cr3, vpn * 4096)->Some_0,
    )
}

// walk_reads(mem, cr3, va, f, j): entry j of frame f is one that va's walk reads: its L4 entry
// (in cr3), or, below a present link, its L3, L2 or L1 entry.
spec fn walk_reads(mem: Seq<u64>, cr3: nat, va: nat, f: nat, j: nat) -> bool {
    let e4 = ent(mem, cr3, l4i(va));
    let e3 = ent(mem, pte_frame(e4), l3i(va));
    let e2 = ent(mem, pte_frame(e3), l2i(va));
    ||| f == cr3 && j == l4i(va)
    ||| pte_present(e4) && f == pte_frame(e4) && j == l3i(va)
    ||| pte_present(e4) && pte_present(e3) && f == pte_frame(e3) && j == l2i(va)
    ||| pte_present(e4) && pte_present(e3) && pte_present(e2) && !pte_ps(e2) && f == pte_frame(e2) && j == l1i(va)
}

// missing(mem, cr3, va): how many tables va's walk lacks: 3 if its L4 entry is not present, else 2
// if its L3 entry is not, else 1 if its L2 entry is not, else 0.
spec fn missing(mem: Seq<u64>, cr3: nat, va: nat) -> nat {
    let e4 = ent(mem, cr3, l4i(va));
    let e3 = ent(mem, pte_frame(e4), l3i(va));
    let e2 = ent(mem, pte_frame(e3), l2i(va));
    if !pte_present(e4) { 3 } else if !pte_present(e3) { 2 } else if !pte_present(e2) { 1 } else { 0 }
}

pub enum MapErr { AlreadyMapped, OutOfFrames }

// A page table with its pool of free frames. lvl is ghost (proof-only) state.
struct PageTable {
    mem: Vec<u64>,
    cr3: u64,
    free: Vec<u64>,
    lvl: Ghost<Map<nat, nat>>,
}

impl PageTable {
    // The table is well formed, and every free frame is a zeroed frame inside mem that is not a
    // page table and that no leaf maps. The free list has no repeats.
    spec fn wf(&self) -> bool {
        &&& wf(self.mem@, self.cr3 as nat, self.lvl@)
        &&& tree(self.mem@, self.lvl@)
        &&& isolation(self.mem@, self.lvl@)
        &&& permissive_upper(self.mem@, self.lvl@)
        &&& self.free@.no_duplicates()
        &&& forall|k: int| 0 <= k < self.free.len() ==>
                !self.lvl@.contains_key(#[trigger] self.free@[k] as nat) && (self.free@[k] + 1) * 512 <= self.mem.len()
        &&& forall|k: int, j: nat| 0 <= k < self.free.len() && j < 512 ==> #[trigger] ent(self.mem@, self.free@[k] as nat, j) == 0
        &&& forall|k: int, f: nat, i: nat| 0 <= k < self.free.len() && self.lvl@.contains_key(f) && i < 512
                ==> !#[trigger] leaf_maps(ent(self.mem@, f, i), self.lvl@[f], self.free@[k] as nat)
    }
}
// END SPEC

// The walk of va reaches L1 table t: the L4 and L3 entries are present, and the L2 entry is
// present, not a 2 MiB page, and names t. (A helper for the milestones; change it freely.)
spec fn reaches_l1(mem: Seq<u64>, cr3: nat, va: nat, t: nat) -> bool {
    let e4 = ent(mem, cr3, l4i(va));
    let e3 = ent(mem, pte_frame(e4), l3i(va));
    let e2 = ent(mem, pte_frame(e3), l2i(va));
    pte_present(e4) && pte_present(e3) && pte_present(e2) && !pte_ps(e2) && pte_frame(e2) == t
}

// Two lower-half addresses with the same four table indices lie in the same 4 KiB page. lemma_leaf
// calls it. (u64 division is integer division, so the indices restate as u64 for bit_vector.)
proof fn same_page(a: u64, b: u64)
    requires
        a < 0x8000_0000_0000,
        b < 0x8000_0000_0000,
        l4i(a as nat) == l4i(b as nat),
        l3i(a as nat) == l3i(b as nat),
        l2i(a as nat) == l2i(b as nat),
        l1i(a as nat) == l1i(b as nat),
    ensures
        a / 4096 == b / 4096,
{
    assert(a / 4096u64 == b / 4096u64) by (bit_vector)
        requires
            a < 0x8000_0000_0000u64,
            b < 0x8000_0000_0000u64,
            (a / 0x80_0000_0000u64) % 512u64 == (b / 0x80_0000_0000u64) % 512u64,
            (a / 0x4000_0000u64) % 512u64 == (b / 0x4000_0000u64) % 512u64,
            (a / 0x20_0000u64) % 512u64 == (b / 0x20_0000u64) % 512u64,
            (a / 0x1000u64) % 512u64 == (b / 0x1000u64) % 512u64;
}

impl PageTable {
    // Given (proved): installing a table. Entry i of table t (level >= 2) is not present; write
    // there a link e to the last free frame n, and give n the level below t. The table stays well
    // formed and no translation changes (a walk that reads the new link meets n's zeroed entries).
    // The proof is the guide's W1 on the real model: the frame step (R2) and the zero fact (R1).
    proof fn lemma_install(pre: PageTable, post: PageTable, t: nat, i: nat, e: u64)
        requires
            pre.wf(),
            pre.lvl@.contains_key(t),
            2 <= pre.lvl@[t],
            i < 512,
            !pte_present(ent(pre.mem@, t, i)),
            pre.free.len() > 0,
            pte_present(e),
            pte_rw(e),
            pte_us(e),
            !pte_nx(e),
            !pte_ps(e),
            pte_frame(e) == pre.free@.last() as nat,
            post.mem@ == pre.mem@.update((t * 512 + i) as int, e),
            post.cr3 == pre.cr3,
            post.free@ == pre.free@.drop_last(),
            post.lvl@ == pre.lvl@.insert(pte_frame(e), (pre.lvl@[t] - 1) as nat),
        ensures
            post.wf(),
            view(post.mem@, post.cr3 as nat) == view(pre.mem@, pre.cr3 as nat),
    {
        // WHY: wf(post) quantifies over ent(post.mem@, f, j); this gives each such term its value.
        assert forall|f: nat, j: nat| j < 512 implies #[trigger] ent(post.mem@, f, j) ==
            if f == t && j == i { e } else { ent(pre.mem@, f, j) } by {}
        // WHY: the new table's entries are the word 0, and `&` means nothing outside bit_vector:
        // without this the verifier does not know that 0 is a non-present entry.
        assert(0u64 & 1u64 == 0u64) by (bit_vector);
    }

    // MILESTONE (optional: change or delete)
    // Entry i of table t (level l >= 2; at l == 2 not a 2 MiB page) leads to the next table. If
    // the entry is not present, pop a free frame and link it there. Returns the next table's
    // frame. Only entry (t, i) may change. Either nothing changed, or the entry was not present and
    // the frame is fresh: the last free frame, still all zero. Err: no frame left, nothing changed.
    fn next_table(&mut self, t: u64, i: u64, Ghost(l): Ghost<nat>) -> (r: Result<u64, MapErr>)
        requires
            old(self).wf(),
            old(self).lvl@.contains_key(t as nat),
            old(self).lvl@[t as nat] == l,
            2 <= l,
            i < 512,
            !(l == 2 && pte_present(ent(old(self).mem@, t as nat, i as nat)) && pte_ps(ent(old(self).mem@, t as nat, i as nat))),
        ensures
            final(self).wf(),
            final(self).cr3 == old(self).cr3,
            final(self).mem.len() == old(self).mem.len(),
            view(final(self).mem@, final(self).cr3 as nat) == view(old(self).mem@, old(self).cr3 as nat),
            forall|f: nat, j: nat| j < 512 && !(f == t && j == i) ==> #[trigger] ent(final(self).mem@, f, j) == ent(old(self).mem@, f, j),
            forall|f: nat| #[trigger] old(self).lvl@.contains_key(f) ==> final(self).lvl@.contains_key(f) && final(self).lvl@[f] == old(self).lvl@[f],
            match r {
                Ok(n) => {
                    &&& pte_present(ent(final(self).mem@, t as nat, i as nat))
                    &&& !(l == 2 && pte_ps(ent(final(self).mem@, t as nat, i as nat)))
                    &&& pte_frame(ent(final(self).mem@, t as nat, i as nat)) == n
                    &&& final(self).lvl@.contains_key(n as nat) && final(self).lvl@[n as nat] == l - 1
                    &&& *final(self) == *old(self) || {
                        &&& !pte_present(ent(old(self).mem@, t as nat, i as nat))
                        &&& old(self).free.len() > 0
                        &&& n == old(self).free@.last()
                        &&& final(self).free@ == old(self).free@.subrange(0, old(self).free.len() - 1)
                        &&& final(self).lvl@ == old(self).lvl@.insert(n as nat, (l - 1) as nat)
                        &&& forall|j: nat| j < 512 ==> #[trigger] ent(final(self).mem@, n as nat, j) == 0
                    }
                },
                Err(e) => e is OutOfFrames && old(self).free.len() == 0 && *final(self) == *old(self)
                    && !pte_present(ent(old(self).mem@, t as nat, i as nat)),
            },
    {
        let k = t * 512 + i;
        // WHY: as in M145, comparing with the Vec's length makes `k as usize` exact.
        assert(k < self.mem.len());
        let e = self.mem[k as usize];
        if e & 1 != 0 {
            return Ok((e & 0x000F_FFFF_FFFF_F000) >> 12);
        }
        if self.free.len() == 0 {
            return Err(MapErr::OutOfFrames);
        }
        let ghost pre = *self;
        let n = self.free.pop().unwrap();
        let link = (n << 12) | 7;
        assert(link & 0x1u64 != 0 && link & 0x2u64 != 0 && link & 0x4u64 != 0 && link & 0x80u64 == 0
            && link & 0x8000_0000_0000_0000u64 == 0 && (link & 0x000F_FFFF_FFFF_F000u64) >> 12u64 == n) by (bit_vector)
            requires
                link == (n << 12u64) | 7u64,
                n < 0x100_0000_0000u64;
        self.mem.set(k as usize, link);
        proof {
            self.lvl@ = self.lvl@.insert(n as nat, (l - 1) as nat);
            PageTable::lemma_install(pre, *self, t as nat, i as nat, link);
            // WHY: wf(pre) says free frames are zero about terms ent(pre.mem@, ..); the new
            // memory's ent(self.mem@, n, j) does not fire it until the old term is named.
            assert forall|j: nat| j < 512 implies #[trigger] ent(self.mem@, n as nat, j) == 0 by {
                assert(ent(pre.mem@, n as nat, j) == 0);
            }
        }
        Ok(n)
    }

    // MILESTONE (optional: change or delete)
    // Writing a present leaf e into the non-present L1 slot that va's walk reaches maps exactly
    // va's page, with e's frame and permissions, and keeps wf() when e's frame is neither a table
    // nor free. The last two ensures: va's walk reads the same entries, and only that slot changed.
    proof fn lemma_leaf(pre: PageTable, post: PageTable, va: nat, t: nat, e: u64)
        requires
            pre.wf(),
            va < 0x8000_0000_0000,
            va % 4096 == 0,
            reaches_l1(pre.mem@, pre.cr3 as nat, va, t),
            !pte_present(ent(pre.mem@, t, l1i(va))),
            pte_present(e),
            pte_frame(e) < 0x100_0000_0000,
            !pre.lvl@.contains_key(pte_frame(e)),
            !pre.free@.contains(pte_frame(e) as u64),
            post.mem@ == pre.mem@.update((t * 512 + l1i(va)) as int, e),
            post.cr3 == pre.cr3,
            post.free == pre.free,
            post.lvl == pre.lvl,
        ensures
            post.wf(),
            view(post.mem@, post.cr3 as nat) == view(pre.mem@, pre.cr3 as nat).insert(va / 4096, Tr { pa: pte_frame(e) * 4096, perm: pte_perm(e) }),
            forall|f: nat, j: nat| #[trigger] walk_reads(post.mem@, post.cr3 as nat, va, f, j) == walk_reads(pre.mem@, pre.cr3 as nat, va, f, j),
            forall|f: nat, j: nat| j < 512 && !(f == t && j == l1i(va)) ==> #[trigger] ent(post.mem@, f, j) == ent(pre.mem@, f, j),
    {
        assert forall|f: nat, j: nat| j < 512 implies #[trigger] ent(post.mem@, f, j) ==
            if f == t && j == l1i(va) { e } else { ent(pre.mem@, f, j) } by {}
        let cr3 = pre.cr3 as nat;
        let tr = Tr { pa: pte_frame(e) * 4096, perm: pte_perm(e) };
        // WHY: another page's walk reads the written slot only through the same L1 table at the
        // same index; tree then makes its L2, L3 and L4 indices va's too, and same_page (proved
        // on its own: inline, this proof runs out of resources) makes it va's page.
        assert forall|vpn: nat| vpn < 0x8_0000_0000 && vpn != va / 4096 implies
            #[trigger] walk(post.mem@, cr3, vpn * 4096) == walk(pre.mem@, cr3, vpn * 4096) by {
            let vb = vpn * 4096;
            if reaches_l1(pre.mem@, cr3, vb, t) && l1i(vb) == l1i(va) {
                same_page(va as u64, vb as u64);
            }
        }
    }

    // MILESTONE (optional: change or delete)
    // Walk down to va's L1 table, creating missing tables (next_table at L4, L3 and L2). A frame g
    // that is neither a table nor free stays so. The frame and free-list clauses are map_4k's.
    // Ok takes missing(..) frames; AlreadyMapped: L2 holds a 2 MiB page for va.
    fn descend(&mut self, va: u64, Ghost(g): Ghost<nat>) -> (r: Result<u64, MapErr>)
        requires
            old(self).wf(),
            va < 0x8000_0000_0000,
            !old(self).lvl@.contains_key(g),
            !old(self).free@.contains(g as u64),
        ensures
            final(self).wf(),
            final(self).cr3 == old(self).cr3,
            final(self).mem.len() == old(self).mem.len(),
            view(final(self).mem@, final(self).cr3 as nat) == view(old(self).mem@, old(self).cr3 as nat),
            !final(self).lvl@.contains_key(g),
            !final(self).free@.contains(g as u64),
            forall|f: nat, j: nat| j < 512 && #[trigger] ent(final(self).mem@, f, j) != ent(old(self).mem@, f, j)
                ==> walk_reads(final(self).mem@, final(self).cr3 as nat, va as nat, f, j) && !pte_present(ent(old(self).mem@, f, j)),
            final(self).free@ == old(self).free@.subrange(0, final(self).free.len() as int),
            forall|k: int| final(self).free.len() <= k < old(self).free.len() ==> final(self).lvl@.contains_key(#[trigger] old(self).free@[k] as nat),
            old(self).lvl@.submap_of(final(self).lvl@),
            forall|n: nat| #[trigger] final(self).lvl@.contains_key(n) ==> old(self).lvl@.contains_key(n) || old(self).free@.contains(n as u64),
            match r {
                Ok(t) => {
                    &&& reaches_l1(final(self).mem@, final(self).cr3 as nat, va as nat, t as nat)
                    &&& final(self).lvl@.contains_key(t as nat) && final(self).lvl@[t as nat] == 1
                    &&& *final(self) == *old(self) || forall|j: nat| j < 512 ==> #[trigger] ent(final(self).mem@, t as nat, j) == 0
                    &&& final(self).free.len() + missing(old(self).mem@, old(self).cr3 as nat, va as nat) == old(self).free.len()
                },
                Err(e) => match e {
                    MapErr::AlreadyMapped => *final(self) == *old(self) && walk(old(self).mem@, old(self).cr3 as nat, va as nat) is Some,
                    MapErr::OutOfFrames => old(self).free.len() < missing(old(self).mem@, old(self).cr3 as nat, va as nat) && final(self).free.len() == 0,
                },
            },
    {
        assert(0u64 & 1u64 == 0u64) by (bit_vector);
        let cr3 = self.cr3;
        let i4 = (va >> 39) & 0x1ff;
        assert((va >> 39u64) & 0x1ffu64 == (va / 0x80_0000_0000u64) % 512u64) by (bit_vector);
        let n3 = self.next_table(cr3, i4, Ghost(4))?;
        let i3 = (va >> 30) & 0x1ff;
        assert((va >> 30u64) & 0x1ffu64 == (va / 0x4000_0000u64) % 512u64) by (bit_vector);
        let n2 = self.next_table(n3, i3, Ghost(3))?;
        let i2 = (va >> 21) & 0x1ff;
        assert((va >> 21u64) & 0x1ffu64 == (va / 0x20_0000u64) % 512u64) by (bit_vector);
        let k2 = n2 * 512 + i2;
        let e2 = self.mem[k2 as usize];
        if e2 & 1 != 0 && e2 & 0x80 != 0 {
            // WHY: a present entry means n2 is not a fresh (all-zero) table, so the second call
            // changed nothing, and then neither did the first: AlreadyMapped promises no change.
            assert(e2 == ent(self.mem@, n2 as nat, i2 as nat));
            return Err(MapErr::AlreadyMapped);
        }
        self.next_table(n2, i2, Ghost(2))
    }

    /* SKELETON · map_4k
      Three milestones, then map_4k itself, bottom-up. lemma_install is given: read its two-line
      proof first (the guide's W1 on the real model, R2 + R1). The frame, free-list and count
      clauses need no step of their own anywhere: next_table and lemma_leaf state their one-slot
      changes, and descend and map_4k then get those clauses from the callees' ensures.
      1. next_table. Read entry e at k = t * 512 + i, after assert(k < self.mem.len()) for the
         usize cast (M145 R3). Present: return its frame, the text of pte_frame. Empty free list:
         return Err(OutOfFrames) before changing anything. Otherwise name the state
         (let ghost pre = *self;), pop n, build the link (n << 12) | 7 (P, RW, US) with one
         bit_vector fact listing what lemma_install needs of it (its requires give n < 2^40:
         wf puts every free frame inside mem), write it, and in a proof block: update lvl (R3),
         call lemma_install (R5), and prove n's entries are still 0 with an assert forall whose
         body names the OLD term ent(pre.mem@, n, j) (R4).                              R3 R4 R5
      2. lemma_leaf. The frame step (R2, the first line of lemma_install's proof), then one
         assert forall over vpn < 2^35 with vpn != va / 4096 and trigger
         walk(post.mem@, cr3, vpn * 4096): that walk is unchanged. In its body the only hard case
         is vb = vpn * 4096 whose walk reaches the same L1 table t at the same index (reaches_l1
         and equal l1i). There the verifier uses tree to make vb's L2, L3 and L4 indices va's too;
         you add "same four indices ==> same page" as a lemma of your own and call it in that
         case. Its proof is one bit_vector assert whose requires restate the four index
         equalities on u64, as (a / 0x1000u64) % 512u64 == (b / 0x1000u64) % 512u64 and so on (an
         empty body also passes at the learner's limit, not at the strict one). The view equation
         and the last two ensures then need no step: `==` between IMaps in an ensures is proved
         entry by entry.                                                                    R2
      3. descend. R1's zero fact at the top. At each level the index bridge (M145 R1).
         next_table(..)? at L4 and at L3 (R7). At L2 read e2; a present 2 MiB entry (P and PS set)
         is AlreadyMapped, which promises *final(self) == *old(self). A fresh table is all zero, so
         a present e2 rules out the fresh branch of the L3 call, and that in turn rules out the
         fresh branch of the L4 call. The verifier does this itself once the read word is named,
         assert(e2 == ent(self.mem@, n2, i2)) (R6). Then return next_table(n2, i2, Ghost(2)) as
         it is. The same zero fact gives the count: a fresh table's entry is not present, so
         every level below it allocates too, and Ok takes exactly missing(..) frames.  R1 R6 R7 W2
      4. map_4k: let t = descend(va, Ghost(pa / 4096))?;. The L1 bridge, then read e. A present
         e is AlreadyMapped: R1's zero fact again, since a fresh L1 table is all zero, so
         descend changed nothing. Else build the leaf pa | 5 | wb | xb, with wb and xb from
         if-expressions, and one bit_vector fact (present, RW == w, US, NX == !x, frame ==
         pa / 4096) whose requires restate wb and xb (u64 suffixes inside the ifs). Then
         let ghost pre = *self;, set, and call lemma_leaf.                                R1 R5
      Checkpoints, each a step deleted from the solution (learner limit). next_table without
      `assert(k < self.mem.len());`: "postcondition not satisfied" on the `match r` clause;
      without the link's bit fact: "precondition not satisfied" at the lemma_install call, on
      `pte_present(e),`, and "postcondition not satisfied" on `match r`; without the lvl update:
      "precondition not satisfied" on
      `post.lvl@ == pre.lvl@.insert(pte_frame(e), (pre.lvl@[t] - 1) as nat),`; without the old
      term: "assertion failed" on that assert forall; without the lemma_install call:
      "postcondition not satisfied" on `final(self).wf(),` and "Resource limit (rlimit)
      exceeded". lemma_leaf without the frame step: "postcondition not satisfied" on
      `post.wf(),`; without the same-page call: "Resource limit (rlimit) exceeded". descend
      without the zero fact: "postcondition not satisfied" on `match r`; without the L4 bridge:
      the same and "Resource limit (rlimit) exceeded"; without the L3 bridge: "precondition not
      satisfied" on `i < 512,` at `let n2 = self.next_table(n3, i3, Ghost(3))?;` and
      "postcondition not satisfied" on `match r`; without the L2 bridge or without
      assert(e2 == ent(..)): only "Resource limit (rlimit) exceeded" on fn descend. map_4k without
      the L1 bridge: "possible arithmetic underflow/overflow" on `let k = t * 512 + i1;` and
      "precondition not satisfied" at the read; without its zero fact: "postcondition not
      satisfied" on `match r`; without the leaf's bit fact: "precondition not satisfied" at the
      lemma_leaf call, on `pte_present(e),`, and
      "postcondition not satisfied" on `match r`; without the lemma_leaf call: "postcondition not
      satisfied" on `final(self).wf(),` and "Resource limit (rlimit) exceeded".
    */
// BEGIN SPEC
    fn map_4k(&mut self, va: u64, pa: u64, w: bool, x: bool) -> (r: Result<(), MapErr>)
        requires
            old(self).wf(),
            va < 0x8000_0000_0000,
            va % 4096 == 0,
            pa < 0x10_0000_0000_0000,
            pa % 4096 == 0,
            !old(self).lvl@.contains_key(pa as nat / 4096),
            !old(self).free@.contains(pa / 4096),
        ensures
            final(self).wf(),
            final(self).cr3 == old(self).cr3,
            final(self).mem.len() == old(self).mem.len(),
            // Only entries that va's walk reads change, and only ones that were not present.
            forall|f: nat, j: nat| j < 512 && #[trigger] ent(final(self).mem@, f, j) != ent(old(self).mem@, f, j)
                ==> walk_reads(final(self).mem@, final(self).cr3 as nat, va as nat, f, j) && !pte_present(ent(old(self).mem@, f, j)),
            // New tables come off the end of the free list: what is left is a prefix of it, every
            // frame taken is now a table, the old tables stay, and every new table was free.
            final(self).free@ == old(self).free@.subrange(0, final(self).free.len() as int),
            forall|k: int| final(self).free.len() <= k < old(self).free.len() ==> final(self).lvl@.contains_key(#[trigger] old(self).free@[k] as nat),
            old(self).lvl@.submap_of(final(self).lvl@),
            forall|n: nat| #[trigger] final(self).lvl@.contains_key(n) ==> old(self).lvl@.contains_key(n) || old(self).free@.contains(n as u64),
            match r {
                Ok(_) => {
                    &&& !view(old(self).mem@, old(self).cr3 as nat).contains_key(va as nat / 4096)
                    &&& view(final(self).mem@, final(self).cr3 as nat)
                        == view(old(self).mem@, old(self).cr3 as nat).insert(va as nat / 4096, Tr { pa: pa as nat, perm: Perm { w: w, u: true, x: x } })
                    &&& final(self).free.len() + missing(old(self).mem@, old(self).cr3 as nat, va as nat) == old(self).free.len()
                },
                Err(MapErr::AlreadyMapped) =>
                    view(old(self).mem@, old(self).cr3 as nat).contains_key(va as nat / 4096) && *final(self) == *old(self),
                Err(MapErr::OutOfFrames) => {
                    &&& old(self).free.len() < missing(old(self).mem@, old(self).cr3 as nat, va as nat)
                    &&& final(self).free.len() == 0
                    &&& view(final(self).mem@, final(self).cr3 as nat) == view(old(self).mem@, old(self).cr3 as nat)
                },
            },
// END SPEC
    {
        let t = self.descend(va, Ghost(pa as nat / 4096))?;
        let i1 = (va >> 12) & 0x1ff;
        assert((va >> 12u64) & 0x1ffu64 == (va / 0x1000u64) % 512u64) by (bit_vector);
        let k = t * 512 + i1;
        let e = self.mem[k as usize];
        if e & 1 != 0 {
            // WHY: a fresh L1 table is all zero, so a present entry means descend changed nothing.
            assert(0u64 & 1u64 == 0u64) by (bit_vector);
            return Err(MapErr::AlreadyMapped);
        }
        let wb: u64 = if w { 2 } else { 0 };
        let xb: u64 = if x { 0 } else { 0x8000_0000_0000_0000 };
        let leaf = pa | 5 | wb | xb;
        // WHY: the leaf's fields, from the parts it is built of: a bit_vector assert sees only its
        // own requires, so wb and xb are restated there (with u64 suffixes in the if-expressions).
        assert(leaf & 0x1u64 != 0 && (leaf & 0x2u64 != 0) == w && leaf & 0x4u64 != 0
            && (leaf & 0x8000_0000_0000_0000u64 != 0) == !x
            && (leaf & 0x000F_FFFF_FFFF_F000u64) >> 12u64 == pa / 0x1000u64) by (bit_vector)
            requires
                leaf == pa | 5u64 | wb | xb,
                wb == if w { 2u64 } else { 0u64 },
                xb == if x { 0u64 } else { 0x8000_0000_0000_0000u64 },
                pa % 0x1000u64 == 0u64,
                pa < 0x10_0000_0000_0000u64;
        let ghost pre = *self;
        self.mem.set(k as usize, leaf);
        proof {
            PageTable::lemma_leaf(pre, *self, va as nat, t as nat, leaf);
        }
        Ok(())
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Work bottom-up through the milestones. lemma_install (given) shows the shape of a two-state
    lemma: the frame step (R2), then single facts. next_table and descend call the lemmas after a
    write (R5) and pass errors up with ? (R7). Almost all of wf's clauses, and the frame,
    free-list and count clauses of map_4k, then follow without help: what the verifier lacks are
    a handful of single facts.
H2. The single facts: the word 0 is not a present entry (R1; at the top of descend and in map_4k's
    AlreadyMapped branch); the new table is still zero, said about the OLD memory (R4); the word
    read at L2 is ent(..) of the current memory (R6); the bit facts of the link (n << 12) | 7 and
    of the leaf pa | 5 | wb | xb (bit_vector with requires); and, in lemma_leaf's case where
    another page reaches the same L1 slot, a same_page lemma called there.
H3. next_table, after the set: proof { self.lvl@ = self.lvl@.insert(n as nat, (l - 1) as nat);
      PageTable::lemma_install(pre, *self, t as nat, i as nat, link);
      assert forall|j: nat| j < 512 implies #[trigger] ent(self.mem@, n as nat, j) == 0 by {
          assert(ent(pre.mem@, n as nat, j) == 0); } }
    lemma_leaf: the frame step with `if f == t && j == l1i(va)`, then
      assert forall|vpn: nat| vpn < 0x8_0000_0000 && vpn != va / 4096 implies
        #[trigger] walk(post.mem@, cr3, vpn * 4096) == walk(pre.mem@, cr3, vpn * 4096) by {
        if reaches_l1(pre.mem@, cr3, vpn * 4096, t) && l1i(vpn * 4096) == l1i(va) {
            same_page(va as u64, (vpn * 4096) as u64); } }
      where same_page(a, b: u64) requires a, b < 2^47 and equal l4i..l1i, ensures a / 4096 == b / 4096,
      proved by assert(a / 4096u64 == b / 4096u64) by (bit_vector) requires a, b < 2^47 and the
      four index equalities written on u64.
    descend: assert(0u64 & 1u64 == 0u64) by (bit_vector); at the top; at L2,
      if e2 & 1 != 0 && e2 & 0x80 != 0 { assert(e2 == ent(self.mem@, n2 as nat, i2 as nat));
        return Err(MapErr::AlreadyMapped); }
*/
