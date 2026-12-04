// H080 | Unmap and reclaim empty tables | 1-2 h | exec page-table walk, Vec::set, a zero word is not present (bit_vector), frame facts after Seq::update, per-page lemma in assert forall, tree uniqueness, IMap remove, all-zero scan loop, Ghost<Map> field update, milestones
// GOAL
//   Unmap one 4 KiB page, and reclaim its L1 table if that leaves the table empty: a simplified
//   analog of the Linux unmap path plus free_pgtables (Linux frees the tables of a whole range
//   being torn down, not after each page). Paging subset '4KP+2MP' (below: 4 levels of
//   512-entry tables, 4 KiB pages, 2 MiB pages at L2). A PageTable holds physical memory mem
//   (8-byte words; frame f is the words f*512 .. f*512+511), cr3 (the frame of the L4 table),
//   free (a list of free frame numbers) and lvl, a ghost map from each page-table frame to its
//   level (4 = L4 .. 1 = L1). wf() is the model's wf plus tree (no table
//   has two parent entries), isolation (no leaf maps a table frame), permissive_upper (non-leaf
//   entries allow everything) and free_ok (free frames are distinct, inside mem, zeroed, not
//   tables, and mapped by no leaf). view(mem, cr3) maps each virtual page number vpn = va / 4096
//   (vpn < 2^35) that walk translates to its translation Tr { pa, perm }. unmap_4k(va), for a
//   4 KiB-aligned va < 2^47 that no 2 MiB page covers: if view has no vpn, return None and change
//   nothing. Otherwise set va's L1 entry (the leaf) to 0 and return Some(view[vpn].pa); view loses
//   exactly vpn. If every other word of that L1 table t was already 0, also clear the L2 entry
//   that names t, remove t from lvl and push it onto free, so the frames of lvl and free together
//   stay the same set (nothing leaks); otherwise lvl and free stay as they are. No other word of
//   mem changes, and wf() holds again. Only L1 tables are reclaimed: an L2 or L3 table that
//   becomes empty stays (no cascade). The model has no TLB; a real kernel must flush the TLB and
//   the paging-structure caches before it reuses t (H078 models that).
//
// GUIDE
//   Entries R1–R5 and worked combinations W1, W2: one per construct, each an experiment (toggle
//   its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The method below has a SKELETON: the order in which those entries and the milestones are used.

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

// ---- Add-ons to the model (the same text wherever a problem of this topic uses them) ----
// tree: no page-table frame has two parents. Two present non-leaf entries (in tables of level
// >= 2, and not 2 MiB leaves) that name the same frame are the same entry. So every table is
// reached by one path only. (cr3 has no parent at all: by wf a non-leaf entry names a table of
// level 1..3.)
spec fn tree(mem: Seq<u64>, lvl: Map<nat, nat>) -> bool {
    forall|f: nat, i: nat, g: nat, j: nat|
        lvl.contains_key(f) && 2 <= lvl[f] && i < 512 && pte_present(#[trigger] ent(mem, f, i))
            && !(lvl[f] == 2 && pte_ps(ent(mem, f, i)))
            && lvl.contains_key(g) && 2 <= lvl[g] && j < 512 && pte_present(#[trigger] ent(mem, g, j))
            && !(lvl[g] == 2 && pte_ps(ent(mem, g, j)))
            && pte_frame(ent(mem, f, i)) == pte_frame(ent(mem, g, j))
            ==> f == g && i == j
}

// isolation: no leaf maps a page-table frame. A present L1 entry names a frame outside lvl; a
// 2 MiB leaf covers the 512 frames pte_frame(e) .. pte_frame(e) + 511, none of them in lvl.
spec fn isolation(mem: Seq<u64>, lvl: Map<nat, nat>) -> bool {
    &&& forall|f: nat, i: nat|
        lvl.contains_key(f) && lvl[f] == 1 && i < 512 && pte_present(#[trigger] ent(mem, f, i))
            ==> !lvl.contains_key(pte_frame(ent(mem, f, i)))
    &&& forall|f: nat, i: nat, g: nat|
        lvl.contains_key(f) && lvl[f] == 2 && i < 512 && pte_present(#[trigger] ent(mem, f, i))
            && pte_ps(ent(mem, f, i)) && #[trigger] lvl.contains_key(g)
            ==> !(pte_frame(ent(mem, f, i)) <= g < pte_frame(ent(mem, f, i)) + 512)
}

// permissive_upper: the Linux convention that every non-leaf entry allows everything (RW = 1,
// US = 1, NX = 0), so a page's permission is its leaf's.
spec fn permissive_upper(mem: Seq<u64>, lvl: Map<nat, nat>) -> bool {
    forall|f: nat, i: nat|
        lvl.contains_key(f) && 2 <= lvl[f] && i < 512 && pte_present(#[trigger] ent(mem, f, i))
            && !(lvl[f] == 2 && pte_ps(ent(mem, f, i)))
            ==> pte_rw(ent(mem, f, i)) && pte_us(ent(mem, f, i)) && !pte_nx(ent(mem, f, i))
}

// view: the address space as an abstract map from virtual page number vpn = va / 4096 (lower
// half: vpn < 2^35) to the translation of the page's first byte; unmapped pages are not keys.
spec fn view(mem: Seq<u64>, cr3: nat) -> IMap<nat, Tr> {
    IMap::new(
        |vpn: nat| vpn < 0x8_0000_0000 && walk(mem, cr3, vpn * 4096) is Some,
        |vpn: nat| walk(mem, cr3, vpn * 4096)->Some_0,
    )
}

// ---- The page table with its free list (this problem's state) ----
// The L2 entry that walk reads for va (meaningful once the L4 and L3 entries are present).
spec fn l2_entry(mem: Seq<u64>, cr3: nat, va: nat) -> u64 {
    let e4 = ent(mem, cr3, l4i(va));
    let e3 = ent(mem, pte_frame(e4), l3i(va));
    ent(mem, pte_frame(e3), l2i(va))
}

// The word index of that L2 entry: l2_entry(mem, cr3, va) == mem[l2_slot(mem, cr3, va)].
spec fn l2_slot(mem: Seq<u64>, cr3: nat, va: nat) -> nat {
    let e4 = ent(mem, cr3, l4i(va));
    let e3 = ent(mem, pte_frame(e4), l3i(va));
    pte_frame(e3) * 512 + l2i(va)
}

// Every word of frame f is 0.
spec fn zeroed(mem: Seq<u64>, f: nat) -> bool {
    forall|i: nat| i < 512 ==> #[trigger] ent(mem, f, i) == 0
}

// No leaf maps frame g: no present L1 entry names g, and no 2 MiB leaf covers g.
spec fn not_leaf_mapped(mem: Seq<u64>, lvl: Map<nat, nat>, g: nat) -> bool {
    forall|f: nat, i: nat|
        lvl.contains_key(f) && i < 512 && pte_present(#[trigger] ent(mem, f, i)) ==> {
            &&& lvl[f] == 1 ==> pte_frame(ent(mem, f, i)) != g
            &&& lvl[f] == 2 && pte_ps(ent(mem, f, i)) ==> !(pte_frame(ent(mem, f, i)) <= g < pte_frame(ent(mem, f, i)) + 512)
        }
}

// The free list: no repeats; every free frame lies inside mem, is zeroed, is not a page table,
// and is mapped by no leaf (so it can become a table without breaking isolation).
spec fn free_ok(mem: Seq<u64>, lvl: Map<nat, nat>, free: Seq<u64>) -> bool {
    &&& free.no_duplicates()
    &&& forall|k: int| 0 <= k < free.len() ==> {
        &&& !lvl.contains_key(#[trigger] free[k] as nat)
        &&& (free[k] + 1) * 512 <= mem.len()
        &&& zeroed(mem, free[k] as nat)
        &&& not_leaf_mapped(mem, lvl, free[k] as nat)
    }
}

// A page table with its pool of free frames. lvl is ghost (proof-only) state.
struct PageTable {
    mem: Vec<u64>,
    cr3: u64,
    free: Vec<u64>,
    lvl: Ghost<Map<nat, nat>>,
}

impl PageTable {
    spec fn wf(&self) -> bool {
        &&& wf(self.mem@, self.cr3 as nat, self.lvl@)
        &&& tree(self.mem@, self.lvl@)
        &&& isolation(self.mem@, self.lvl@)
        &&& permissive_upper(self.mem@, self.lvl@)
        &&& free_ok(self.mem@, self.lvl@, self.free@)
    }
}
// END SPEC

// MILESTONE (optional: change or delete)
// The 512-word scan: b is true exactly when every word of frame t is 0.
fn table_is_zero(mem: &Vec<u64>, t: u64) -> (b: bool)
    requires
        (t + 1) * 512 <= mem.len(),
    ensures
        b == zeroed(mem@, t as nat),
{
    let mut j: u64 = 0;
    while j < 512
        invariant
            (t + 1) * 512 <= mem.len(),
            forall|i: nat| i < j ==> #[trigger] ent(mem@, t as nat, i) == 0,
        decreases 512 - j,
    {
        if mem[(t * 512 + j) as usize] != 0 {
            // WHY: `!zeroed` is an exists; this names its witness j in zeroed's own trigger term.
            assert(ent(mem@, t as nat, j as nat) != 0);
            return false;
        }
        j = j + 1;
    }
    true
}

// MILESTONE (optional: change or delete)
// Writing 0 into entry i of table f keeps every invariant, and no other word inside mem changes.
proof fn lemma_clear_entry(mem: Seq<u64>, mem1: Seq<u64>, cr3: nat, lvl: Map<nat, nat>, free: Seq<u64>, f: nat, i: nat)
    requires
        wf(mem, cr3, lvl),
        tree(mem, lvl),
        isolation(mem, lvl),
        permissive_upper(mem, lvl),
        free_ok(mem, lvl, free),
        lvl.contains_key(f),
        i < 512,
        mem1 == mem.update((f * 512 + i) as int, 0u64),
    ensures
        wf(mem1, cr3, lvl),
        tree(mem1, lvl),
        isolation(mem1, lvl),
        permissive_upper(mem1, lvl),
        free_ok(mem1, lvl, free),
        forall|g: nat, j: nat| (g + 1) * 512 <= mem.len() && j < 512 && (g != f || j != i)
            ==> #[trigger] ent(mem1, g, j) == ent(mem, g, j),
{
    // WHY: `&` means nothing outside bit_vector, so "the cleared word is not present" is unknown.
    assert(!pte_present(0u64)) by (bit_vector);
    assert forall|g: nat, j: nat| (g + 1) * 512 <= mem.len() && j < 512 && (g != f || j != i)
        implies #[trigger] ent(mem1, g, j) == ent(mem, g, j) by {}
}

// MILESTONE (optional: change or delete)
// Clearing va's leaf removes exactly va's page from view (the map_page_in_l1 frame argument, with
// remove instead of insert).
proof fn lemma_unmap_leaf_view(mem: Seq<u64>, mem1: Seq<u64>, cr3: nat, lvl: Map<nat, nat>, va: u64)
    requires
        wf(mem, cr3, lvl),
        tree(mem, lvl),
        va < 0x8000_0000_0000,
        va % 4096 == 0,
        walk(mem, cr3, va as nat) is Some,
        !pte_ps(l2_entry(mem, cr3, va as nat)),
        mem1 == mem.update((pte_frame(l2_entry(mem, cr3, va as nat)) * 512 + l1i(va as nat)) as int, 0u64),
    ensures
        view(mem1, cr3) == view(mem, cr3).remove((va / 4096) as nat),
{
    assert(!pte_present(0u64)) by (bit_vector);
    let key = (va / 4096) as nat;
    // WHY: one page at a time, in a lemma of its own: without it the solver does the tree argument
    // for every page at once only near the limit (fails at the strict --rlimit 5).
    assert forall|v: nat| v < 0x8_0000_0000 implies #[trigger] walk(mem1, cr3, v * 4096)
        == (if v == key { None } else { walk(mem, cr3, v * 4096) }) by {
        if v != key {
            lemma_other_page(mem, mem1, cr3, lvl, va, (v * 4096) as u64);
        }
    }
}

// Another page a keeps its translation: if its walk read the cleared word, its four indices
// would be va's (tree, level by level), so it would be va's page.
proof fn lemma_other_page(mem: Seq<u64>, mem1: Seq<u64>, cr3: nat, lvl: Map<nat, nat>, va: u64, a: u64)
    requires
        wf(mem, cr3, lvl),
        tree(mem, lvl),
        walk(mem, cr3, va as nat) is Some,
        !pte_ps(l2_entry(mem, cr3, va as nat)),
        forall|g: nat, j: nat| (g + 1) * 512 <= mem.len() && j < 512
            && (g != pte_frame(l2_entry(mem, cr3, va as nat)) || j != l1i(va as nat))
            ==> #[trigger] ent(mem1, g, j) == ent(mem, g, j),
        mem1.len() == mem.len(),
        a < 0x8000_0000_0000,
        va < 0x8000_0000_0000,
        a / 4096 != va / 4096,
    ensures
        walk(mem1, cr3, a as nat) == walk(mem, cr3, a as nat),
{
    if l1i(a as nat) == l1i(va as nat) && l2i(a as nat) == l2i(va as nat) && l3i(a as nat) == l3i(va as nat)
        && l4i(a as nat) == l4i(va as nat) {
        // WHY: true arithmetic, but too much for the solver among wf's and tree's quantifiers; the
        // bit-vector solver sees only these requires.
        assert(a / 0x1000u64 == va / 0x1000u64) by (bit_vector)
            requires
                a < 0x8000_0000_0000u64,
                va < 0x8000_0000_0000u64,
                (a / 0x80_0000_0000u64) % 512u64 == (va / 0x80_0000_0000u64) % 512u64,
                (a / 0x4000_0000u64) % 512u64 == (va / 0x4000_0000u64) % 512u64,
                (a / 0x20_0000u64) % 512u64 == (va / 0x20_0000u64) % 512u64,
                (a / 0x1000u64) % 512u64 == (va / 0x1000u64) % 512u64;
    }
}

// MILESTONE (optional: change or delete)
// Clearing an L2 entry that names an all-zero L1 table changes no translation: a walk through it
// read a 0 leaf before, and reads a 0 L2 entry now.
proof fn lemma_clear_parent_view(mem: Seq<u64>, mem2: Seq<u64>, cr3: nat, lvl: Map<nat, nat>, f: nat, i: nat)
    requires
        wf(mem, cr3, lvl),
        lvl.contains_key(f),
        lvl[f] == 2,
        i < 512,
        pte_present(ent(mem, f, i)),
        !pte_ps(ent(mem, f, i)),
        zeroed(mem, pte_frame(ent(mem, f, i))),
        mem2 == mem.update((f * 512 + i) as int, 0u64),
    ensures
        view(mem2, cr3) == view(mem, cr3),
{
    assert(!pte_present(0u64)) by (bit_vector);
}

// MILESTONE (optional: change or delete)
// After clearing that L2 entry, the L1 table t it named has no parent left (tree: it was t's only
// one), so t can leave lvl and join the free list with every invariant intact.
proof fn lemma_reclaim(mem: Seq<u64>, mem2: Seq<u64>, cr3: nat, lvl: Map<nat, nat>, free: Seq<u64>, f: nat, i: nat)
    requires
        wf(mem, cr3, lvl),
        tree(mem, lvl),
        isolation(mem, lvl),
        permissive_upper(mem, lvl),
        free_ok(mem, lvl, free),
        lvl.contains_key(f),
        lvl[f] == 2,
        i < 512,
        pte_present(ent(mem, f, i)),
        !pte_ps(ent(mem, f, i)),
        zeroed(mem, pte_frame(ent(mem, f, i))),
        mem2 == mem.update((f * 512 + i) as int, 0u64),
    ensures
        ({
            let t = pte_frame(ent(mem, f, i));
            &&& wf(mem2, cr3, lvl.remove(t))
            &&& tree(mem2, lvl.remove(t))
            &&& isolation(mem2, lvl.remove(t))
            &&& permissive_upper(mem2, lvl.remove(t))
            &&& free_ok(mem2, lvl.remove(t), free.push(t as u64))
        }),
{
    let t = pte_frame(ent(mem, f, i));
    lemma_clear_entry(mem, mem2, cr3, lvl, free, f, i);
    // t is an orphan: a present non-leaf entry naming t would share t with (f, i) in the old
    // mem, so by tree it would be (f, i), which is now 0.
    assert forall|g: nat, j: nat| lvl.contains_key(g) && 2 <= lvl[g] && j < 512 && pte_present(#[trigger] ent(mem2, g, j))
        && !(lvl[g] == 2 && pte_ps(ent(mem2, g, j))) implies pte_frame(ent(mem2, g, j)) != t by {
        assert(!pte_present(0u64)) by (bit_vector);
    }
}

impl PageTable {
    /* SKELETON · unmap_4k
      The five milestones above carry the proof; this method walks, writes, and calls them.
      1. Walk L4, L3, L2, L1 as translate does (M145): per level the index, the read
         mem[(f * 512 + i) as usize] (assert k4 < self.mem.len() before the first read), and
         `return None` on a non-present entry. The index form is free: l4i's own text on u64,
         (va / 0x80_0000_0000) % 512, needs no bridge; shift and mask, (va >> 39) & 0x1ff, needs
         M145's bit_vector bridge (the solution's form). The table frames f3, f2 and t need no
         bound assert: wf's quantifiers give their bounds when walk unfolds. Only the leaf frame
         needs one (step 2). Keep the L2 slot's word index k2 = f2 * 512 + i2 and the L1
         table's frame t. No PS test at L2: once e4, e3 and e2 are present, the requires rules
         PS = 1 out.
      2. pa = frame * 4096, after the leaf frame's bit_vector bound (frame < 2^40). va is
         4 KiB-aligned, so there is no offset.
      3. self.mem.set(k1 as usize, 0), then lemma_clear_entry and lemma_unmap_leaf_view on
         (mem before, mem after). Name both memories with `let ghost` (mem0 before the walk,
         mem1 after the write): the later steps argue about them.
           lemma_clear_entry: the cleared word is not present (R1), and the frame fact for
           every other word (R2, also one of its ensures). The rest is automatic.         R1 R2
           lemma_unmap_leaf_view: R1, then one assert forall over vpn v < 2^35: walk at
           v * 4096 is None for va's page and unchanged for every other page. "Unchanged" is a
           lemma of its own, for one address, so the lemma does not sit at the edge of the
           resource limit (checkpoints). A signature that works:
             proof fn lemma_other_page(mem, mem1, cr3, lvl, va: u64, a: u64), requires wf and
             tree of mem, va's walk Some and !pte_ps of its l2_entry, the frame fact (the last
             ensures of lemma_clear_entry, with f = pte_frame(l2_entry(..)), i = l1i(va)),
             mem1.len() == mem.len(), a and va < 2^47, a / 4096 != va / 4096; ensures
             walk(mem1, cr3, a) == walk(mem, cr3, a). Call it with a = (v * 4096) as u64. If a's
           walk read the cleared word, its L2 entry named t as va's does, so tree makes its L2,
           L3 and L4 slots va's, and its four indices are va's; one bit_vector assert (R3)
           turns that into a / 4096 == va / 4096. The IMap == then needs nothing.       R1 R3 W1
      4. table_is_zero(&self.mem, t): the scan; before `return false`, assert the nonzero word
         in ent's form, the witness for !zeroed.                                             R4
      5. If the scan says true: (a) the ensures' `if` condition reads the OLD mem (mem0), so
         prove it: an assert forall over i < 512, i != l1i(va), from the scan's fact at mem1
         and lemma_clear_entry's frame fact. (b) self.mem.set(k2 as usize, 0), then
         lemma_clear_parent_view (R1 is all it needs) and lemma_reclaim: call lemma_clear_entry,
         then show t has no parent left, an assert forall over the present non-leaf entries of
         the new mem with R1 inside its body (tree does the rest). (c) self.free.push(t) and
         remove t from the ghost lvl.                                                    R1 R5 W2
         The order inside (b) and inside (c) is free. The else branch needs nothing: the scan's
         ensures already refutes the condition. The ensures' mem equalities need no step either:
         each set gives `self.mem@ == old.update(k, 0)`, and k1, k2 are t * 512 + l1i(va) and
         l2_slot(mem0, cr3, va) by the walk's bridges.
      Checkpoints. With shift and mask but without the L4 bridge: "possible arithmetic underflow/overflow" on
      `cr3 * 512 + i4` and "assertion failed" on `assert(k4 < self.mem.len());`. Without that
      assert the errors shift with the file's layout (line positions, even the file name):
      overflow on `f3 * 512 + i3` and `f2 * 512 + i2` with "postcondition not satisfied" on the
      `match r` clause, or "Resource limit (rlimit) exceeded" on unmap_4k, alone or with the
      first overflow. Without the leaf frame bound: overflow on
      `((e1 & 0x000F_FFFF_FFFF_F000) >> 12) * 4096`. Without any one piece of steps 3 and 5 (a
      lemma call, 5a, the push, the lvl update): only "Resource limit (rlimit) exceeded" on
      unmap_4k. In the milestones: without R1 or without the frame forall in lemma_clear_entry,
      "postcondition not satisfied" on `wf(mem1, cr3, lvl)` and `tree(mem1, lvl)`; without R1 in
      lemma_unmap_leaf_view, "assertion failed" on its assert forall; without R3 inside the
      per-page lemma, or without R1 in lemma_clear_parent_view, "Resource limit (rlimit)
      exceeded" on that lemma; without the per-page lemma call, lemma_unmap_leaf_view is at the
      edge: "Resource limit (rlimit) exceeded" at the strict --rlimit 5, a pass at your 10 in
      this solution's layout, rlimit at 10 in an earlier one; without the no-parent assert forall,
      "postcondition not satisfied" with ✘ on `wf(old(mem2), old(cr3), old(lvl).remove(t))`,
      and without R1 inside it, "assertion failed" on it; without the scan's witness assert,
      "postcondition not satisfied" on `b == zeroed(mem@, t as nat),`.
    */
// BEGIN SPEC
    fn unmap_4k(&mut self, va: u64) -> (r: Option<u64>)
        requires
            old(self).wf(),
            va < 0x8000_0000_0000,
            va % 4096 == 0,
            !(walk(old(self).mem@, old(self).cr3 as nat, va as nat) is Some
                && pte_ps(l2_entry(old(self).mem@, old(self).cr3 as nat, va as nat))),
        ensures
            final(self).wf(),
            final(self).cr3 == old(self).cr3,
            match r {
                None => !view(old(self).mem@, old(self).cr3 as nat).contains_key((va / 4096) as nat)
                    && *final(self) == *old(self),
                Some(pa) => {
                    let vw = view(old(self).mem@, old(self).cr3 as nat);
                    let t = pte_frame(l2_entry(old(self).mem@, old(self).cr3 as nat, va as nat));
                    // mem with va's leaf (entry l1i(va) of t) set to 0
                    let m1 = old(self).mem@.update((t * 512 + l1i(va as nat)) as int, 0u64);
                    &&& vw.contains_key((va / 4096) as nat)
                    &&& pa == vw[(va / 4096) as nat].pa
                    &&& view(final(self).mem@, final(self).cr3 as nat) == vw.remove((va / 4096) as nat)
                    &&& if forall|i: nat| i < 512 && i != l1i(va as nat) ==> #[trigger] ent(old(self).mem@, t, i) == 0 {
                        &&& final(self).mem@ == m1.update(l2_slot(old(self).mem@, old(self).cr3 as nat, va as nat) as int, 0u64)
                        &&& final(self).lvl@ == old(self).lvl@.remove(t)
                        &&& final(self).free@ == old(self).free@.push(t as u64)
                    } else {
                        &&& final(self).mem@ == m1
                        &&& final(self).lvl@ == old(self).lvl@
                        &&& final(self).free@ == old(self).free@
                    }
                },
            },
// END SPEC
    {
        let cr3 = self.cr3;
        let ghost mem0 = self.mem@;
        let ghost lvl = self.lvl@;
        // L4, L3, L2: index, read, present check (as in translate).
        let i4 = (va >> 39) & 0x1ff;
        assert((va >> 39u64) & 0x1ffu64 == (va / 0x80_0000_0000u64) % 512u64) by (bit_vector);
        let k4 = cr3 * 512 + i4;
        assert(k4 < self.mem.len());
        let e4 = self.mem[k4 as usize];
        if e4 & 1 == 0 { return None; }
        let f3 = (e4 & 0x000F_FFFF_FFFF_F000) >> 12;
        let i3 = (va >> 30) & 0x1ff;
        assert((va >> 30u64) & 0x1ffu64 == (va / 0x4000_0000u64) % 512u64) by (bit_vector);
        let e3 = self.mem[(f3 * 512 + i3) as usize];
        if e3 & 1 == 0 { return None; }
        let f2 = (e3 & 0x000F_FFFF_FFFF_F000) >> 12;
        let i2 = (va >> 21) & 0x1ff;
        assert((va >> 21u64) & 0x1ffu64 == (va / 0x20_0000u64) % 512u64) by (bit_vector);
        let k2 = f2 * 512 + i2;
        let e2 = self.mem[k2 as usize];
        if e2 & 1 == 0 { return None; }
        // No PS test: with e4, e3, e2 present, a PS = 1 L2 entry would make walk Some, which the
        // requires rules out.
        let t = (e2 & 0x000F_FFFF_FFFF_F000) >> 12;
        let i1 = (va >> 12) & 0x1ff;
        assert((va >> 12u64) & 0x1ffu64 == (va / 0x1000u64) % 512u64) by (bit_vector);
        let k1 = t * 512 + i1;
        let e1 = self.mem[k1 as usize];
        if e1 & 1 == 0 { return None; }
        assert(((e1 & 0x000F_FFFF_FFFF_F000u64) >> 12u64) < 0x100_0000_0000u64) by (bit_vector);
        let pa = ((e1 & 0x000F_FFFF_FFFF_F000) >> 12) * 4096;
        // Clear the leaf.
        self.mem.set(k1 as usize, 0);
        proof {
            lemma_clear_entry(mem0, self.mem@, cr3 as nat, lvl, self.free@, t as nat, i1 as nat);
            lemma_unmap_leaf_view(mem0, self.mem@, cr3 as nat, lvl, va);
        }
        let ghost mem1 = self.mem@;
        if table_is_zero(&self.mem, t) {
            proof {
                // WHY: the ensures' condition reads the OLD mem; the scan saw the new one.
                assert forall|i: nat| i < 512 && i != l1i(va as nat) implies #[trigger] ent(mem0, t as nat, i) == 0 by {
                    assert(ent(mem1, t as nat, i) == 0);
                }
            }
            // Reclaim t: clear its parent entry, then move t from lvl to free.
            self.mem.set(k2 as usize, 0);
            proof {
                lemma_clear_parent_view(mem1, self.mem@, cr3 as nat, lvl, f2 as nat, i2 as nat);
                lemma_reclaim(mem1, self.mem@, cr3 as nat, lvl, self.free@, f2 as nat, i2 as nat);
            }
            self.free.push(t);
            proof { self.lvl@ = self.lvl@.remove(t as nat); }
        }
        Some(pa)
    }

}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Prove the milestones first, in file order; each takes a few lines. In every one the first
    missing fact is R1: a word set to 0 is not present, which only bit_vector knows. Then
    unmap_4k is M145's walk plus two writes and the calls, in the SKELETON's order. A bare
    "rlimit exceeded" on unmap_4k means a call, a step of 5 or the first read's assert is
    missing, not a wrong lemma.
H2. lemma_clear_entry: R1 and R2's frame forall. lemma_unmap_leaf_view: R1 and an assert forall
    over pages that calls a per-page lemma for every page but va's; that lemma needs only "same
    four indices, so same page" by bit_vector (R3, in an `if` on the four equalities). Clearing
    the parent: R1. lemma_reclaim: lemma_clear_entry, then "no present non-leaf entry of the new
    mem names t". In unmap_4k, the reclaim branch proves the ensures' condition about mem0.
H3. assert(!pte_present(0u64)) by (bit_vector);
    assert forall|g: nat, j: nat| (g + 1) * 512 <= mem.len() && j < 512 && (g != f || j != i)
        implies #[trigger] ent(mem1, g, j) == ent(mem, g, j) by {}
    assert forall|v: nat| v < 0x8_0000_0000 implies #[trigger] walk(mem1, cr3, v * 4096)
        == (if v == key { None } else { walk(mem, cr3, v * 4096) }) by {
        if v != key { lemma_other_page(mem, mem1, cr3, lvl, va, (v * 4096) as u64); } }
    no parent: assert forall|g: nat, j: nat| lvl.contains_key(g) && 2 <= lvl[g] && j < 512
        && pte_present(#[trigger] ent(mem2, g, j)) && !(lvl[g] == 2 && pte_ps(ent(mem2, g, j)))
        implies pte_frame(ent(mem2, g, j)) != t by { assert(!pte_present(0u64)) by (bit_vector); }
    unmap_4k, 5a: assert forall|i: nat| i < 512 && i != l1i(va as nat)
        implies #[trigger] ent(mem0, t as nat, i) == 0 by { assert(ent(mem1, t as nat, i) == 0); }
*/
