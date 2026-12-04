// M147 | Map a page into an existing PT | 15-20 min | PTE by bit_vector, Vec::set, frame fact, IMap view refinement, tree uniqueness lemma, same-page bit_vector
// GOAL
//   Map one 4 KiB page, as a kernel's map_page does when va's page table (its L1 table) already
//   exists. The paging subset is M145's 'x86-64 4KP+2MP' (the frozen model text below). mem is
//   physical memory as 8-byte words, cr3 the frame of the L4 table, lvl a ghost map from each
//   page-table frame to its level, and l1 the frame of the L1 table that the walk for va reaches
//   (walk_l1). Write ONE word and change nothing else (mem keeps its length): slot l1i(va) of
//   table l1, empty (0) before, becomes exactly pa | 1 | 4 | (2 if w) | (2^63 unless x), that is
//   present (P, bit 0), user (US, bit 2), RW (bit 1) = w, NX (bit 63) = !x, address pa, and no
//   other bit (in particular not Global, bit 8, which would keep the page's TLB entry across a
//   CR3 switch). Prove that view, an IMap from each virtual page number vpn < 2^35 to the
//   translation of its first byte vpn * 4096, gains exactly the key va / 4096, with
//   Tr { pa, perm: Perm { w, u: true, x } }, and that wf, tree, isolation and permissive_upper
//   (below) still hold with the same lvl. va and pa are 4 KiB-aligned, va < 2^47, pa < 2^52, and
//   pa's frame is not a page-table frame.
//
// GUIDE
//   Entries R1–R5 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use vstd::imap::IMap;

verus! {

/* SKELETON · map_in_l1
  Three exec lines (the index, the entry, mem.set) and ghost asserts between them; the work
  is the proof that the view changed by exactly one key.
  1. The slot: i1 = (va >> 12) & 0x1ff, and M145's bit_vector bridge to l1i(va).        (M145 R1)
  2. The entry: e = pa | P | US | (RW if w) | (NX unless x), the flags as if-expressions,
     then ONE bit_vector assert of everything the proof needs about e: present, not PS,
     RW == w, US, NX == !x, and (e & address mask) >> 12 == pa / 4096. Restate e's
     definition and the facts about pa in its requires. Steps 1 and 2 may come in either
     order.                                                                                R1
  3. Write it: assert(l1 * 512 + i1 < mem.len()); then mem.set((l1 * 512 + i1) as usize, e).
     wf bounds the index once walk_l1 unfolds; the assert makes the usize cast exact. With
     it the ensures on final(mem)@ (one word changed, to exactly e) holds by itself.       R2
  4. In a proof block, the frame fact: every entry other than (l1, i1) is unchanged, an
     assert forall with #[trigger] ent(mem@, f, i). It is what lets wf, tree, isolation and
     permissive_upper of the old memory speak about the new one: with it, all four
     invariants hold with no further step.                                              R3 W1
  5. A helper proof fn of your own (outside the spec): an address a < 2^47 in another page
     than va (a / 4096 != va / 4096) translates as before, walk(new, cr3, a) == walk(old,
     cr3, a). Its requires: wf and tree of the old memory, walk_l1(old, cr3, va) == Some(l1),
     the frame fact of step 4, and the bounds. Its body is one case split. If a's walk also
     reaches table l1 at slot l1i(va), then tree says it came through the same L2, L3 and L4
     entries, so all four indices of a and va agree, and one bit_vector assert puts a and va
     in the same page: a contradiction. Otherwise a's walk reads only unchanged entries, and
     the solver sees that by itself.                                                        R4
  6. The view, page by page: an assert forall over vpn < 2^35 that
       walk(mem@, cr3, vpn * 4096) == (if vpn == va / 4096 { Some(the new Tr) } else { the old walk })
     with #[trigger] on the new walk, calling step 5's lemma in its by-block when vpn is not
     va's page. va's own page needs no step: permissive_upper makes the upper levels' AND
     all-true, and step 2 gives the leaf. view's IMap equality then follows by itself.       R5
  Checkpoints. Without step 1's bridge: "assertion failed" on the step 3 assert and on the
  step 4 assert forall. Without step 2's assert: "assertion failed" on the step 6 assert
  forall and "postcondition not satisfied" on `isolation(final(mem)@, lvl)`. Without step 3's
  assert: "assertion failed" on the step 4 assert forall, and "Resource limit (rlimit)
  exceeded" on map_in_l1. Without step 4, or without step 6: "Resource limit (rlimit)
  exceeded" on map_in_l1. Without step 5's bit_vector assert: "Resource limit (rlimit)
  exceeded" on the lemma; with the assert but without the case split around it: "requires
  not satisfied" on the assert's index lines.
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

// permissive_upper: every non-leaf entry allows everything (RW = 1, US = 1, NX = 0), as Linux's
// user-space tables do (its kernel-half upper entries have US = 0), so a page's permission is its
// leaf's.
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

// The L1 table (page table) that walk reaches for va: the frame named by va's L2 entry, when the
// L4, L3 and L2 entries are present and the L2 entry is not a 2 MiB page.
spec fn walk_l1(mem: Seq<u64>, cr3: nat, va: nat) -> Option<nat> {
    let e4 = ent(mem, cr3, l4i(va));
    let e3 = ent(mem, pte_frame(e4), l3i(va));
    let e2 = ent(mem, pte_frame(e3), l2i(va));
    if pte_present(e4) && pte_present(e3) && pte_present(e2) && !pte_ps(e2) { Some(pte_frame(e2)) } else { None }
}

fn map_in_l1(mem: &mut Vec<u64>, cr3: u64, l1: u64, va: u64, pa: u64, w: bool, x: bool, Ghost(lvl): Ghost<Map<nat, nat>>)
    requires
        wf(old(mem)@, cr3 as nat, lvl),
        tree(old(mem)@, lvl),
        isolation(old(mem)@, lvl),
        permissive_upper(old(mem)@, lvl),
        va < 0x8000_0000_0000,
        va % 4096 == 0,
        pa < 0x10_0000_0000_0000,
        pa % 4096 == 0,
        walk_l1(old(mem)@, cr3 as nat, va as nat) == Some(l1 as nat),
        ent(old(mem)@, l1 as nat, l1i(va as nat)) == 0,
        !lvl.contains_key((pa / 4096) as nat),
    ensures
        wf(final(mem)@, cr3 as nat, lvl),
        tree(final(mem)@, lvl),
        isolation(final(mem)@, lvl),
        permissive_upper(final(mem)@, lvl),
        view(final(mem)@, cr3 as nat) == view(old(mem)@, cr3 as nat).insert(
            (va / 4096) as nat,
            Tr { pa: pa as nat, perm: Perm { w: w, u: true, x: x } },
        ),
        final(mem)@ == old(mem)@.update(
            (l1 * 512 + l1i(va as nat)) as int,
            pa | 1u64 | 4u64 | (if w { 2u64 } else { 0u64 }) | (if x { 0u64 } else { 0x8000_0000_0000_0000u64 }),
        ),
// END SPEC
{
    // The slot: bits 12..20 of va, bridged to the spec's l1i(va) as in M145.
    let i1 = (va >> 12) & 0x1ff;
    assert((va >> 12u64) & 0x1ffu64 == (va / 0x1000u64) % 512u64) by (bit_vector);
    // The leaf entry: P and US set, RW if w, NX unless x, address pa.
    let e = pa | 1 | 4 | (if w { 2 } else { 0 }) | (if x { 0 } else { 0x8000_0000_0000_0000 });
    // WHY: the bit-vector solver sees only this assert's requires, not the `let` that built e.
    assert(pte_present(e) && !pte_ps(e) && pte_rw(e) == w && pte_us(e) && pte_nx(e) == !x
        && (e & 0x000F_FFFF_FFFF_F000u64) >> 12u64 == pa / 0x1000u64) by (bit_vector)
        requires e == pa | 1u64 | 4u64 | (if w { 2u64 } else { 0u64 }) | (if x { 0u64 } else { 0x8000_0000_0000_0000u64 }),
            pa < 0x10_0000_0000_0000u64, pa % 0x1000u64 == 0u64;
    // WHY: compares with the Vec's length, so the usize cast below is exact (M145 R3).
    assert(l1 * 512 + i1 < mem.len());
    mem.set((l1 * 512 + i1) as usize, e);
    proof {
        // The frame fact: every entry but (l1, i1) is unchanged.
        assert forall|f: nat, i: nat| i < 512 && (f != l1 || i != i1) implies #[trigger] ent(mem@, f, i) == ent(old(mem)@, f, i) by {}
        // The view, page by page. WHY: vpn occurs only inside vpn * 4096, so Verus cannot choose a
        // trigger by itself; the new walk is the term the IMap comparison produces.
        let key = (va / 4096) as nat;
        let tr = Tr { pa: pa as nat, perm: Perm { w: w, u: true, x: x } };
        assert forall|vpn: nat| vpn < 0x8_0000_0000 implies #[trigger] walk(mem@, cr3 as nat, vpn * 4096) == (if vpn == key { Some(tr) } else { walk(old(mem)@, cr3 as nat, vpn * 4096) }) by {
            if vpn != key {
                other_page(old(mem)@, mem@, cr3 as nat, lvl, l1 as nat, va, (vpn * 4096) as u64);
            }
        }
    }
}

// A page other than va's translates as before: its walk never reads the one entry written.
proof fn other_page(old: Seq<u64>, new: Seq<u64>, cr3: nat, lvl: Map<nat, nat>, l1: nat, va: u64, a: u64)
    requires
        wf(old, cr3, lvl),
        tree(old, lvl),
        walk_l1(old, cr3, va as nat) == Some(l1),
        forall|f: nat, i: nat| i < 512 && (f != l1 || i != l1i(va as nat)) ==> #[trigger] ent(new, f, i) == ent(old, f, i),
        a < 0x8000_0000_0000, va < 0x8000_0000_0000, a / 4096 != va / 4096,
    ensures
        walk(new, cr3, a as nat) == walk(old, cr3, a as nat),
{
    if walk_l1(old, cr3, a as nat) == Some(l1) && l1i(a as nat) == l1i(va as nat) {
        // tree: a reached l1 through the same L2, L3 and L4 entries as va, so all four indices
        // agree. Then a and va are in the same page, which contradicts the requires.
        assert(a / 0x1000u64 == va / 0x1000u64) by (bit_vector)
            requires a < 0x8000_0000_0000u64, va < 0x8000_0000_0000u64,
                (a / 0x80_0000_0000u64) % 512u64 == (va / 0x80_0000_0000u64) % 512u64,
                (a / 0x4000_0000u64) % 512u64 == (va / 0x4000_0000u64) % 512u64,
                (a / 0x20_0000u64) % 512u64 == (va / 0x20_0000u64) % 512u64,
                (a / 0x1000u64) % 512u64 == (va / 0x1000u64) % 512u64;
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Three exec lines (index, entry, Vec::set) as in W1, with R1's bit_vector assert for the entry
    and R2's exact cast (a ghost assert before the write); then a proof block: the frame fact
    (R3), and the view compared page by page (R5), with a lemma of your own for the pages that
    did not change.
H2. The lemma: for a in another page than va, walk(new, cr3, a) == walk(old, cr3, a). It needs
    wf and tree of the old memory, walk_l1 for va, the frame fact as a requires, and a, va <
    2^47. Body: if a's walk reaches l1 at the same slot, the four indices of a and va agree
    (tree does that by itself) and a bit_vector assert on u64 puts them in the same page (R4).
    In the main proof, call it inside an assert forall over vpn (R5), trigger on the new walk.
H3. With i1 = (va >> 12) & 0x1ff (step 1), and in the proof block
        let key = (va / 4096) as nat;
        let tr = Tr { pa: pa as nat, perm: Perm { w: w, u: true, x: x } };
    assert forall|f: nat, i: nat| i < 512 && (f != l1 || i != i1)
        implies #[trigger] ent(mem@, f, i) == ent(old(mem)@, f, i) by {}
    assert forall|vpn: nat| vpn < 0x8_0000_0000 implies #[trigger] walk(mem@, cr3 as nat, vpn * 4096)
        == (if vpn == key { Some(tr) } else { walk(old(mem)@, cr3 as nat, vpn * 4096) })
        by { if vpn != key { other_page(old(mem)@, mem@, cr3 as nat, lvl, l1 as nat, va, (vpn * 4096) as u64); } }
    In other_page: if walk_l1(old, cr3, a as nat) == Some(l1) && l1i(a as nat) == l1i(va as nat) {
        assert(a / 0x1000u64 == va / 0x1000u64) by (bit_vector) requires a < 0x8000_0000_0000u64,
            va < 0x8000_0000_0000u64, (a / 0x80_0000_0000u64) % 512u64 == (va / 0x80_0000_0000u64) % 512u64, …; }
*/
