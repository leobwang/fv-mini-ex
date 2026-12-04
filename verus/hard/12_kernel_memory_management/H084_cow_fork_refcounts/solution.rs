// H084 | Copy-on-write fork | 1.5-2 h | recursive count over a Seq of Option tuples, count lemmas over Seq::update, lemma with a forall ensures, count-zero and count-bound lemma, writable-implies-exclusive invariant, Vec::pop from a duplicate-free free list, copy loop over a Vec window, loop invariant over two halves of a Vec, trigger on an offset index, abstraction function refined by eager copy, milestones [R57]
// GOAL
//   Unix fork gives the child a copy of the parent's memory. Linux copies nothing at fork: both
//   address spaces map the same physical frames read-only, a reference count per frame says how
//   many mappings use it, and the first write to a shared page copies it (copy-on-write, COW).
//   Model: 2 address spaces s = 0 (parent) and s = 1 (child) of 8 pages each, and 16 physical
//   frames of 4 words (a real frame has 512). pt[s * 8 + p] is space s's entry for page p: None
//   (unmapped) or Some((f, w)), frame f, writable iff w. frame(e) is e's frame, writable(e) its w,
//   and maps_to(e, f) says e is Some with frame f. data[f * 4 + o] is word o (o < 4) of frame f.
//   cnt[f] is frame f's reference count, and free is the free list. refs(pt, f) is the number of
//   entries of pt that map f. The abstraction function read(pt, data, s, p, o) is what space s
//   reads at word o of page p: Some(word), or None when the page is unmapped.
//   wf(): pt has 16 entries, cnt 16, data 64; every mapped frame is < 16; cnt[f] == refs(pt, f)
//   for every frame f; free has no duplicates, holds frames < 16, and lists exactly the frames
//   with count 0; a writable entry's frame has count 1 (Linux: writable implies exclusive).
//   Prove that COW behaves like an eager copy, keeping wf():
//   1. fork(), space 1 empty: afterwards space 1 reads what space 0 read, space 0 reads what it
//      read, and nothing is copied or allocated (data and free are unchanged).
//   2. write(s, p, o, v), page p mapped in space s: afterwards (s, p, o) reads Some(v), and every
//      other (space, page, word) reads what it read before, in particular all of the other space.
//      A shared page must be copied to a free frame first. write requires a free frame even when
//      it does not copy (one always exists when a copy is needed, by counting, but that proof is
//      not part of this problem).
//   A count is at most 16 (there are 16 entries), so a u32 count cannot overflow, but the verifier
//   needs that bound proved (lemma_refs_bound).
//
// GUIDE
//   Entries R1–R8 and worked combinations W1–W2: one per construct, each an experiment (toggle
//   its step, see the error it fixes). M156's entries (a count spec peeling the last entry, its
//   induction lemmas, a witness with choose) are assumed.
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The two methods below have a SKELETON: the order in which those entries are used. The
//   MILESTONE helpers are named in them.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
spec fn frame(e: Option<(u64, bool)>) -> nat {
    e->Some_0.0 as nat
}

spec fn writable(e: Option<(u64, bool)>) -> bool {
    e is Some && e->Some_0.1
}

spec fn maps_to(e: Option<(u64, bool)>, f: nat) -> bool {
    e is Some && frame(e) == f
}

spec fn refs(pt: Seq<Option<(u64, bool)>>, f: nat) -> nat
    decreases pt.len(),
{
    if pt.len() == 0 { 0 } else { refs(pt.drop_last(), f) + if maps_to(pt.last(), f) { 1nat } else { 0nat } }
}

spec fn read(pt: Seq<Option<(u64, bool)>>, data: Seq<u64>, s: int, p: int, o: int) -> Option<u64> {
    match pt[s * 8 + p] {
        Some((f, _)) => Some(data[f * 4 + o]),
        None => None,
    }
}

struct CowMem {
    pt: Vec<Option<(u64, bool)>>,
    cnt: Vec<u32>,
    data: Vec<u64>,
    free: Vec<u64>,
}

impl CowMem {
    spec fn wf(&self) -> bool {
        &&& self.pt.len() == 16
        &&& self.cnt.len() == 16
        &&& self.data.len() == 64
        &&& forall|k: int| 0 <= k < 16 && #[trigger] self.pt@[k] is Some ==> frame(self.pt@[k]) < 16
        &&& forall|f: nat| f < 16 ==> #[trigger] self.cnt@[f as int] == refs(self.pt@, f)
        &&& self.free@.no_duplicates()
        &&& forall|i: int| 0 <= i < self.free.len() ==> #[trigger] self.free@[i] < 16
        &&& forall|f: u64| f < 16 ==> (#[trigger] self.free@.contains(f) <==> self.cnt@[f as int] == 0)
        &&& forall|k: int| 0 <= k < 16 && writable(#[trigger] self.pt@[k]) ==> self.cnt@[frame(self.pt@[k]) as int] == 1
    }
}
// END SPEC

// MILESTONE (optional: change or delete)
proof fn lemma_refs_update(pt: Seq<Option<(u64, bool)>>, i: int, e: Option<(u64, bool)>)
    requires
        0 <= i < pt.len(),
    ensures
        forall|f: nat| (#[trigger] refs(pt.update(i, e), f)) + (if maps_to(pt[i], f) { 1nat } else { 0nat })
            == refs(pt, f) + (if maps_to(e, f) { 1nat } else { 0nat }),
    decreases pt.len(),
{
    if i < pt.len() - 1 {
        lemma_refs_update(pt.drop_last(), i, e);
        assert(pt.update(i, e).drop_last() =~= pt.drop_last().update(i, e));
        assert forall|f: nat| (#[trigger] refs(pt.update(i, e), f)) + (if maps_to(pt[i], f) { 1nat } else { 0nat })
            == refs(pt, f) + (if maps_to(e, f) { 1nat } else { 0nat }) by {
            // WHY: the induction hypothesis is a forall; its trigger term must be mentioned at f.
            assert(refs(pt.drop_last().update(i, e), f) + (if maps_to(pt[i], f) { 1nat } else { 0nat })
                == refs(pt.drop_last(), f) + (if maps_to(e, f) { 1nat } else { 0nat }));
        }
    } else {
        assert(pt.update(i, e).drop_last() =~= pt.drop_last());
    }
}

// MILESTONE (optional: change or delete)
proof fn lemma_refs_bound(pt: Seq<Option<(u64, bool)>>, f: nat)
    ensures
        refs(pt, f) <= pt.len(),
        refs(pt, f) == 0 ==> forall|j: int| 0 <= j < pt.len() ==> !maps_to(#[trigger] pt[j], f),
    decreases pt.len(),
{
    if pt.len() > 0 {
        lemma_refs_bound(pt.drop_last(), f);
        assert forall|j: int| 0 <= j < pt.len() - 1 implies #[trigger] pt[j] == pt.drop_last()[j] by {}
    }
}

// MILESTONE (optional: change or delete)
proof fn lemma_pop(fr: Seq<u64>)
    requires
        fr.len() > 0,
        fr.no_duplicates(),
    ensures
        fr.contains(fr.last()),
        forall|x: u64| #[trigger] fr.drop_last().contains(x) <==> (fr.contains(x) && x != fr.last()),
{
    assert forall|x: u64| #[trigger] fr.drop_last().contains(x) <==> (fr.contains(x) && x != fr.last()) by {
        if fr.contains(x) && x != fr.last() {
            let i = choose|i: int| 0 <= i < fr.len() && fr[i] == x;
            assert(fr.drop_last()[i] == x);
        }
    }
}

impl CowMem {
    // MILESTONE (optional: change or delete)
    proof fn lemma_sole(&self, k: int, j: int)
        requires
            self.wf(),
            0 <= k < 16,
            0 <= j < 16,
            j != k,
            self.pt@[k] is Some,
            self.cnt@[frame(self.pt@[k]) as int] == 1,
        ensures
            !maps_to(self.pt@[j], frame(self.pt@[k])),
    {
        let pt = self.pt@;
        let f = frame(pt[k]);
        lemma_refs_update(pt, k, None);
        lemma_refs_bound(pt.update(k, None), f);
        assert(pt.update(k, None)[j] == pt[j]);
    }

    /* SKELETON · fork
      Three milestones first (outside the spec regions). The first two are inductions on the
      sequence pt that peel the last entry, as refs does: decreases pt.len(), and the recursive
      call at pt.drop_last() is the induction hypothesis.
      1. lemma_refs_update(pt, i, e): replacing entry i by e lowers refs(., f) by one at the old
         entry's frame and raises it by one at e's frame, for every frame f at once (a forall
         ensures, so one call serves every frame wf() talks about). Written without subtraction:
         refs(new, f) + [old entry maps f] == refs(pt, f) + [e maps f], each [..] an `if` giving
         1nat or 0nat. Case i < pt.len() - 1: the recursive call, an =~= assert that commutes
         update with drop_last, and an assert forall over f that mentions the hypothesis at f.
         Case i == pt.len() - 1: one =~= assert.                                          R1 R2
      2. lemma_refs_bound(pt, f): refs(pt, f) <= pt.len(), and refs(pt, f) == 0 ==> no entry of
         pt maps f. After the recursive call, say that pt and pt.drop_last() agree below the
         last index.                                                                         R3
      3. lemma_sole(k, j): if entry k maps a frame whose count is 1, entry j != k does not map
         it. Clear entry k (lemma_refs_update with None): the count of its frame drops to 0,
         and lemma_refs_bound says nobody else maps it.                                      W1
      Then the body: one loop, for p in 0..8, that shares page p.
      4. Read self.pt[p]. On Some((f, _)): set entries p and 8 + p to Some((f, false)) and add 1
         to cnt[f]. On None nothing changes.
      5. Before the writes, in a proof block, with the old pt named (let ghost), the facts that
         keep wf() (their order is free):
           lemma_refs_update at p, and again at 8 + p on the pt after the first write;       R2
           lemma_refs_bound at the old pt and f: f is mapped, so cnt[f] >= 1 (f is not free),
             and cnt[f] <= 16, so `+ 1` cannot overflow;                                     R3
           an assert forall: every other writable entry maps a frame other than f (lemma_sole
             at that entry and p). After this step f has two mappings, so a writable entry on
             f would break wf().                                                             W1
      6. Invariants, by role (the formulas are yours):
           wf() holds after every page;                                                      R5
           entries 0..7 keep being mapped or unmapped, and keep their frame;
           entry 8 + q copies entry q for every q < p. Trigger it on the entry 8 + q: read
             unfolds to pt[1 * 8 + p], a term of that shape, never to pt[p];                  R4
           entries 8 + q for q >= p are still None.
      Checkpoints, each a step deleted from the solution. The wf() invariant: "postcondition
      not satisfied" on final(self).wf(), and "precondition not satisfied" at `self.pt[p]` and
      at the first lemma_refs_update call (Verus stops there: "not all errors may have been
      reported"). Either "keep" invariant of entries 0..7: "postcondition not satisfied" on
      both read ensures. The copy invariant, or the same with its trigger on pt[q]:
      "postcondition not satisfied" on the space-1 read ensures. The None invariant: "invariant
      not satisfied at end of loop body" on wf() and on the copy invariant. lemma_refs_bound:
      the same on wf(), and "possible arithmetic underflow/overflow" on `c + 1`. Either
      lemma_refs_update call, or the assert forall: "invariant not satisfied at end of loop
      body" on wf(). In lemma_refs_update: without the =~= assert of the last-entry case,
      "postcondition not satisfied"; without the other =~= assert, or without the mention
      inside the assert forall, "assertion failed" on the assert forall. In lemma_refs_bound,
      without the assert forall: "postcondition not satisfied" on the zero clause. In
      lemma_sole, without any one of its three lines: "postcondition not satisfied".
    */
// BEGIN SPEC
    fn fork(&mut self)
        requires
            old(self).wf(),
            forall|q: int| 8 <= q < 16 ==> old(self).pt@[q] is None,
        ensures
            final(self).wf(),
            final(self).data@ == old(self).data@,
            final(self).free@ == old(self).free@,
            forall|p: int, o: int| 0 <= p < 8 && 0 <= o < 4
                ==> #[trigger] read(final(self).pt@, final(self).data@, 0, p, o) == read(old(self).pt@, old(self).data@, 0, p, o),
            forall|p: int, o: int| 0 <= p < 8 && 0 <= o < 4
                ==> #[trigger] read(final(self).pt@, final(self).data@, 1, p, o) == read(old(self).pt@, old(self).data@, 0, p, o),
// END SPEC
    {
        for p in 0..8usize
            invariant
                self.wf(),
                forall|q: int| 0 <= q < 8 ==> (#[trigger] self.pt@[q] is Some <==> old(self).pt@[q] is Some),
                forall|q: int| 0 <= q < 8 ==> frame(#[trigger] self.pt@[q]) == frame(old(self).pt@[q]),
                // WHY: read(.., 1, p, o) unfolds to pt[1 * 8 + p]; a trigger on pt[q] would never fire.
                forall|q: int| 0 <= q < p ==> #[trigger] self.pt@[8 + q] == self.pt@[q],
                forall|q: int| p + 8 <= q < 16 ==> #[trigger] self.pt@[q] is None,
        {
            match self.pt[p] {
                Some((f, _)) => {
                    let ghost pt0 = self.pt@;
                    let ghost pt1 = pt0.update(p as int, Some((f, false)));
                    proof {
                        lemma_refs_update(pt0, p as int, Some((f, false)));
                        lemma_refs_update(pt1, 8 + p, Some((f, false)));
                        // WHY: cnt[f] >= 1 (f is not free) and cnt[f] <= 16 (so `c + 1` cannot overflow).
                        lemma_refs_bound(pt0, f as nat);
                        assert forall|k: int| 0 <= k < 16 && k != p && writable(#[trigger] pt0[k]) implies frame(pt0[k]) != f by {
                            self.lemma_sole(k, p as int);
                        }
                    }
                    self.pt.set(p, Some((f, false)));
                    self.pt.set(8 + p, Some((f, false)));
                    let c = self.cnt[f as usize];
                    self.cnt.set(f as usize, c + 1);
                },
                None => {},
            }
        }
    }

    /* SKELETON · write
      One more milestone first (outside the spec regions):
      1. lemma_pop(fr), for a free list fr with no duplicates and at least one entry: fr contains
         its last entry, and the list without it, fr.drop_last(), contains exactly the other
         entries of fr. The second part is an assert forall over x; in its by block, for an x
         of fr other than the last, choose its index and say that fr.drop_last() has x there.  R6
      Then the body:
      2. k = (s * 8 + p) as usize, (f, w) = self.pt[k].unwrap(), and name the old pt.
      3. Exclusive page, when w or cnt[f] == 1 (count 1, whatever the writable bit): nobody
         else maps f, so write in place. Prove first (an assert forall over the other entries
         j, calling lemma_sole) that no other entry maps f, and call lemma_refs_update at k for
         the new entry Some((f, true)). Then make the entry writable and set data[f * 4 + o]
         to v.                                                                                W1
      4. Shared page, otherwise (cnt[f] >= 2): copy-on-write.
         a. In a proof block: lemma_refs_bound at the old pt and f (so cnt[f] >= 2 and f is not
            free), and lemma_pop on the free list (named first with let ghost).
         b. Pop g from the free list. Then assert that the free list is the old one with its
            last entry dropped: lemma_pop's forall is triggered on that drop_last term.      R7
         c. Copy frame f's 4 words to frame g with a loop for j in 0..4. Invariants: data's
            length, g < 16 and f < 16 restated, every word outside g's first j words unchanged,
            and g's first j words equal f's.                                                 R8
         d. Set data[g * 4 + o] to v. In a proof block: lemma_refs_bound at the old pt and g (g
            was free, so no entry maps it, so the new words are seen through entry k only),
            and lemma_refs_update at k for the new entry Some((g, true)).
         e. Map entry k to Some((g, true)), lower cnt[f] by one, and set cnt[g] to 1.         W2
      Checkpoints, each a step deleted from the solution. Step 3's assert forall: "postcondition
      not satisfied" on the read ensures. Step 3's lemma_refs_update: "postcondition not
      satisfied" on final(self).wf(), ✘ on the count clause. lemma_refs_bound at f in step 4a:
      "possible arithmetic underflow/overflow" on `c - 1`. lemma_pop: "postcondition not
      satisfied" on final(self).wf() and on the read ensures. The assert of step 4b:
      "postcondition not satisfied" on final(self).wf(), ✘ on the free-list clause. The copy
      loop's "unchanged" invariant: "postcondition not satisfied" on the read ensures and
      "invariant not satisfied at end of loop body" on the "copied" invariant; its "copied"
      invariant: "postcondition not satisfied" on the read ensures. lemma_refs_bound at g: the
      same. Step 4d's lemma_refs_update: "postcondition not satisfied" on final(self).wf(), ✘ on
      the count clause. In lemma_pop, without the witness assert: "assertion failed" on its
      assert forall.
    */
// BEGIN SPEC
    fn write(&mut self, s: u64, p: u64, o: u64, v: u64)
        requires
            old(self).wf(),
            s < 2,
            p < 8,
            o < 4,
            old(self).pt@[s * 8 + p] is Some,
            old(self).free.len() > 0,
        ensures
            final(self).wf(),
            forall|s2: int, p2: int, o2: int| 0 <= s2 < 2 && 0 <= p2 < 8 && 0 <= o2 < 4
                ==> #[trigger] read(final(self).pt@, final(self).data@, s2, p2, o2)
                    == if s2 == s && p2 == p && o2 == o { Some(v) } else { read(old(self).pt@, old(self).data@, s2, p2, o2) },
// END SPEC
    {
        let k = (s * 8 + p) as usize;
        let (f, w) = self.pt[k].unwrap();
        let ghost pt0 = self.pt@;
        if w || self.cnt[f as usize] == 1 {
            proof {
                assert forall|j: int| 0 <= j < 16 && j != k implies !maps_to(#[trigger] pt0[j], f as nat) by {
                    self.lemma_sole(k as int, j);
                }
                lemma_refs_update(pt0, k as int, Some((f, true)));
            }
            self.pt.set(k, Some((f, true)));
            self.data.set((f * 4 + o) as usize, v);
        } else {
            let ghost fr = self.free@;
            proof {
                lemma_refs_bound(pt0, f as nat);
                lemma_pop(fr);
            }
            let g = self.free.pop().unwrap();
            // WHY: lemma_pop's forall fires on fr.drop_last().contains(x); name the new list so.
            assert(self.free@ == fr.drop_last());
            let ghost d0 = self.data@;
            for j in 0..4u64
                invariant
                    self.data.len() == 64,
                    g < 16,
                    f < 16,
                    forall|i: int| 0 <= i < 64 && !(g * 4 <= i < g * 4 + j) ==> #[trigger] self.data@[i] == d0[i],
                    forall|i: int| 0 <= i < j ==> #[trigger] self.data@[g * 4 + i] == d0[f * 4 + i],
            {
                let x = self.data[(f * 4 + j) as usize];
                self.data.set((g * 4 + j) as usize, x);
            }
            self.data.set((g * 4 + o) as usize, v);
            proof {
                // WHY: g was free, so no entry maps it: the new words are visible through entry k only.
                lemma_refs_bound(pt0, g as nat);
                lemma_refs_update(pt0, k as int, Some((g, true)));
            }
            self.pt.set(k, Some((g, true)));
            let c = self.cnt[f as usize];
            self.cnt.set(f as usize, c - 1);
            self.cnt.set(g as usize, 1);
        }
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Prove the count milestones first: lemma_refs_update is R1's induction with R2's forall
    ensures, lemma_refs_bound is R3, and lemma_sole is W1. fork is one loop whose invariant keeps
    wf() (R5) and says what each half of pt holds; mind the trigger on the copied half (R4).
    write splits on "exclusive" (w or count 1: write in place) and "shared" (pop, copy, remap:
    R7, R8, W2), with lemma_pop (R6) for the free list.
H2. fork's body, on Some((f, _)): in a proof block, lemma_refs_update at p and at 8 + p,
    lemma_refs_bound at the old pt and f, and an assert forall over the
    writable entries k != p calling lemma_sole(k, p); then the two sets and cnt[f] + 1.
    Invariants: wf(); entries q < 8 keep is Some and frame; entry 8 + q equals entry q for q < p
    (trigger on pt[8 + q]); entries 8 + q are None for q >= p. write: test w || cnt[f] == 1.
H3. lemma_refs_update, case i < pt.len() - 1:
        lemma_refs_update(pt.drop_last(), i, e);
        assert(pt.update(i, e).drop_last() =~= pt.drop_last().update(i, e));
        assert forall|f: nat| (#[trigger] refs(pt.update(i, e), f)) + (if maps_to(pt[i], f) { 1nat } else { 0nat })
            == refs(pt, f) + (if maps_to(e, f) { 1nat } else { 0nat }) by {
            assert(refs(pt.drop_last().update(i, e), f) + (if maps_to(pt[i], f) { 1nat } else { 0nat })
                == refs(pt.drop_last(), f) + (if maps_to(e, f) { 1nat } else { 0nat }));
        }
    fork's copy invariant: forall|q: int| 0 <= q < p ==> #[trigger] self.pt@[8 + q] == self.pt@[q],
    write's shared case after the pop: assert(self.free@ == fr.drop_last());
    copy loop: forall|i: int| 0 <= i < 64 && !(g * 4 <= i < g * 4 + j) ==> #[trigger] self.data@[i] == d0[i],
               forall|i: int| 0 <= i < j ==> #[trigger] self.data@[g * 4 + i] == d0[f * 4 + i],
*/
