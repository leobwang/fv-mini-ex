// H042 | Generational arena with stale-handle safety | 45-90 min | pcell_maybe_uninit permission map, exec mirror of a permission's state, generation counters, ghost issued set, free-stack invariant, Map::new filter view, per-slot predicate as trigger
// GOAL
//   An Arena stores u64 values in at most CAP = 64 slots and hands out handles. A Handle is
//   (idx, gen): a slot index and that slot's generation when the value went in. When a slot is
//   emptied and later reused, the new handle gets a generation never issued for that slot
//   (bumping it by one is enough), so an old (stale) handle to it no longer matches and can
//   never reach the new value. Slot i is cells[i], a vstd::cell::pcell_maybe_uninit
//   cell (it holds a u64 or is empty). Its permission perms@[i], a tracked PointsTo<u64> (M090:
//   p.id(), p.is_init(), p.value()), lives in the tracked map perms. gens[i] is slot i's current
//   generation; full[i] is an exec copy of "slot i holds a value" (exec code cannot look at a
//   permission); free is a stack of empty slots to reuse; issued (ghost) is the set of every
//   handle key ever handed out, where key(h) = (h.idx, h.gen) as a pair of nats. A key k is live
//   when slot k.0 holds a value and its generation is k.1. The view self@ (given) maps each issued
//   live key to its slot's value. A slot whose generation reached u32::MAX is retired: remove does
//   not push it back on free. You write wf() (new, given, must satisfy it) and the bodies of
//   insert, get and remove. old(self)/final(self) are the arena at entry/at return, and
//   `r matches Some(h) ==> P` states P about the handle h inside r when r is Some.
//   stale_handle_demo (given, proved from the contracts alone) shows what the contracts buy:
//   after remove(h1) and another insert, which may reuse h1's slot, get(h1) is None.
//
// GUIDE
//   Entries R1–R5 and W1: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below with a hole has a SKELETON: the order in which those entries are used.
//   The four MILESTONE helpers (slot_ok, push_slot, reuse_slot, lemma_live) split the work.

use vstd::prelude::*;
use vstd::cell::pcell_maybe_uninit::{PCell, PointsTo};

verus! {

// BEGIN SPEC
const CAP: usize = 64;

#[derive(Clone, Copy)]
struct Handle {
    idx: usize,
    gen: u32,
}

spec fn key(h: Handle) -> (nat, nat) {
    (h.idx as nat, h.gen as nat)
}

struct Arena {
    cells: Vec<PCell<u64>>,
    gens: Vec<u32>,
    full: Vec<bool>,
    free: Vec<usize>,
    perms: Tracked<Map<nat, PointsTo<u64>>>,
    issued: Ghost<Set<(nat, nat)>>,
}

impl Arena {
    spec fn live(&self, k: (nat, nat)) -> bool {
        &&& self.perms@.contains_key(k.0)
        &&& self.perms@[k.0].is_init()
        &&& k.0 < self.gens.len()
        &&& k.1 == self.gens@[k.0 as int]
    }

    spec fn view(&self) -> Map<(nat, nat), u64> {
        Map::new(
            self.issued@.filter(|k: (nat, nat)| self.live(k)),
            |k: (nat, nat)| self.perms@[k.0].value(),
        )
    }
}
// END SPEC

impl Arena {
    /* SKELETON · wf
      wf() is in every requires and ensures below, and it is all they know about the fields.
      A permission's id(), is_init() and value() are closed (vstd): facts about them come only
      from the ensures of PCell::new, put, take and read, each of which needs the permission's
      id to equal the cell's. Write wf as a conjunction (`&&&`) of these parts; the roles are
      given, the formulas are yours.
      1. Sizes: at most CAP cells, and gens and full exactly as long as cells.
      2. Per slot, through the milestone slot_ok(i), with one forall over i < cells.len()
         triggered on slot_ok(i) (R2): perms has key i, that permission is cells[i]'s (the id
         link), and full[i] says whether it holds a value (R1).                            R1, R2
      3. The free stack: each entry is a slot index whose slot is empty and whose generation can
         still go up (below u32::MAX), and no entry appears twice (R4).                        R4
      4. issued: each issued key names a slot (index below cells.len()) and a generation no
         larger than that slot's current one, so a bumped generation is fresh (R3).            R3
      5. Each full slot's current key, (i, gens[i]), is in issued: the view only shows issued
         keys, so get could not report a value the view lacks (R5).                            R5
      Checkpoints (measured on the solution). The stub `true`: "precondition not satisfied" at
      the exec tests in get and in remove (the indexes into full and gens) and at
      `self.gens[i]` in reuse_slot, "postcondition not satisfied" on insert's `r is None <==> …`
      clause and on lemma_live's two ensures, and "assertion failed" at the slot_ok fires in
      push_slot (its assert forall and the fire inside it), in reuse_slot
      (`assert(old(self).slot_ok(i as nat))`) and in lemma_live.
      Without part 1's CAP bound: "postcondition not satisfied" on `r is None <==> …` only.
      Without full in slot_ok: "precondition not satisfied" at the put in reuse_slot (tree
      `…mem_contents() == Uninit ✘`), and "postcondition not satisfied" on reuse_slot's
      `final(self)@ == old(self)@.insert(key(h), v)` and on lemma_live's first ensures.
      Without the distinct clause: "postcondition not satisfied" on `final(self).wf()` in
      reuse_slot (tree `!(…full.view().index(…free.view().index(j))) ✘`). Without the u32::MAX
      bound: "possible arithmetic underflow/overflow" on the generation bump. Without part 4's
      generation bound: "postcondition not satisfied" on `!old(self).issued@.contains(key(h))`
      in reuse_slot. Without part 5: "postcondition not satisfied" on lemma_live's first
      ensures.
    */
    // BEGIN SPEC
    spec fn wf(&self) -> bool
    // END SPEC
    {
        &&& self.cells.len() <= CAP
        &&& self.gens.len() == self.cells.len()
        &&& self.full.len() == self.cells.len()
        &&& forall|i: nat| i < self.cells.len() ==> #[trigger] self.slot_ok(i)
        &&& forall|j: int| 0 <= j < self.free.len() ==> {
            &&& #[trigger] self.free@[j] < self.cells.len()
            &&& !self.full@[self.free@[j] as int]
            &&& self.gens@[self.free@[j] as int] < u32::MAX
        }
        &&& forall|j: int, l: int| 0 <= j < l < self.free.len()
            ==> #[trigger] self.free@[j] != #[trigger] self.free@[l]
        &&& forall|k: (nat, nat)| #[trigger] self.issued@.contains(k)
            ==> k.0 < self.cells.len() && k.1 <= self.gens@[k.0 as int]
        &&& forall|i: int| 0 <= i < self.cells.len() && #[trigger] self.full@[i]
            ==> self.issued@.contains((i as nat, self.gens@[i] as nat))
    }

    // MILESTONE (optional: change or delete)
    // What wf says about one slot i: its permission is in perms, belongs to cells[i], and full[i]
    // tells whether the cell holds a value.
    spec fn slot_ok(&self, i: nat) -> bool {
        &&& self.perms@.contains_key(i)
        &&& self.perms@[i].id() == self.cells@[i as int].id()
        &&& self.full@[i as int] == self.perms@[i].is_init()
    }

    // BEGIN SPEC
    fn new() -> (a: Arena)
        ensures
            a.wf(),
            a@ == Map::<(nat, nat), u64>::empty(),
            a.issued@ == Set::<(nat, nat)>::empty(),
            a.free.len() == 0,
            a.cells.len() == 0,
    {
        Arena {
            cells: Vec::new(),
            gens: Vec::new(),
            full: Vec::new(),
            free: Vec::new(),
            perms: Tracked(Map::tracked_empty()),
            issued: Ghost(Set::empty()),
        }
    }
    // END SPEC

    /* SKELETON · insert
      Three cases, in this order: free is non-empty (reuse the slot on top of it), else there is
      room (a new slot at the end), else return None. The two Some cases are the milestones
      reuse_slot and push_slot, whose ensures are insert's for that case. The permissions sit in
      the Tracked field self.perms, behind &mut self: change the map in place with
      .borrow_mut() inside proof code (M090 R3), never by moving it out.
      push_slot:
      1. i is the old cells.len(). Make a full cell and its permission with PCell::new(v), push
         the cell, generation 0 and full = true (R1), then insert the permission into perms at
         key i.                                                                                 R1
      2. Add the handle's key to issued: self.issued = Ghost(…insert(…)). It is fresh because
         wf bounds every issued slot index below the old length (R3).                           R3
      3. wf again: assert forall q < cells.len() that slot_ok(q) holds; inside the by block, for
         an old slot (q < i), fire old(self).slot_ok(q) (R2). The view clause needs no step.    R2
      reuse_slot:
      1. Pop i off free (pop, then unwrap). Fire old(self).slot_ok(i): until a line mentions it,
         wf's per-slot forall says nothing about i, so i is not known to be a key of perms (R2).
         R4's distinct clause keeps the other free entries away from i.                    R4, R2
      2. Bump gens[i] by one (wf rules out overflow), set full[i] = true (R1), and fill the cell:
         tracked_remove at i, put through Tracked(&mut p), tracked_insert back (M090 R3).  R3, R1
      3. Add the new key to issued (R3), then push_slot's assert forall, without the `if`:
         every slot was there before (R2).                                                  R3, R2
      Checkpoints (measured on the solution). In reuse_slot: without the fire in step 1,
      "precondition not satisfied" at the tracked_remove and at the put (i is not known to be a
      key, the analog of a missing `if contains_key`). Without the bump (`let g = self.gens[i];`):
      "postcondition not satisfied" on `!old(self).issued@.contains(key(h))`. Without
      `self.full.set(i, true)`: "assertion failed" on the assert forall. Without the issued
      update: "postcondition not satisfied" on `final(self).wf()` and on
      `final(self).issued@ == old(self).issued@.insert(key(h))`. In either milestone, without
      the fire inside the by block: "assertion failed" on the assert forall; without the whole
      assert forall: "postcondition not satisfied" on `final(self).wf()` (tree `….slot_ok(i) ✘`).
      These stop before verifying. `self.perms@.tracked_remove(..)`: "cannot take mutable
      borrow of ghost-mode place" (`@` is a spec copy). `let Tracked(m) = self.perms;`: E0507
      "cannot move out of `self.perms` which is behind a mutable reference"; its help line
      ("consider borrowing here": `&self.perms`) is E0507 again, "cannot move out of a shared
      reference" (`&mut self.perms`: "…of a mutable reference"). Use .borrow_mut().
    */
    // BEGIN SPEC
    fn insert(&mut self, v: u64) -> (r: Option<Handle>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            r is None <==> old(self).free.len() == 0 && old(self).cells.len() == CAP,
            r is None ==> final(self)@ == old(self)@ && final(self).issued@ == old(self).issued@,
            r matches Some(h) ==> !old(self).issued@.contains(key(h))
                && final(self).issued@ == old(self).issued@.insert(key(h)),
            r matches Some(h) ==> final(self)@ == old(self)@.insert(key(h), v),
            r matches Some(h) ==> h.idx == if old(self).free.len() > 0 {
                old(self).free@.last()
            } else {
                old(self).cells.len()
            },
            final(self).free@ == if old(self).free.len() > 0 {
                old(self).free@.drop_last()
            } else {
                old(self).free@
            },
            final(self).cells.len() == old(self).cells.len()
                + if r is Some && old(self).free.len() == 0 { 1int } else { 0int },
    // END SPEC
    {
        if self.free.len() > 0 {
            Some(self.reuse_slot(v))
        } else if self.cells.len() < CAP {
            Some(self.push_slot(v))
        } else {
            None
        }
    }

    // MILESTONE (optional: change or delete)
    // insert's case "free is empty, there is room": a new slot at the end, generation 0.
    fn push_slot(&mut self, v: u64) -> (h: Handle)
        requires
            old(self).wf(),
            old(self).free.len() == 0,
            old(self).cells.len() < CAP,
        ensures
            final(self).wf(),
            !old(self).issued@.contains(key(h)),
            final(self).issued@ == old(self).issued@.insert(key(h)),
            final(self)@ == old(self)@.insert(key(h), v),
            h.idx == old(self).cells.len(),
            final(self).free@ == old(self).free@,
            final(self).cells.len() == old(self).cells.len() + 1,
    {
        let i = self.cells.len();
        let (c, Tracked(p)) = PCell::new(v);
        self.cells.push(c);
        self.gens.push(0);
        self.full.push(true);
        proof {
            self.perms.borrow_mut().tracked_insert(i as nat, p);
        }
        let h = Handle { idx: i, gen: 0 };
        self.issued = Ghost(self.issued@.insert(key(h)));
        assert forall|q: nat| q < self.cells.len() implies #[trigger] self.slot_ok(q) by {
            if q < i {
                assert(old(self).slot_ok(q));
            }
        }
        h
    }

    // MILESTONE (optional: change or delete)
    // insert's case "free is non-empty": reuse the slot on top of free, one generation later.
    fn reuse_slot(&mut self, v: u64) -> (h: Handle)
        requires
            old(self).wf(),
            old(self).free.len() > 0,
        ensures
            final(self).wf(),
            !old(self).issued@.contains(key(h)),
            final(self).issued@ == old(self).issued@.insert(key(h)),
            final(self)@ == old(self)@.insert(key(h), v),
            h.idx == old(self).free@.last(),
            final(self).free@ == old(self).free@.drop_last(),
            final(self).cells.len() == old(self).cells.len(),
    {
        let i = self.free.pop().unwrap();
        assert(old(self).slot_ok(i as nat));
        let g = self.gens[i] + 1;
        self.gens.set(i, g);
        self.full.set(i, true);
        let tracked mut p = self.perms.borrow_mut().tracked_remove(i as nat);
        self.cells[i].put(Tracked(&mut p), v);
        proof {
            self.perms.borrow_mut().tracked_insert(i as nat, p);
        }
        let h = Handle { idx: i, gen: g };
        self.issued = Ghost(self.issued@.insert(key(h)));
        assert forall|q: nat| q < self.cells.len() implies #[trigger] self.slot_ok(q) by {
            assert(old(self).slot_ok(q));
        }
        h
    }

    // MILESTONE (optional: change or delete)
    // The exec test that get and remove can run decides the view: key(h) is a key of self@
    // exactly when it passes, and then the value is the permission's.
    proof fn lemma_live(&self, h: Handle)
        requires
            self.wf(),
        ensures
            self@.contains_key(key(h)) <==> h.idx < self.cells.len() && self.full@[h.idx as int]
                && self.gens@[h.idx as int] == h.gen,
            self@.contains_key(key(h)) ==> self.perms@.contains_key(h.idx as nat)
                && self.perms@[h.idx as nat].id() == self.cells@[h.idx as int].id()
                && self@[key(h)] == self.perms@[h.idx as nat].value(),
    {
        if h.idx < self.cells.len() {
            assert(self.slot_ok(h.idx as nat));
        }
    }

    /* SKELETON · get
      self is borrowed shared: nothing leaves perms, and nothing needs to. Exec code cannot ask
      a permission whether its cell is full (is_init() is spec): it tests full instead (R1).
      1. In proof { }, call the milestone lemma_live(h): key(h) is a key of the view exactly
         when the exec test `h.idx < cells.len() && full[h.idx] && gens[h.idx] == h.gen`
         passes, and then the view's value is the permission's. Its proof fires slot_ok at
         h.idx (R2); the view's filter needs part 5 of wf (R5).                             R2, R5
      2. If the test passes, borrow the permission at h.idx (M090 R4) and read the cell; else
         return None.                                                                            R1
      Checkpoints (measured on the solution). Without step 1: "precondition not satisfied" at
      the tracked_borrow and at the read. lemma_live with an empty body: "postcondition not
      satisfied" on both of its ensures. These stop before verifying. `self.lemma_live(h);`
      outside proof { }: "cannot call function `…::lemma_live` with mode proof". Testing
      `self.perms@[h.idx as nat].is_init()` in the exec condition: "The Verus types 'nat' and
      'int' can only be used in ghost code" (that is what full is for). `self.perms.borrow_mut()`:
      E0596 "cannot borrow `self.perms` as mutable, as it is behind a `&` reference".
    */
    // BEGIN SPEC
    fn get(&self, h: Handle) -> (r: Option<u64>)
        requires
            self.wf(),
        ensures
            r == if self@.contains_key(key(h)) { Some(self@[key(h)]) } else { None },
    // END SPEC
    {
        proof {
            self.lemma_live(h);
        }
        if h.idx < self.cells.len() && self.full[h.idx] && self.gens[h.idx] == h.gen {
            let tracked p = self.perms.borrow().tracked_borrow(h.idx as nat);
            Some(self.cells[h.idx].read(Tracked(p)))
        } else {
            None
        }
    }

    /* SKELETON · remove
      The permission at h.idx sits in self.perms behind &mut self, as in insert.
      1. lemma_live(h) in proof { }, then get's exec test. If it fails, return None: nothing
         changes, and lemma_live's first ensures already says key(h) is not in the view, so
         this branch needs no assert.                                                       R2, R5
      2. It passes: take the value out of the cell through its permission (tracked_remove,
         take, tracked_insert back: M090 R3), and set full[h.idx] = false (R1).                 R1
      3. If h.gen < u32::MAX, push h.idx onto free; otherwise leave the slot retired. h.idx is
         not on free already: its slot was full, and wf says every free slot is empty (R4).
         The verifier combines those two wf clauses itself: no assert about free is needed.     R4
      4. wf again: the assert forall over slot_ok, firing old(self).slot_ok(q) (R2). The view,
         result and free clauses need no step.                                                  R2
      Checkpoints (measured on the solution). Without step 1: "precondition not satisfied" at
      the tracked_remove and at the take. Without the tracked_insert back: "assertion failed" on
      the assert forall (the permission is dropped silently; slot_ok(h.idx) needs the key).
      Without the update of full: "postcondition not satisfied" on `final(self).wf()` and
      "assertion failed" on the assert forall. Pushing even when h.gen == u32::MAX:
      "postcondition not satisfied" on `final(self).wf()` (tree
      `….gens.view().index(….free.view().index(j)) < 4294967295 ✘`) and on the free clause.
      Without the fire inside the by block: "assertion failed" on the assert forall. The wrong
      turns of insert (`self.perms@.…`, `let Tracked(m) = self.perms;`) fail here the same way.
    */
    // BEGIN SPEC
    fn remove(&mut self, h: Handle) -> (r: Option<u64>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).issued@ == old(self).issued@,
            final(self)@ == old(self)@.remove(key(h)),
            r == if old(self)@.contains_key(key(h)) { Some(old(self)@[key(h)]) } else { None },
            final(self).free@ == if old(self)@.contains_key(key(h)) && h.gen < u32::MAX {
                old(self).free@.push(h.idx)
            } else {
                old(self).free@
            },
            final(self).cells.len() == old(self).cells.len(),
    // END SPEC
    {
        proof {
            self.lemma_live(h);
        }
        if h.idx < self.cells.len() && self.full[h.idx] && self.gens[h.idx] == h.gen {
            let i = h.idx;
            let tracked mut p = self.perms.borrow_mut().tracked_remove(i as nat);
            let x = self.cells[i].take(Tracked(&mut p));
            proof {
                self.perms.borrow_mut().tracked_insert(i as nat, p);
            }
            self.full.set(i, false);
            if h.gen < u32::MAX {
                self.free.push(i);
            }
            assert forall|q: nat| q < self.cells.len() implies #[trigger] self.slot_ok(q) by {
                assert(old(self).slot_ok(q));
            }
            Some(x)
        } else {
            None
        }
    }
}

// BEGIN SPEC
fn stale_handle_demo(a: &mut Arena)
    requires
        old(a).wf(),
        old(a).cells.len() + 2 <= CAP,
{
    let h1 = a.insert(7).unwrap();
    let _ = a.remove(h1);
    let h2 = a.insert(8).unwrap();
    let r1 = a.get(h1);
    let r2 = a.get(h2);
    assert(r1 is None);
    assert(r2 == Some(8u64));
}
// END SPEC

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Stale handles are harmless by themselves: their generation no longer equals gens[idx]. The
    work is wf. It must say, slot by slot, that the permission is there, is the cell's, and that
    full mirrors it (R1, R2); that free holds distinct empty slots that can still be bumped (R4);
    that every issued key's generation is at most its slot's current one, so a bump is fresh
    (R3); and that every full slot's current key is issued, so the view sees it (R5).
H2. wf: sizes, then `forall|i: nat| i < self.cells.len() ==> #[trigger] self.slot_ok(i)`, then
    one forall over the free entries (index below cells.len(), not full, generation below
    u32::MAX) and R4's distinct clause, the issued bound (R3) and full ==> issued (R5).
    insert: reuse_slot if free is non-empty, else push_slot if there is room, else None.
    Both milestones end with W1's assert forall over slot_ok, firing old(self).slot_ok(q).
    get and remove start with lemma_live (whose proof is one fire of slot_ok at h.idx), then
    test full and gens in exec code.
H3. slot_ok: perms@.contains_key(i), perms@[i].id() == cells@[i as int].id(),
             full@[i as int] == perms@[i].is_init()
    wf, the issued parts:
        forall|k: (nat, nat)| #[trigger] self.issued@.contains(k)
            ==> k.0 < self.cells.len() && k.1 <= self.gens@[k.0 as int]
        forall|i: int| 0 <= i < self.cells.len() && #[trigger] self.full@[i]
            ==> self.issued@.contains((i as nat, self.gens@[i] as nat))
    reuse_slot: let i = self.free.pop().unwrap(); assert(old(self).slot_ok(i as nat));
                let g = self.gens[i] + 1; self.gens.set(i, g); self.full.set(i, true); …
*/
