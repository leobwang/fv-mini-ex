// M090 | Slot arena with per-slot permissions | 15-20 min | pcell_maybe_uninit PCell and PointsTo, tracked Map in a Tracked field, tracked_remove/tracked_insert round trip, tracked_borrow, learner-written wf, Map::new view
// GOAL
//   An Arena is a growable row of slots. Slot i is cells[i], a cell from
//   vstd::cell::pcell_maybe_uninit: it holds a u64 or is empty (uninitialized). Reading or
//   changing cells[i] needs its permission, a tracked (proof-only, never copied) PointsTo<u64> p
//   with p.id() == cells[i].id(); p.is_init() says the cell holds a value, p.value() which one.
//   The arena keeps slot i's permission in the tracked map perms at key i. Its view self@ (given)
//   maps each key k of perms to Some(value) or None (empty). You write wf(), the invariant that
//   links perms to cells (new, given, must satisfy it), and the bodies of alloc (one new empty
//   slot, at index r == the old cells.len()), put (fill an empty slot), get (read a full one) and
//   take (empty a full one, returning its value). alloc grows cells by exactly one and put/take
//   keep its length, so the keys of self@ are always 0, 1, ..., cells.len() - 1.
//   old(self)/final(self) are the arena at entry/at return; `i as nat` turns a usize into a map
//   key; o->Some_0 is the value inside an Option known to be Some.
//
// GUIDE
//   Entries R1–R4 and W1: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below with a hole has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use vstd::cell::pcell_maybe_uninit::{PCell, PointsTo};

verus! {

// BEGIN SPEC
struct Arena {
    cells: Vec<PCell<u64>>,
    perms: Tracked<Map<nat, PointsTo<u64>>>,
}

impl Arena {
    spec fn view(&self) -> Map<nat, Option<u64>> {
        Map::new(
            self.perms@.dom(),
            |k: nat| if self.perms@[k].is_init() { Some(self.perms@[k].value()) } else { None },
        )
    }
}
// END SPEC

impl Arena {
    /* SKELETON · wf
      Read the four functions below first: wf() is in each one's requires and ensures, and it is
      all they know about the fields. id() and the cell contents are closed (vstd): what you know
      about them comes from the ensures of PCell::empty, put, take and read, and every one of
      those calls needs the permission's id to equal the cell's (R1).
      1. One forall over the keys of perms, triggered on `self.perms@.contains_key(k)`. For each
         key k it gives the two facts that using the permission at k on its slot needs:       R2
           k is a valid index into cells          (exec code reads self.cells[i])
           the permission at k is cells[k]'s      (the id link: perms@[k].id() == cells@[…].id())
      2. Check it against new (an empty map: nothing to show) and alloc (the new key is the old
         length, so every old key is below the old length: the bound makes it fresh) (R2, W1).
      Checkpoints (measured on the solution). The stub `true`: "postcondition not satisfied" on
      `!old(self)@.contains_key(r as nat)` in alloc, and two "precondition not satisfied" at each
      of the put, read and take calls on self.cells[i] (the index into cells, and the id). Only
      the id link: "postcondition not satisfied" on `final(self).wf()` and on the freshness
      clause in alloc, and one "precondition not satisfied" (the index) at each call. Only the
      bound: one "precondition not satisfied" (the id; tree `….id() == ….id() ✘`) at each call.
    */
    // BEGIN SPEC
    spec fn wf(&self) -> bool
    // END SPEC
    {
        forall|k: nat| #[trigger] self.perms@.contains_key(k)
            ==> k < self.cells.len() && self.perms@[k].id() == self.cells@[k as int].id()
    }

    // BEGIN SPEC
    fn new() -> (a: Arena)
        ensures
            a.wf(),
            a@ == Map::<nat, Option<u64>>::empty(),
            a.cells.len() == 0,
    {
        Arena { cells: Vec::new(), perms: Tracked(Map::tracked_empty()) }
    }
    // END SPEC

    /* SKELETON · alloc
      The permissions sit in the Tracked field self.perms, behind &mut self: change the map in
      place with .borrow_mut() (M087), never by moving it out.
      1. Make an empty cell and its permission with PCell::empty() (R1).                      R1
      2. Note the old length of cells: it is the new index. Push the cell onto cells.        W1
      3. In proof code, insert the permission into perms at that index (R3, W1).          R3, W1
      Checkpoints (measured on the solution). Without the tracked_insert: "postcondition not
      satisfied" on `final(self)@ == old(self)@.insert(r as nat, None)` only (the permission is
      dropped without any error). Without the push: "postcondition not satisfied" on
      `final(self).wf()` (tree: `k < spec_vec_len(…cells) ✘`) and on `final(self).cells.len() ==
      old(self).cells.len() + 1`. The length read after the push: "postcondition not satisfied"
      on `final(self).wf()` (the same tree) and on `r == old(self).cells.len()`. A second, orphan
      cell pushed (its permission dropped): the `cells.len() + 1` clause, and also `r == …` if
      it is pushed first. These stop before verifying (no
      `verification results` line): `self.perms@.tracked_insert(..)` is "cannot take mutable
      borrow of ghost-mode place" (`@` is a spec copy). The tracked_insert as a plain exec
      statement (no `proof { }`) is "The Verus types 'nat' and 'int' can only be used in ghost
      code" (from `i as nat`), or, with the key computed elsewhere, "cannot call function
      `…::tracked_insert` with mode proof". `let Tracked(m) = self.perms;` is E0507 "cannot move
      out of `self.perms` which is behind a mutable reference", and its help line ("consider
      borrowing here": `&self.perms`) is E0507 again, "cannot move out of a shared reference"
      (`&mut self.perms`: "...of a mutable reference"). Use .borrow_mut() (R3).
    */
    // BEGIN SPEC
    fn alloc(&mut self) -> (r: usize)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            r == old(self).cells.len(),
            final(self).cells.len() == old(self).cells.len() + 1,
            !old(self)@.contains_key(r as nat),
            final(self)@ == old(self)@.insert(r as nat, None),
    // END SPEC
    {
        let (c, Tracked(p)) = PCell::empty();
        let i = self.cells.len();
        self.cells.push(c);
        proof { self.perms.borrow_mut().tracked_insert(i as nat, p); }
        i
    }

    /* SKELETON · put
      The requires give `old(self)@.contains_key(i as nat)`, and the view's keys are the keys of
      perms, so tracked_remove at i needs no `if`.
      1. Take the permission at i out of perms into a `let tracked mut` binding (R3).         R3
      2. Fill the cell: self.cells[i].put with that permission as Tracked(&mut p) (R1). wf()
         gives the index bound and the id link, the requires give the empty cell.        R2 → R1
      3. Put the permission back at i, in proof code (R3).                                     R3
      Checkpoints (measured on the solution). Without step 3: "postcondition not satisfied" on
      `final(self)@ == old(self)@.insert(i as nat, Some(v))` only: wf() still holds (fewer keys
      is fine), and the permission is dropped silently. Step 1 at a key not known to be in perms
      (`(i + 1) as nat`, the wrong turn an `if self.perms@.contains_key(..)` would guard):
      "precondition not satisfied" at that tracked_remove and at the put call, and "postcondition
      not satisfied" on the view clause. `self.perms@.tracked_remove(..)`: "cannot take mutable
      borrow of ghost-mode place". `let tracked mut p = *self.perms.borrow().tracked_borrow(..);`
      (a copy out of a borrow): E0507 "cannot move out of a shared reference".
    */
    // BEGIN SPEC
    fn put(&mut self, i: usize, v: u64)
        requires
            old(self).wf(),
            old(self)@.contains_key(i as nat),
            old(self)@[i as nat] is None,
        ensures
            final(self).wf(),
            final(self).cells.len() == old(self).cells.len(),
            final(self)@ == old(self)@.insert(i as nat, Some(v)),
    // END SPEC
    {
        let tracked mut p = self.perms.borrow_mut().tracked_remove(i as nat);
        self.cells[i].put(Tracked(&mut p), v);
        proof { self.perms.borrow_mut().tracked_insert(i as nat, p); }
    }

    /* SKELETON · get
      self is only borrowed shared: nothing can leave perms, and nothing needs to.
      1. Borrow the permission at i in place, with a `let tracked` binding (R4).               R4
      2. Read the cell through it (R1, R4). wf() gives the index and the id; the requires give
         a full cell.                                                                     R2 → R4
      Checkpoints (measured on the solution). All three stop before verifying.
      `self.perms@.tracked_borrow(i as nat)`: "expression has mode spec, expected mode proof"
      (`@` is a spec copy, not the tracked map). `self.perms.borrow_mut()`: E0596 "cannot borrow
      `self.perms` as mutable, as it is behind a `&` reference". A `*` in front of the borrow:
      E0308 "mismatched types" at the read, which wants a reference (Tracked(p), p: &PointsTo).
    */
    // BEGIN SPEC
    fn get(&self, i: usize) -> (r: u64)
        requires
            self.wf(),
            self@.contains_key(i as nat),
            self@[i as nat] is Some,
        ensures
            r == self@[i as nat]->Some_0,
    // END SPEC
    {
        let tracked p = self.perms.borrow().tracked_borrow(i as nat);
        self.cells[i].read(Tracked(p))
    }

    /* SKELETON · take
      put's shape, with take in place of put.
      1. Take the permission at i out of perms (R3).                                           R3
      2. Empty the cell with self.cells[i].take, keeping the value it returns (R1).       R2 → R1
      3. Put the permission back at i (R3), then return the value.                             R3
      Checkpoints (measured on the solution). Without step 3: "postcondition not satisfied" on
      `final(self)@ == old(self)@.insert(i as nat, None)` only.
    */
    // BEGIN SPEC
    fn take(&mut self, i: usize) -> (r: u64)
        requires
            old(self).wf(),
            old(self)@.contains_key(i as nat),
            old(self)@[i as nat] is Some,
        ensures
            final(self).wf(),
            final(self).cells.len() == old(self).cells.len(),
            final(self)@ == old(self)@.insert(i as nat, None),
            r == old(self)@[i as nat]->Some_0,
    // END SPEC
    {
        let tracked mut p = self.perms.borrow_mut().tracked_remove(i as nat);
        let r = self.cells[i].take(Tracked(&mut p));
        proof { self.perms.borrow_mut().tracked_insert(i as nat, p); }
        r
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Every cell call needs the permission for that cell, so wf() must give, for each key of perms,
    an index into cells and the id link (R2). The functions then move permissions out of perms and
    back (R3), or borrow them (R4), and call empty/put/take/read on the cell (R1).
H2. wf: forall|k: nat| #[trigger] self.perms@.contains_key(k) ==> (bound) && (id link), as ok()
    in the guide, with index k (no `- 1`). alloc is W1 with PCell::empty() and the OLD length as
    the key. put and take are R3's round trip with one cell call in the middle; get is R4.
H3. wf body:  k < self.cells.len() && self.perms@[k].id() == self.cells@[k as int].id()
    The key line of put and take, and its partner after the cell call:
              let tracked mut p = self.perms.borrow_mut().tracked_remove(i as nat);
              proof { self.perms.borrow_mut().tracked_insert(i as nat, p); }
*/
