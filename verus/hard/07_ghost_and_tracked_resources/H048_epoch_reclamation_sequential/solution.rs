// H048 | Epoch-based reclamation, sequential model | 1-2 h | pcell_maybe_uninit permissions in a tracked Map, GhostMapAuth insert and delete_points_to, guard tokens with epochs, tracked &self lemma, exec min over a Vec with an exists invariant, triggers in loop invariants, learner-written wf
// GOAL
//   Epoch-based reclamation (EBR, the scheme behind crossbeam-epoch and RCU) decides when a node
//   that readers may still hold can be freed. Modeled subset, run sequentially (each call runs
//   alone, no threads): pin, unpin, retire, advance, reclaim and read over a Domain of 8 nodes.
//   Node i is the cell cells[i]: PCell<u64> of vstd::cell::pcell_maybe_uninit. Reading it needs
//   its permission perms@[i], a tracked PointsTo<u64> with id() == cells[i].id() and is_init();
//   value() is what the cell holds. new(vals) stores vals[i] in node i (vals has 8 entries).
//   epoch: u64 is the global epoch, 0 after new; advance adds 1 to it.
//   pin(), called by a reader, returns a guard id k and a guard g: a tracked GhostPointsTo<nat,
//   nat> of the guard table gauth (a GhostMapAuth<nat, nat>; gauth@@ is its map, guard id ->
//   the epoch the guard pinned), with g.key() == k and g.value() == the current epoch.
//   unpin(k, g) hands the guard back. pins is the exec copy of the table, for reclaim to scan:
//   pins[k] is Some(e) while guard k is pinned at epoch e, None after it is unpinned.
//   retire(i) unlinks node i: retired[i] becomes Some(epoch). freed[i] says whether node i has
//   been freed. eligible(i): node i is retired, not yet freed (freed[i] false), and retired
//   before the current epoch and before every pinned guard's epoch. reclaim frees exactly the
//   eligible nodes (sets freed[i]) and hands back their permissions. read(i, g) must succeed
//   for every guard g that may still see node i (can_read: i not retired, or retired no
//   earlier than g's epoch): node i's permission is in perms, for cells[i], initialized, and
//   read returns the value it holds. You write the invariant wf: every function requires it
//   and gives it back, new must establish it, and every other ensures is frozen. old(self) and
//   final(self) are self at the start and at the return.
//
// GUIDE
//   Entries R1–R9 and W1–W2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   wf and each function below have a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use vstd::cell::pcell_maybe_uninit::{PCell, PointsTo};
use vstd::resource::map::{GhostMapAuth, GhostPointsTo};

verus! {

// BEGIN SPEC
struct Domain {
    cells: Vec<PCell<u64>>,
    perms: Tracked<Map<nat, PointsTo<u64>>>,
    retired: Vec<Option<u64>>,
    freed: Vec<bool>,
    epoch: u64,
    pins: Vec<Option<u64>>,
    gauth: Tracked<GhostMapAuth<nat, nat>>,
}

impl Domain {
    spec fn can_read(&self, i: int, e: nat) -> bool {
        self.retired@[i] is None || e <= self.retired@[i]->0
    }

    spec fn eligible(&self, i: int) -> bool {
        &&& self.retired@[i] is Some
        &&& !self.freed@[i]
        &&& self.retired@[i]->0 < self.epoch
        &&& forall|k: nat| #[trigger] self.gauth@@.contains_key(k) ==> self.retired@[i]->0 < self.gauth@@[k]
    }
}
// END SPEC

impl Domain {
    /* SKELETON · wf
      The invariant. new must establish it, every other function keeps it, and read's frozen
      ensures (node i's permission is there, for cells[i], initialized) must follow from it for
      every guard that can_read i. One `&&&` conjunct, or one `forall`, per role; the formulas
      are yours:
        sizes            cells, retired and freed have 8 entries
        live nodes       a node that is not freed has its permission in perms: the key is
                         there, for cells[i]'s cell, initialized                          R2, R6
        freed nodes      a freed node was retired, before the current epoch, and before the
                         epoch of every guard in gauth@@ (a forall over the table's keys, the
                         shape of W1's ok())                                               W1
        the pin table    a key is in gauth@@ exactly when it is below pins.len() and pins
                         holds Some there; then gauth@@ maps it to that epoch           R3, W1
      Trigger the two per-node foralls on `self.freed@[i]` (`!#[trigger] self.freed@[i]`): that
      is the term reclaim and lemma_read_safe mention.
      Checkpoints (measured with the solution's functions). The stub's `true`: "precondition not
      satisfied" at pin's insert, at unpin's `self.pins.set`, at retire's `self.retired.set`, at
      read's `self.cells[i].read` and at reclaim's `self.freed[i]` and `self.retired[i]`;
      "postcondition not satisfied" on pin's `!old(self).gauth@@.contains_key(r.0 as nat)`;
      "assertion failed" and "postcondition not satisfied" in lemma_read_safe and
      min_active_epoch. Without "before the current epoch": "postcondition
      not satisfied" on pin's `final(self).wf()`, the ✘ on `retired.view().index(i).0 <
      … gauth.view().index(k)`: a guard pinned now, at the epoch a freed node was retired in,
      could still read it. Without the guard clause: "assertion failed" on lemma_read_safe's
      `assert(!self.freed@[i]);`. Without "was retired" (`retired@[i] is Some`): "postcondition
      not satisfied" on retire's `final(self).wf()` (✘ `retired.view().index(i).0 < … epoch`:
      retiring a freed node would move its epoch), and the same "assertion failed" in
      lemma_read_safe. The pin table only one way (`<==`): "precondition not
      satisfied" at pin's insert and at unpin's `self.pins.set(k, None)`, and "postcondition not
      satisfied" on pin's `!old(self).gauth@@.contains_key(r.0 as nat)` and on
      min_active_epoch. Without the epoch values of the pin table: "postcondition
      not satisfied" on min_active_epoch. The live clause triggered on
      `self.perms@.contains_key(i as nat)` instead: "precondition not satisfied" at reclaim's
      tracked_remove, and "invariant not satisfied at end of loop body" on reclaim's
      `out[j].id() == old(self).cells@[j as int].id() && out[j].is_init()` invariant.
    */
    // BEGIN SPEC
    spec fn wf(&self) -> bool
    // END SPEC
    {
        &&& self.cells.len() == 8
        &&& self.retired.len() == 8
        &&& self.freed.len() == 8
        &&& forall|i: int| 0 <= i < 8 && !#[trigger] self.freed@[i] ==> {
            &&& self.perms@.contains_key(i as nat)
            &&& self.perms@[i as nat].id() == self.cells@[i].id()
            &&& self.perms@[i as nat].is_init()
        }
        &&& forall|i: int| 0 <= i < 8 && #[trigger] self.freed@[i] ==> {
            &&& self.retired@[i] is Some
            &&& self.retired@[i]->0 < self.epoch
            &&& forall|k: nat| #[trigger] self.gauth@@.contains_key(k) ==> self.retired@[i]->0 < self.gauth@@[k]
        }
        &&& forall|k: nat| #[trigger] self.gauth@@.contains_key(k) <==> k < self.pins.len() && self.pins@[k as int] is Some
        &&& forall|k: int| 0 <= k < self.pins.len() && #[trigger] self.pins@[k] is Some ==> self.gauth@@[k as nat] == self.pins@[k]->0
    }

    /* SKELETON · new
      Nothing is borrowed: new builds every field and owns every permission it makes.
      1. An empty Vec of cells, and an empty tracked map: `let tracked mut perms =
         Map::<nat, PointsTo<u64>>::tracked_empty();` (E097).
      2. `for i in 0..8usize`: make a cell holding vals[i] with its permission (R2), push the
         cell, and in a `proof { }` block insert the permission under `i as nat` (E097).
         Invariant: vals.len() == 8 (a loop forgets requires), cells.len() == i, and for every
         j < i, perms has key j, for cells[j]'s cell, initialized, holding vals@[j]. Mark
         `#[trigger] perms.contains_key(j as nat)`.                                          R2
      3. The guard table, empty: `let tracked (gauth, _) = GhostMapAuth::<nat, nat>::new(…);`
         (R1). Then the Domain literal, with `vec![None; 8]`, `vec![false; 8]`, epoch 0, an
         empty pins and `Tracked(..)` around the two tracked values.                         R1
      Checkpoints (measured on the solution). Without the tracked_insert: "invariant not
      satisfied at end of loop body" on the perms invariant. Without its `#[trigger]`: the same,
      plus "loop invariant not satisfied … at this loop exit" and "postcondition not satisfied"
      on `s.wf()` (✘ `s.perms.dom().to_iset().contains(clip(nat, i))`) and on the vals clause.
      Without `vals.len() == 8`: "precondition not satisfied" at `vals[i]`. Without the
      `value() == vals@[j]` conjunct: "postcondition not satisfied" on the vals clause (✘
      `….mem_contents().0 == old(vals).view().index(i)`). `retired: Vec::new()`:
      "postcondition not satisfied" on `s.wf()` (✘ `spec_vec_len(s.retired) == 8`) and on
      `s.retired@[i] is None`. `GhostMapAuth::<nat, nat>::dummy()` for the table: "postcondition
      not satisfied" on `s.gauth@@ == Map::<nat, nat>::empty()` and on `s.wf()`.
    */
    // BEGIN SPEC
    fn new(vals: &Vec<u64>) -> (s: Self)
        requires
            vals.len() == 8,
        ensures
            s.wf(),
            forall|i: int| 0 <= i < 8 ==> #[trigger] s.perms@.contains_key(i as nat) && s.perms@[i as nat].value() == vals@[i],
            s.epoch == 0,
            s.gauth@@ == Map::<nat, nat>::empty(),
            forall|i: int| 0 <= i < 8 ==> #[trigger] s.retired@[i] is None,
            forall|i: int| 0 <= i < 8 ==> !#[trigger] s.freed@[i],
    // END SPEC
    {
        let mut cells: Vec<PCell<u64>> = Vec::new();
        let tracked mut perms = Map::<nat, PointsTo<u64>>::tracked_empty();
        for i in 0..8usize
            invariant
                vals.len() == 8,
                cells.len() == i,
                forall|j: int| 0 <= j < i ==> {
                    &&& #[trigger] perms.contains_key(j as nat)
                    &&& perms[j as nat].id() == cells@[j].id()
                    &&& perms[j as nat].is_init()
                    &&& perms[j as nat].value() == vals@[j]
                },
        {
            let (c, Tracked(p)) = PCell::new(vals[i]);
            cells.push(c);
            proof {
                perms.tracked_insert(i as nat, p);
            }
        }
        let tracked (gauth, _) = GhostMapAuth::<nat, nat>::new(Map::empty());
        Domain {
            cells,
            perms: Tracked(perms),
            retired: vec![None; 8],
            freed: vec![false; 8],
            epoch: 0,
            pins: Vec::new(),
            gauth: Tracked(gauth),
        }
    }

    /* SKELETON · pin
      The guard table sits in self.gauth behind &mut self: change it in place with
      .borrow_mut() (M087). What you know about gauth@@ comes from wf and insert's ensures.
      1. The new guard id is k = pins.len(): by wf's pin-table clause no guard has it yet, which
         is insert's goal (R3; W1 gets freshness from a counter the same way).              W1
      2. Push Some(epoch) onto pins.
      3. `let tracked g = self.gauth.borrow_mut().insert(…);` with `k as nat` and the epoch as a
         nat (R3), then return `(k, Tracked(g))`. wf's freed clause holds for the new guard
         because every freed node was retired before the current epoch.                        R3
      Checkpoints (measured on the solution). Without the push: "postcondition not satisfied" on
      `final(self).wf()` (✘ on the pin-table clause). `self.gauth@.insert(..)`: "cannot take
      mutable borrow of ghost-mode place" (no verification results line: `@` is a spec copy).
      `insert(k, ..)` with the usize k: E0308 "mismatched types"; write `k as nat`. `let g = …`
      without `tracked`: "The Verus types 'nat' and 'int' can only be used in ghost code".
    */
    // BEGIN SPEC
    fn pin(&mut self) -> (r: (usize, Tracked<GhostPointsTo<nat, nat>>))
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).gauth@.id() == old(self).gauth@.id(),
            !old(self).gauth@@.contains_key(r.0 as nat),
            final(self).gauth@@ == old(self).gauth@@.insert(r.0 as nat, old(self).epoch as nat),
            r.1@.id() == final(self).gauth@.id(),
            r.1@.key() == r.0,
            r.1@.value() == old(self).epoch,
            final(self).cells@ == old(self).cells@,
            final(self).retired@ == old(self).retired@,
            final(self).freed@ == old(self).freed@,
            final(self).epoch == old(self).epoch,
    // END SPEC
    {
        let k = self.pins.len();
        self.pins.push(Some(self.epoch));
        let tracked g = self.gauth.borrow_mut().insert(k as nat, self.epoch as nat);
        (k, Tracked(g))
    }

    /* SKELETON · unpin
      g is owned here (by value); the table is behind &mut self. Before agree, nothing links g
      to gauth@@ but the id.
      1. `proof { g.agree(self.gauth.borrow()); }` (E099): now gauth@@ has key k, so wf gives
         k < pins.len().                                                                       W2
      2. Set pins[k] to None.
      3. In a `proof { }` block, give g back to the table with delete_points_to through
         .borrow_mut() (R4).                                                               R4, W2
      Checkpoints (measured on the solution). Without the agree: "precondition not satisfied" at
      `self.pins.set(k, None)`. Without the delete: "postcondition not satisfied" on
      `final(self).wf()` and on `final(self).gauth@@ == old(self).gauth@@.remove(k as nat)` (g is
      dropped silently). The delete as a plain exec statement: "cannot call function
      `…delete_points_to` with mode proof". `let Tracked(a) = self.gauth;`: E0507 "cannot move
      out of `self.gauth` which is behind a mutable reference"; rustc's help `&self.gauth` is
      E0507 "cannot move out of a shared reference" (`&mut self.gauth`: "…of a mutable
      reference"). Use .borrow() and .borrow_mut().
    */
    // BEGIN SPEC
    fn unpin(&mut self, k: usize, Tracked(g): Tracked<GhostPointsTo<nat, nat>>)
        requires
            old(self).wf(),
            g.id() == old(self).gauth@.id(),
            g.key() == k,
        ensures
            final(self).wf(),
            final(self).gauth@.id() == old(self).gauth@.id(),
            final(self).gauth@@ == old(self).gauth@@.remove(k as nat),
            final(self).cells@ == old(self).cells@,
            final(self).retired@ == old(self).retired@,
            final(self).freed@ == old(self).freed@,
            final(self).epoch == old(self).epoch,
    // END SPEC
    {
        proof {
            g.agree(self.gauth.borrow());
        }
        self.pins.set(k, None);
        proof {
            self.gauth.borrow_mut().delete_points_to(g);
        }
    }

    /* SKELETON · retire
      1. Record the current epoch in retired[i]. Node i was not retired, so by wf it is not
         freed, and no other clause of wf mentions it.
      Checkpoint (measured on the solution). The stub's empty body: "postcondition not
      satisfied" on the retired clause (✘ `… retired.view() =~= … retired.view().update(old(i),
      Some(…))`).
    */
    // BEGIN SPEC
    fn retire(&mut self, i: usize)
        requires
            old(self).wf(),
            i < 8,
            old(self).retired@[i as int] is None,
        ensures
            final(self).wf(),
            final(self).gauth@ == old(self).gauth@,
            final(self).cells@ == old(self).cells@,
            final(self).retired@ == old(self).retired@.update(i as int, Some(old(self).epoch)),
            final(self).freed@ == old(self).freed@,
            final(self).epoch == old(self).epoch,
    // END SPEC
    {
        self.retired.set(i, Some(self.epoch));
    }

    /* SKELETON · advance
      1. Add 1 to epoch (the requires rules out overflow). "Retired before the current epoch"
         stays true for every freed node.
      Checkpoint (measured on the solution). The stub's empty body: "postcondition not
      satisfied" on `final(self).epoch == old(self).epoch + 1`.
    */
    // BEGIN SPEC
    fn advance(&mut self)
        requires
            old(self).wf(),
            old(self).epoch < u64::MAX,
        ensures
            final(self).wf(),
            final(self).gauth@ == old(self).gauth@,
            final(self).cells@ == old(self).cells@,
            final(self).retired@ == old(self).retired@,
            final(self).freed@ == old(self).freed@,
            final(self).epoch == old(self).epoch + 1,
    // END SPEC
    {
        self.epoch = self.epoch + 1;
    }

    /* SKELETON · read
      self is borrowed (&self), and so is the guard. The safety argument is the milestone
      lemma_read_safe; read itself only lends the permission and reads.
      1. `proof { self.lemma_read_safe(i as int, g); }` (R5): i's permission is in perms, for
         cells[i]'s cell, initialized.                                                          R5
      2. Lend it: `let tracked p = self.perms.borrow().tracked_borrow(i as nat);` (R6).        R6
      3. Read the cell through it (R2) and return the value.                                    R2
      Checkpoints (measured on the solution). Without step 1: "precondition not satisfied" at
      tracked_borrow and at `self.cells[i].read(Tracked(p))`, and "postcondition not satisfied"
      on `self.perms@.contains_key(i as nat)`. `g.agree(self.gauth.borrow());` in place of step
      1: the same two preconditions (agree alone mentions no `self.freed@[i]`, so wf's per-node
      clauses never fire). `self.perms@.tracked_borrow(..)`: "expression has mode spec, expected
      mode proof". `let Tracked(m) = self.perms;`: E0507 "cannot move out of `self.perms` which
      is behind a shared reference"; rustc's help `&self.perms` is E0507 "cannot move out of a
      shared reference". The lemma call outside `proof { }`: "The Verus types 'nat' and 'int'
      can only be used in ghost code".
    */
    // BEGIN SPEC
    fn read(&self, i: usize, Tracked(g): Tracked<&GhostPointsTo<nat, nat>>) -> (v: u64)
        requires
            self.wf(),
            i < 8,
            g.id() == self.gauth@.id(),
            self.can_read(i as int, g.value()),
        ensures
            self.perms@.contains_key(i as nat),
            self.perms@[i as nat].id() == self.cells@[i as int].id(),
            self.perms@[i as nat].is_init(),
            v == self.perms@[i as nat].value(),
    // END SPEC
    {
        proof {
            self.lemma_read_safe(i as int, g);
        }
        let tracked p = self.perms.borrow().tracked_borrow(i as nat);
        self.cells[i].read(Tracked(p))
    }

    /* SKELETON · reclaim
      The permissions sit in self.perms behind &mut self; the freed ones move into a local
      tracked map that is returned. eligible is about old(self): the guard table and the epoch
      do not change, freed does.
      1. m = self.min_active_epoch() (milestone): is_min_epoch(self.gauth@@, m), the least
         pinned epoch.                                                                   R8, R9
      2. `let tracked mut out = Map::<nat, PointsTo<u64>>::tracked_empty();` (E097).
      3. `for i in 0..8usize` with five invariants:
           wf                  self.wf()
           the minimum         is_min_epoch(old(self).gauth@@, m)
           done so far         for j < i, freed[j] is old freed[j] or old(self).eligible(j);
                               trigger on `self.freed@[j]`                                     R7
           not yet             for i <= j < 8, freed[j] is old freed[j]
           what out holds      its keys are exactly the eligible j < i (trigger on
                               `out.contains_key(j)`), each for old cells[j]'s cell, init  R7
      4. Body: when node i is not freed and retired at r, free it if r < epoch and (m is None
         or r is below m's value): set freed[i], and in one `proof { }` block move its
         permission from self.perms (tracked_remove through .borrow_mut()) into out
         (tracked_insert), both under `i as nat` (E097). The `!freed[i]` test is what tells
         tracked_remove the key is there.
      5. Return `Tracked(out)`.
      Checkpoints (measured on the solution). Without the `#[trigger]` on "done so far": that
      invariant is "not satisfied at end of loop body" and "loop invariant not satisfied … at
      this loop exit", and the frozen freed postcondition fails. Without the `#[trigger]` on
      out's keys: the same three for that invariant and the out-keys postcondition. Without
      the `!self.freed[i]` test: "precondition not satisfied" at tracked_remove, and out's keys
      "not satisfied at end of loop body". Without the minimum invariant: "invariant not
      satisfied at end of loop body" on `self.wf()` and on "done so far". Freeing when r <= m's
      value: the same two. Without the tracked_insert: out's keys "not satisfied at end of loop
      body".
      `self.perms@.tracked_remove(..)`: "cannot take mutable borrow of ghost-mode place".
    */
    // BEGIN SPEC
    fn reclaim(&mut self) -> (out: Tracked<Map<nat, PointsTo<u64>>>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).gauth@ == old(self).gauth@,
            final(self).cells@ == old(self).cells@,
            final(self).retired@ == old(self).retired@,
            final(self).epoch == old(self).epoch,
            forall|i: int| 0 <= i < 8 ==> #[trigger] final(self).freed@[i] == (old(self).freed@[i] || old(self).eligible(i)),
            forall|i: nat| #[trigger] out@.contains_key(i) <==> i < 8 && old(self).eligible(i as int),
            forall|i: nat| #[trigger] out@.contains_key(i) ==> out@[i].id() == old(self).cells@[i as int].id() && out@[i].is_init(),
    // END SPEC
    {
        let m = self.min_active_epoch();
        let tracked mut out = Map::<nat, PointsTo<u64>>::tracked_empty();
        for i in 0..8usize
            invariant
                self.wf(),
                is_min_epoch(old(self).gauth@@, m),
                forall|j: int| 0 <= j < i ==> #[trigger] self.freed@[j] == (old(self).freed@[j] || old(self).eligible(j)),
                forall|j: int| i <= j < 8 ==> self.freed@[j] == old(self).freed@[j],
                forall|j: nat| #[trigger] out.contains_key(j) <==> j < i && old(self).eligible(j as int),
                forall|j: nat| #[trigger] out.contains_key(j) ==> out[j].id() == old(self).cells@[j as int].id() && out[j].is_init(),
        {
            if !self.freed[i] {
                if let Some(r) = self.retired[i] {
                    let before_guards = match m {
                        None => true,
                        Some(b) => r < b,
                    };
                    if r < self.epoch && before_guards {
                        self.freed.set(i, true);
                        proof {
                            let tracked p = self.perms.borrow_mut().tracked_remove(i as nat);
                            out.tracked_insert(i as nat, p);
                        }
                    }
                }
            }
        }
        Tracked(out)
    }
}

// Part of the milestone min_active_epoch below (change or delete it with that milestone):
// m is the least epoch in the guard table g (None when g is empty), a lower bound of every
// entry, attained by some entry. A definition, not a hole.
spec fn is_min_epoch(g: Map<nat, nat>, m: Option<u64>) -> bool {
    match m {
        None => forall|k: nat| !#[trigger] g.contains_key(k),
        Some(b) => {
            &&& forall|k: nat| #[trigger] g.contains_key(k) ==> b <= g[k]
            &&& exists|k: nat| #[trigger] g.contains_key(k) && g[k] == b
        },
    }
}

impl Domain {
    // MILESTONE (optional: change or delete)
    // The least pinned epoch, computed from pins and stated about gauth@@. A running minimum in
    // an Option over pins (R8: a bound and an "attained" exists, over pins' positions), then
    // wf's pin-table clause moves the facts to gauth@@ (R9 for the exists). Checkpoints
    // (measured on the solution): without the "attained" invariant, "postcondition not
    // satisfied" on is_min_epoch and "assertion failed" at R9's assert (the choose has no
    // witness to name); without R9's assert after the choose, the postcondition alone, with the
    // ✘ on the exists.
    fn min_active_epoch(&self) -> (m: Option<u64>)
        requires
            self.wf(),
        ensures
            is_min_epoch(self.gauth@@, m),
    {
        let mut best: Option<u64> = None;
        for j in 0..self.pins.len()
            invariant
                best is None ==> forall|q: int| 0 <= q < j ==> #[trigger] self.pins@[q] is None,
                best is Some ==> forall|q: int| 0 <= q < j && #[trigger] self.pins@[q] is Some ==> best->0 <= self.pins@[q]->0,
                best is Some ==> exists|q: int| 0 <= q < j && #[trigger] self.pins@[q] == best,
        {
            if let Some(e) = self.pins[j] {
                match best {
                    None => {
                        best = Some(e);
                    },
                    Some(b) => {
                        if e < b {
                            best = Some(e);
                        }
                    },
                }
            }
        }
        proof {
            if best is Some {
                let q = choose|q: int| 0 <= q < self.pins.len() && #[trigger] self.pins@[q] == best;
                assert(self.gauth@@.contains_key(q as nat));
            }
        }
        best
    }

    // MILESTONE (optional: change or delete)
    // A guard of this domain that may read node i finds i's permission in place. `tracked &self`
    // lets the lemma lend the tracked field gauth to agree (R5). Then name the term the per-node
    // clauses of wf are triggered on: an assert about `self.freed@[i]`. Checkpoints (measured on
    // the solution): without the agree, that assert fails; without the assert, all three
    // ensures fail. A plain `&self` receiver: "expression has mode spec, expected mode proof".
    proof fn lemma_read_safe(tracked &self, i: int, tracked g: &GhostPointsTo<nat, nat>)
        requires
            self.wf(),
            0 <= i < 8,
            g.id() == self.gauth@.id(),
            self.can_read(i, g.value()),
        ensures
            self.perms@.contains_key(i as nat),
            self.perms@[i as nat].id() == self.cells@[i].id(),
            self.perms@[i as nat].is_init(),
    {
        g.agree(self.gauth.borrow());
        assert(!self.freed@[i]);
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Read safety is an invariant about freed nodes and pinned guards: a freed node was retired
    before the epoch of every guard still in gauth@@. reclaim keeps it by freeing only below the
    least pinned epoch (milestone min_active_epoch, R8, R9); pin keeps it because a new guard
    pins the current epoch, and wf also says freed nodes were retired before that. Then read's
    guard, once agree ties it to gauth@@ (R5), cannot be one a freed node is visible to.
H2. wf: three lengths; live nodes keep an initialized permission for their cell; freed nodes
    were retired, before epoch, and before every gauth@@ value; gauth@@'s keys are the Some
    positions of pins, with those epochs. Triggers on `self.freed@[i]`. new: R2 in a loop, whose
    invariant names key, id, init and value for every j < i. pin: key pins.len()
    (W1), push, insert (R3). unpin: agree, set None, delete_points_to (W2). read: the lemma
    (R5), tracked_borrow (R6), read (R2). reclaim: min, then a for loop whose "done so far" and
    out-keys invariants carry explicit triggers (R7), moving each freed permission from perms to
    out (E097).
H3. wf's freed clause:  forall|i: int| 0 <= i < 8 && #[trigger] self.freed@[i] ==> {
                            &&& self.retired@[i] is Some
                            &&& self.retired@[i]->0 < self.epoch
                            &&& forall|k: nat| #[trigger] self.gauth@@.contains_key(k)
                                    ==> self.retired@[i]->0 < self.gauth@@[k] }
    pin:      let k = self.pins.len(); self.pins.push(Some(self.epoch));
              let tracked g = self.gauth.borrow_mut().insert(k as nat, self.epoch as nat);
    reclaim:  forall|j: int| 0 <= j < i ==> #[trigger] self.freed@[j] == (old(self).freed@[j]
                  || old(self).eligible(j)),
              proof { let tracked p = self.perms.borrow_mut().tracked_remove(i as nat);
                      out.tracked_insert(i as nat, p); }
    lemma_read_safe:  g.agree(self.gauth.borrow()); assert(!self.freed@[i]);
*/
