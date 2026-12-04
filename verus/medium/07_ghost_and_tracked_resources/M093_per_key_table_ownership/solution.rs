// M093 | Per-key ownership of a table | 15-20 min | GhostMapAuth::new, GhostPointsTo agree and update, GhostSubmap split_points_to and combine_points_to, Tracked borrow/borrow_mut, module privacy
// GOAL
//   A Table keeps four u64 entries, keys 0 to 3, in an exec Vec `vals`. Beside it sits a ghost map
//   (vstd::resource::map, proof-only pieces that are never copied): the authority
//   auth: GhostMapAuth<nat, u64>, whose auth@ is the whole map; a submap s: GhostSubmap<nat, u64>,
//   which owns the keys of its map s@; and a points-to pt: GhostPointsTo<nat, u64>, which owns one
//   key, pt.key(), holding pt.value(). id() (a Loc) names the map a piece belongs to. In Table
//   the authority sits in the Tracked field self.auth, so self.auth@ is the authority and
//   self.auth@@ its map. The frozen wf() says that map has exactly the keys 0 to 3 (k < 4) and
//   agrees with vals. Module `table` keeps the fields private, so outside it an entry is read
//   only by get and changed only by set, each shown the points-to of that key. Implement new,
//   get and set (inside table), then two_writers: take the points-tos of keys 0 and 1 from sub,
//   set key 0 to 7, read key 1, and give both back.
//   Your code may not write `pub` or `impl`, so a helper added inside table exports nothing.
// BANNED: pub, impl
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use vstd::resource::map::{GhostMapAuth, GhostPointsTo, GhostSubmap};

verus! {

// BEGIN SPEC
mod table {
    use vstd::prelude::*;
    use vstd::resource::Loc;
    use vstd::resource::map::{GhostMapAuth, GhostPointsTo, GhostSubmap};

    pub struct Table {
        vals: Vec<u64>,
        auth: Tracked<GhostMapAuth<nat, u64>>,
    }

    impl Table {
        pub closed spec fn wf(&self) -> bool {
            &&& self.vals@.len() == 4
            &&& forall|k: nat| self.auth@@.contains_key(k) <==> k < 4
            &&& forall|k: nat| k < 4 ==> self.auth@@[k] == self.vals@[k as int]
        }

        pub closed spec fn id(&self) -> Loc {
            self.auth@.id()
        }
// END SPEC

        /* SKELETON · new
          Inside `table` the closed fns wf() and id() unfold to the fields, and a `Table { … }`
          literal is allowed. Nothing is borrowed: new makes every piece it returns.
          1. Make the authority and a submap of the same map in one call (R1):
             `let tracked (auth, sub) = GhostMapAuth::new(m);`, with m the four keys 0 to 3
             all mapped to 0, written as a `map![0nat => 0u64, …]` literal.                      R1
          2. Return the Table (vals: four zeros; auth wrapped as `Tracked(auth)`) and Tracked(sub).
             wf() and both ensures then follow with no further step.
          Checkpoints (measured on the solution). The stub: "postcondition not satisfied" on
          `r.0.wf()` (✘ `r.0.vals.view().len() == 4`) and on `r.1@.id() == r.0.id()` (the two
          dummies are pieces of different maps). With `vec![0, 0, 0]`: the first of those, the
          same ✘. With a map that leaves out key 3: "postcondition not satisfied" on `r.0.wf()`,
          ✘ `r.0.auth.view().dom().to_iset().contains(k) == (k < 4)` (how the tree prints
          `contains_key`) and ✘ `r.0.auth.view().index(k) == r.0.vals.view().index(k)`, and on
          `r.1@@ == map![…]`. (The tree prints `self.auth@@` as `self.auth.view()`.)
        */
// BEGIN SPEC
        pub fn new() -> (r: (Table, Tracked<GhostSubmap<nat, u64>>))
            ensures
                r.0.wf(),
                r.1@.id() == r.0.id(),
                r.1@@ == map![0nat => 0u64, 1nat => 0u64, 2nat => 0u64, 3nat => 0u64],
// END SPEC
        {
            let tracked (auth, sub) = GhostMapAuth::new(
                map![0nat => 0u64, 1nat => 0u64, 2nat => 0u64, 3nat => 0u64],
            );
            (Table { vals: vec![0, 0, 0, 0], auth: Tracked(auth) }, Tracked(sub))
        }

        /* SKELETON · get
          pt is borrowed (`&GhostPointsTo`), and so is the authority, in the Tracked field
          self.auth of `&self`. There is no bound on k in `requires`: it comes from pt.
          1. In a `proof { }` block, let pt agree with the authority, lent by
             `self.auth.borrow()` (R2). Then pt.key() is a key of auth@ holding pt.value(), and
             wf() turns that into k < 4 and vals[k] == pt.value().                               R2
          2. Return self.vals[k].
          Checkpoints (measured on the solution). Without the agree: "precondition not satisfied"
          at `self.vals[k]` (pointing into std_specs/vec.rs: the index is not known to be in
          bounds) and "postcondition not satisfied" on `r == pt.value()`. Returning `pt.value()`:
          no verification, but "cannot call function … value with mode spec" (pt.value() is
          spec: the exec u64 has to come from vals). With `pt.agree(&self.auth@)`: "expression has
          mode spec, expected mode proof" (`@` is a spec copy, not the tracked authority).
        */
// BEGIN SPEC
        pub fn get(&self, k: usize, Tracked(pt): Tracked<&GhostPointsTo<nat, u64>>) -> (r: u64)
            requires
                self.wf(),
                pt.id() == self.id(),
                pt.key() == k as nat,
            ensures
                r == pt.value(),
// END SPEC
        {
            // WHY: no bound on k is given; the points-to agreeing with auth puts k among 0 to 3.
            proof { pt.agree(self.auth.borrow()); }
            self.vals[k]
        }

        /* SKELETON · set
          pt is a `&mut` borrow from the caller, and the authority sits in the Tracked field
          self.auth of `&mut self`: neither can be moved out, both change in place.
          1. Agree first, as in get (R2): it gives k < 4 for the Vec write.                       R2
          2. In a `proof { }` block, update the points-to and the authority together with
             `pt.update(self.auth.borrow_mut(), v)` (R3; borrow_mut lends the authority in the
             field, as in M087). Afterwards pt.value() == v and auth@ holds v at key k.         R2 → R3
          3. Write v into vals at k (`self.vals.set(k, v)`), so that wf() holds again.
          Checkpoints (measured on the solution). Without the agree: "precondition not satisfied"
          at `self.vals.set(k, v)` (the index) and "postcondition not satisfied" on
          `final(self).wf()`. Without the update: "postcondition not satisfied" on
          `final(self).wf()` (✘ `….auth.view().index(k) == ….vals.view().index(k)`) and on
          `final(pt).value() == v`. Without the Vec write: the first of those two only. With
          `let Tracked(a) = self.auth;`: no verification, but E0507 "cannot move out of
          `self.auth` which is behind a mutable reference"; its help line ("consider borrowing
          here": `&self.auth`) is E0507 again, "cannot move out of a shared reference" (and
          `&mut self.auth`, "…of a mutable reference"). With `pt.update(&mut self.auth@, v)`:
          "cannot take mutable borrow of ghost-mode place". Use `.borrow_mut()`.
        */
// BEGIN SPEC
        pub fn set(&mut self, k: usize, Tracked(pt): Tracked<&mut GhostPointsTo<nat, u64>>, v: u64)
            requires
                old(self).wf(),
                old(pt).id() == old(self).id(),
                old(pt).key() == k as nat,
            ensures
                final(self).wf(),
                final(self).id() == old(self).id(),
                final(pt).id() == old(pt).id(),
                final(pt).key() == old(pt).key(),
                final(pt).value() == v,
// END SPEC
        {
            proof { pt.agree(self.auth.borrow()); }
            proof { pt.update(self.auth.borrow_mut(), v); }
            self.vals.set(k, v);
        }
// BEGIN SPEC
    }
} // mod table

use table::Table;
// END SPEC

/* SKELETON · two_writers
  Outside `table`, t.vals and t.auth are private and wf() and id() are only names: what you know
  is the contracts of get and set, and the ensures of the submap's split_points_to and
  combine_points_to. sub is a `&mut` borrow of the caller's submap; old(sub)@ is its map at entry.
  1. Take the points-tos of keys 0 and 1 off sub (R4): `let tracked mut p0 =
     sub.split_points_to(0);` (mut: p0 is lent as &mut) and `let tracked p1 = …(1);`.
     p1.value() is then old(sub)@[1].                                                           R4
  2. Set key 0 to 7: `t.set(0, Tracked(&mut p0), 7);` lends p0 to set (M086 lends a key the
     same way). Its requires hold: p0 has sub's id, which is t.id(), and key 0.
  3. Read key 1: `let r = t.get(1, Tracked(&p1));`, so r == p1.value(). set was never given p1,
     so p1 is exactly as step 1 left it: that is the frame, and it needs no step.
  4. In a `proof { }` block, give p0 and p1 back to sub (R5). Return r.                         R5
  Checkpoints (measured on the solution). Without giving p1 back (or p0, or both):
  "postcondition not satisfied" on `final(sub)@ == old(sub)@.insert(0, 7)`, ✘
  `(mut_ref_future(old(sub))).view() =~= (mut_ref_current(old(sub))).view().insert(0, 7)` (the
  pieces were dropped, which Verus allows). Without the set: the same error. With key 0 split
  twice: "precondition not satisfied" at the second split_points_to (key 0 has left sub) and at
  get, on `pt.key() == k as nat`. With `t.get(1, Tracked(&p0))`: the same precondition and
  "postcondition not satisfied" on `r == old(sub)@[1]`. With `t.vals[1]`: no verification, but
  "field `vals` of struct `table::Table` is private". With `Tracked(p0)` passed to set: E0308
  "mismatched types … expected `&mut GhostPointsTo<nat, u64>`".
*/
// BEGIN SPEC
fn two_writers(t: &mut Table, Tracked(sub): Tracked<&mut GhostSubmap<nat, u64>>) -> (r: u64)
    requires
        old(t).wf(),
        old(sub).id() == old(t).id(),
        old(sub)@.contains_key(0),
        old(sub)@.contains_key(1),
    ensures
        final(t).wf(),
        final(t).id() == old(t).id(),
        final(sub).id() == old(sub).id(),
        final(sub)@ == old(sub)@.insert(0, 7),
        r == old(sub)@[1],
// END SPEC
{
    let tracked mut p0 = sub.split_points_to(0);
    let tracked p1 = sub.split_points_to(1);
    t.set(0, Tracked(&mut p0), 7);
    let r = t.get(1, Tracked(&p1));
    proof {
        // WHY: tracked values may be dropped silently; only the ensures on sub makes them return.
        sub.combine_points_to(p0);
        sub.combine_points_to(p1);
    }
    r
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Every entry is reached through its points-to. pt.agree tells get and set that the key is in
    bounds and the value current (R2); pt.update changes the value and the authority together
    (R3). two_writers has no points-to until it takes them off sub (R4), and must give them back
    (R5). new makes the authority and the submap in one call (R1).
H2. new: GhostMapAuth::new on the all-zero map (R1). get: agree through self.auth.borrow() (R2),
    then index vals. set: agree (R2), update through self.auth.borrow_mut() (R3), then
    vals.set. two_writers: split keys 0 and 1 (R4), set key 0 through Tracked(&mut p0), get key 1
    through Tracked(&p1), combine both back (R5). W1 and W2 in the guide chain the same entries.
H3. new:  let tracked (auth, sub) = GhostMapAuth::new(map![0nat => 0u64, 1nat => 0u64, …]);
    set:  proof { pt.agree(self.auth.borrow()); }  proof { pt.update(self.auth.borrow_mut(), v); }
    two_writers: let tracked mut p0 = sub.split_points_to(0);  …
                 proof { sub.combine_points_to(p0); sub.combine_points_to(p1); }
*/
