// H046 | Sharded table with submap ownership | 30-45 min | GhostSubmap agree, update, split and combine, Map restrict/remove_keys/union_prefer_right, loop over a tracked &mut submap, Tracked borrow/borrow_mut, frame reasoning, module privacy
// GOAL
//   A Table keeps eight u64 entries, keys 0 to 7, in an exec Vec `vals`. Beside it sits the
//   authority auth: GhostMapAuth<nat, u64> of a ghost map (vstd::resource::map: proof-only pieces
//   that are never copied); auth@ is the whole map (the field is Tracked<GhostMapAuth<..>>, so in
//   code the map is self.auth@@: the first @ opens the Tracked, the second is the authority's map),
//   and the frozen wf() says its keys are exactly 0 to 7 and it agrees with vals. Workers hold
//   shards: a shard s: GhostSubmap<nat, u64> owns the keys of its map s@, and no other piece of the
//   same map owns them. id() (a Loc) names the map a piece belongs to. A key changes only through
//   its owner, together with the authority. In code, lo..hi is Rust's range: lo <= k < hi.
//   Inside module `table` (fields private; new is given), implement read (the value of key k,
//   shown a shard that owns k) and add_range (add delta to every key k with lo <= k < hi of a
//   shard, in vals and in the ghost map). Outside it, implement split_shard (carve the keys `keys`
//   off a shard), migrate (move keys from one shard to another) and worker_round: worker A (shard
//   a, keys 0 to 3) adds delta to all its keys while worker B (shard b, keys 4 to 7) holds the
//   rest; B reads key 5, which A could not touch; then key 3 moves from A to B and is read
//   through B. For maps m, m2 and a set ks: m.restrict(ks) keeps only the keys in ks,
//   m.remove_keys(ks) drops them, and m.union_prefer_right(m2) is m with every entry of m2 added
//   (m2 wins on a shared key).
//   Your code may not write `pub` or `impl`, so a helper added inside `table` exports nothing.
// BANNED: pub, impl
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use vstd::resource::map::{GhostMapAuth, GhostSubmap};

verus! {

// BEGIN SPEC
mod table {
    use vstd::prelude::*;
    use vstd::resource::Loc;
    use vstd::resource::map::{GhostMapAuth, GhostSubmap};

    pub struct Table {
        vals: Vec<u64>,
        auth: Tracked<GhostMapAuth<nat, u64>>,
    }

    impl Table {
        pub closed spec fn wf(&self) -> bool {
            &&& self.vals@.len() == 8
            &&& forall|k: nat| self.auth@@.contains_key(k) <==> k < 8
            &&& forall|k: nat| k < 8 ==> self.auth@@[k] == self.vals@[k as int]
        }

        pub closed spec fn id(&self) -> Loc {
            self.auth@.id()
        }

        // Given (frozen, already proved): a table of eight zeros, and one shard that owns all
        // eight keys.
        pub fn new() -> (r: (Table, Tracked<GhostSubmap<nat, u64>>))
            ensures
                r.0.wf(),
                r.1@.id() == r.0.id(),
                forall|k: nat| r.1@@.contains_key(k) <==> k < 8,
                forall|k: nat| k < 8 ==> r.1@@[k] == 0,
        {
            let tracked (auth, all) = GhostMapAuth::new(
                map![0nat => 0u64, 1nat => 0u64, 2nat => 0u64, 3nat => 0u64,
                     4nat => 0u64, 5nat => 0u64, 6nat => 0u64, 7nat => 0u64],
            );
            (Table { vals: vec![0, 0, 0, 0, 0, 0, 0, 0], auth: Tracked(auth) }, Tracked(all))
        }
// END SPEC

        /* SKELETON · read
          Inside `table` the closed fns wf() and id() unfold to the fields. The shard is borrowed
          (`&GhostSubmap`), and so is the authority, in the Tracked field self.auth of `&self`.
          There is no bound on k in `requires`: it comes from the shard.
          1. In a `proof { }` block, call the milestone lemma_shard_agrees on the shard, the
             authority lent by `self.auth.borrow()`, and `k as nat` (R1). Afterwards auth@ has
             key k, holding shard@[k], and wf() turns that into k < 8 and vals[k] == shard@[k].  R1
          2. Return self.vals[k].
          Milestone lemma_shard_agrees: one call of the submap's agree (R1). In that proof fn the
          two ensures name both facts, and that is enough for Verus to apply agree's forall.
          Checkpoints (measured on the solution). Without step 1: "precondition not satisfied" at
          `self.vals[k]` (into std_specs/vec.rs: the index is not known to be in bounds) and
          "postcondition not satisfied" on `r == shard@[k as nat]`. With a bare
          `proof { shard.agree(self.auth.borrow()); }` in place of step 1: the same two errors
          (R1: agree gives a forall, not yet applied to k; adding
          `assert(self.auth@@.contains_key(k as nat));` after it applies it). With `&self.auth@`
          in place of `self.auth.borrow()`: "expression has mode spec, expected mode proof". Returning
          `shard@[k as nat]`: "The Verus types 'nat' and 'int' can only be used in ghost code"
          (the shard's map is spec; the exec value comes from vals). lemma_shard_agrees with an
          empty body: "postcondition not satisfied" on both of its ensures.
        */
// BEGIN SPEC
        pub fn read(&self, k: usize, Tracked(shard): Tracked<&GhostSubmap<nat, u64>>) -> (r: u64)
            requires
                self.wf(),
                shard.id() == self.id(),
                shard@.contains_key(k as nat),
            ensures
                r == shard@[k as nat],
// END SPEC
        {
            proof { lemma_shard_agrees(shard, self.auth.borrow(), k as nat); }
            self.vals[k]
        }

        /* SKELETON · add_range
          The shard is a `&mut` borrow from the caller: old(shard)@ is its map at entry and
          shard@ the current one. The authority sits in the Tracked field self.auth of
          `&mut self`. The milestone add_at does one key and keeps wf().
          1. One loop, for i in lo..hi, whose body is `self.add_at(Tracked(shard), i, delta);`.
             `Tracked(shard)` lends the `&mut` again on each pass (W3): shard stays yours.   R5
          2. Invariants. Inside the loop the requires are not known, so restate what add_at needs
             (R5). One line per role:
               the table: self.wf(), and self.id() as at entry                                  R5
               the ids: shard.id() as at entry, and old(shard).id() == old(self).id()           R5
               the shard keeps its keys: its dom() is old(shard)@'s                             R5
               the two requires about lo..hi, restated                                          R5
               the done part: keys k with lo <= k < i hold their old value + delta              R5
               the untouched part: every other key of old(shard)@ holds its old value           R5
          3. After the loop the invariants at i = hi are the postconditions: nothing to add.
          Milestones. add_at: lemma_shard_agrees (as in read) gives k < 8 and vals[k] ==
          shard@[k]; compute v = vals[k] + delta; in a `proof { }` block call set_entry with the
          authority lent by `self.auth.borrow_mut()`; then self.vals.set(k, v). set_entry: one
          call of the submap's update with the one-key map `map![k => v]` (R2).
          Checkpoints (measured on the solution). Without `old(shard).id() == old(self).id()`:
          "precondition not satisfied" at the add_at call (✘ on the id equality). Without
          self.wf(): "postcondition not satisfied" on `final(self).wf()` and the same
          precondition. Without the dom() line: "postcondition not satisfied" on
          `final(shard)@.dom() == old(shard)@.dom()` and the precondition (✘ on contains_key).
          Without the restated "every key of lo..hi is in old(shard)@": "invariant not satisfied
          at end of loop body" on the dom() line, and the precondition. Without the restated
          overflow bound: "invariant not satisfied at end of loop body" on the done part, and the
          precondition (✘ `… + tmp% <= 18446744073709551615`). Without the done part:
          "postcondition not satisfied" on the `lo <= k < hi ==> …` clause. Without the
          untouched part: that clause's sibling (`… && !(lo <= k < hi) ==> …`), the done part
          not maintained, and the precondition.
          In add_at: without the agree, "precondition not satisfied" at `self.vals[k]` and at
          `self.vals.set(k, v)`, and "possible arithmetic underflow/overflow" at
          `self.vals[k] + delta`. Without set_entry: "postcondition not satisfied" on
          `final(self).wf()` (✘ `….auth.view().index(k) == ….vals.view().index(k)`) and on the
          `final(shard)@ == …insert(…)` clause. Without the Vec write: the first of those only.
          With `&mut self.auth@`: "cannot take mutable borrow of ghost-mode place". With
          `let Tracked(mut a) = self.auth;`: E0507 "cannot move out of `self.auth` which is
          behind a mutable reference"; its help line ("consider borrowing here": `&self.auth`) is
          E0507 again, "cannot move out of a shared reference" (`&mut self.auth`: "…of a mutable
          reference"). set_entry called outside `proof { }`: "The Verus types 'nat' and 'int'
          can only be used in ghost code" (the `k as nat`). In set_entry, an empty body:
          "postcondition not satisfied" on both map clauses; a map whose key the shard does not
          own: also "precondition not satisfied" at update.
        */
// BEGIN SPEC
        pub fn add_range(
            &mut self,
            Tracked(shard): Tracked<&mut GhostSubmap<nat, u64>>,
            lo: usize,
            hi: usize,
            delta: u64,
        )
            requires
                old(self).wf(),
                old(shard).id() == old(self).id(),
                lo <= hi,
                forall|k: nat| lo <= k < hi ==> old(shard)@.contains_key(k),
                forall|k: nat| lo <= k < hi ==> old(shard)@[k] + delta <= u64::MAX,
            ensures
                final(self).wf(),
                final(self).id() == old(self).id(),
                final(shard).id() == old(shard).id(),
                final(shard)@.dom() == old(shard)@.dom(),
                forall|k: nat| lo <= k < hi ==> final(shard)@[k] == old(shard)@[k] + delta,
                forall|k: nat| old(shard)@.contains_key(k) && !(lo <= k < hi)
                    ==> final(shard)@[k] == old(shard)@[k],
// END SPEC
        {
            for i in lo..hi
                invariant
                    self.wf(),
                    self.id() == old(self).id(),
                    shard.id() == old(shard).id(),
                    old(shard).id() == old(self).id(),
                    shard@.dom() == old(shard)@.dom(),
                    forall|k: nat| lo <= k < hi ==> old(shard)@.contains_key(k),
                    forall|k: nat| lo <= k < hi ==> old(shard)@[k] + delta <= u64::MAX,
                    forall|k: nat| lo <= k < i ==> shard@[k] == old(shard)@[k] + delta,
                    forall|k: nat| old(shard)@.contains_key(k) && !(lo <= k < i)
                        ==> shard@[k] == old(shard)@[k],
            {
                self.add_at(Tracked(shard), i, delta);
            }
        }

        // MILESTONE (optional: change or delete)
        // Add delta to one key of a shard, in vals and in the ghost map.
        fn add_at(&mut self, Tracked(shard): Tracked<&mut GhostSubmap<nat, u64>>, k: usize, delta: u64)
            requires
                old(self).wf(),
                old(shard).id() == old(self).id(),
                old(shard)@.contains_key(k as nat),
                old(shard)@[k as nat] + delta <= u64::MAX,
            ensures
                final(self).wf(),
                final(self).id() == old(self).id(),
                final(shard).id() == old(shard).id(),
                final(shard)@ == old(shard)@.insert(k as nat, (old(shard)@[k as nat] + delta) as u64),
        {
            proof { lemma_shard_agrees(shard, self.auth.borrow(), k as nat); }
            let v = self.vals[k] + delta;
            proof { set_entry(shard, self.auth.borrow_mut(), k as nat, v); }
            self.vals.set(k, v);
        }
    }

    // MILESTONE (optional: change or delete)
    // What a shard says about one of its keys: the authority has that key, with the same value.
    proof fn lemma_shard_agrees(tracked shard: &GhostSubmap<nat, u64>, tracked auth: &GhostMapAuth<nat, u64>, k: nat)
        requires
            shard.id() == auth.id(),
            shard@.contains_key(k),
        ensures
            auth@.contains_key(k),
            auth@[k] == shard@[k],
    {
        shard.agree(auth);
    }

    // MILESTONE (optional: change or delete)
    // Write v at key k of a shard and of the authority, together.
    proof fn set_entry(
        tracked shard: &mut GhostSubmap<nat, u64>,
        tracked auth: &mut GhostMapAuth<nat, u64>,
        k: nat,
        v: u64,
    )
        requires
            old(shard).id() == old(auth).id(),
            old(shard)@.contains_key(k),
        ensures
            final(shard).id() == old(shard).id(),
            final(auth).id() == old(auth).id(),
            final(shard)@ == old(shard)@.insert(k, v),
            final(auth)@ == old(auth)@.insert(k, v),
    {
        shard.update(auth, map![k => v]);
    }
// BEGIN SPEC
} // mod table

use table::Table;
// END SPEC

/* SKELETON · split_shard
  sub is a `&mut` borrow of a shard; keys is a spec set of its keys.
  1. Split keys off sub with the submap's split (R3) and return the piece. Its ensures give the
     piece's map as old(sub)@ restricted to keys and leave sub the rest; Verus compares the
     maps by itself, so no =~= step is needed.                                                  R3
  Checkpoints (measured on the solution). The stub, GhostSubmap::dummy(): "postcondition not
  satisfied" on `r.id() == old(sub).id()` (a dummy is a piece of a new map) and on
  `r@ == old(sub)@.restrict(keys)`; the tree also marks the remove_keys clause ✘.
*/
// BEGIN SPEC
proof fn split_shard(tracked sub: &mut GhostSubmap<nat, u64>, keys: Set<nat>) -> (tracked r: GhostSubmap<nat, u64>)
    requires
        keys <= old(sub)@.dom(),
    ensures
        final(sub).id() == old(sub).id(),
        r.id() == old(sub).id(),
        r@ == old(sub)@.restrict(keys),
        final(sub)@ == old(sub)@.remove_keys(keys),
// END SPEC
{
    sub.split(keys)
}

/* SKELETON · migrate
  from and to are `&mut` borrows of two shards of one map.
  1. Carve keys off from with your split_shard (R3), binding the piece with `let tracked`.      R3
  2. Give the piece to `to` with the submap's combine (R4). Its ensures also say the piece's keys
     were not in old(to): two shards never own the same key. That is the last postcondition.   R4
  The two steps act on different borrowed shards: split on from, combine on to.
  Checkpoints (measured on the solution). Without step 2: "postcondition not satisfied" on the
  `union_prefer_right` clause and on `old(to)@.dom().disjoint(keys)` (the piece was dropped,
  which Verus allows).
*/
// BEGIN SPEC
proof fn migrate(tracked from: &mut GhostSubmap<nat, u64>, tracked to: &mut GhostSubmap<nat, u64>, keys: Set<nat>)
    requires
        old(from).id() == old(to).id(),
        keys <= old(from)@.dom(),
    ensures
        final(from).id() == old(from).id(),
        final(to).id() == old(to).id(),
        final(from)@ == old(from)@.remove_keys(keys),
        final(to)@ == old(to)@.union_prefer_right(old(from)@.restrict(keys)),
        old(to)@.dom().disjoint(keys),
// END SPEC
{
    let tracked piece = split_shard(from, keys);
    to.combine(piece);
}

/* SKELETON · worker_round
  Outside `table`, t's fields are private and wf() and id() are only names: what you know is
  the contracts of read, add_range, split_shard and migrate. a and b are `&mut` borrows of two
  shards of t's map; old(a)@ and old(b)@ are their maps at entry.
  1. Worker A adds delta to every one of its keys with add_range, lending a (a `&mut`
     parameter is lent again by wrapping it in Tracked, as in W3).
  2. Worker B reads key 5 with read, lending b (a `&mut` lent where `&` is expected). add_range
     was never given b, so b@ is still old(b)@: that is the frame, and it needs no step.
  3. Move key 3 from A to B with migrate, in a `proof { }` block (a set of keys is spec). b@ is
     then old(b)@ with key 3 added, holding A's new value.                                   R3 → R4
  4. Read key 3 through b, and return the two values.
  Checkpoints (measured on the solution). Without step 3: "precondition not satisfied" at the
  second read, on `shard@.contains_key(k as nat)` (✘ `….contains(3)`), and "postcondition not
  satisfied" on `r.1 == old(a)@[3] + delta`. Reading key 3 through a after step 3: the same two
  errors. Step 3 before step 1: "precondition not satisfied" at add_range (key 3 has left a)
  and the same postcondition. Without step 1: "postcondition not satisfied" on
  `r.1 == old(a)@[3] + delta` and on `forall|k: nat| k < 3 ==> final(a)@[k] == old(a)@[k] + delta`.
  Calling migrate outside `proof { }`: "cannot use `vstd::prelude::spec_literal_nat` in
  executable context" (the set literal is spec).
*/
// BEGIN SPEC
fn worker_round(
    t: &mut Table,
    Tracked(a): Tracked<&mut GhostSubmap<nat, u64>>,
    Tracked(b): Tracked<&mut GhostSubmap<nat, u64>>,
    delta: u64,
) -> (r: (u64, u64))
    requires
        old(t).wf(),
        old(a).id() == old(t).id(),
        old(b).id() == old(t).id(),
        forall|k: nat| old(a)@.contains_key(k) <==> k < 4,
        forall|k: nat| old(b)@.contains_key(k) <==> 4 <= k < 8,
        forall|k: nat| k < 4 ==> old(a)@[k] + delta <= u64::MAX,
    ensures
        final(t).wf(),
        final(t).id() == old(t).id(),
        final(a).id() == old(a).id(),
        final(b).id() == old(b).id(),
        r.0 == old(b)@[5],
        r.1 == old(a)@[3] + delta,
        forall|k: nat| final(a)@.contains_key(k) <==> k < 3,
        forall|k: nat| k < 3 ==> final(a)@[k] == old(a)@[k] + delta,
        final(b)@ == old(b)@.insert(3, r.1),
// END SPEC
{
    t.add_range(Tracked(a), 0, 4, delta);
    let r0 = t.read(5, Tracked(b));
    proof { migrate(a, b, set![3nat]); }
    let r1 = t.read(3, Tracked(b));
    (r0, r1)
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. A shard is the permission for its keys. Shown to the authority (agree, R1) it gives read
    and add_at the bound k < 8 and the current value; it changes a key only together with the
    authority (update, R2); and keys move between shards by split and combine (R3, R4).
    add_range is a loop of add_at (R5); worker_round only calls the four contracts.
H2. read: lemma_shard_agrees through self.auth.borrow(), then vals[k]. add_at: the same lemma,
    v = vals[k] + delta, set_entry through self.auth.borrow_mut(), vals.set. add_range:
    for i in lo..hi with the invariants of its SKELETON (R5). split_shard: sub.split (R3).
    migrate: split_shard, then to.combine (R4). worker_round: add_range on a, read 5 on b,
    migrate {3} from a to b, read 3 on b.
H3. lemma_shard_agrees: shard.agree(auth);   set_entry: shard.update(auth, map![k => v]);
    add_range invariants:
        self.wf(), self.id() == old(self).id(), shard.id() == old(shard).id(),
        old(shard).id() == old(self).id(), shard@.dom() == old(shard)@.dom(),
        (the two requires foralls about lo..hi, unchanged),
        forall|k: nat| lo <= k < i ==> shard@[k] == old(shard)@[k] + delta,
        forall|k: nat| old(shard)@.contains_key(k) && !(lo <= k < i) ==> shard@[k] == old(shard)@[k],
    migrate: let tracked piece = split_shard(from, keys); to.combine(piece);
*/
