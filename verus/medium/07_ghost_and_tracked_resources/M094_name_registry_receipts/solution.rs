// M094 | Name registry with duplicable receipts | 20 min | GhostMapAuth new/insert, GhostPersistentPointsTo persist/duplicate/agree, Tracked::borrow, learner-written wf over Vec + ghost map, search loop with no not-found exit
// GOAL
//   A Registry binds names to values (both u64), each name at most once and for good: the first
//   claim wins, as in a first-come name registry (ENS-style) or content-addressed storage. Its
//   exec state is two Vecs, names[i] bound to vals[i]. Its ghost state is auth, a
//   GhostMapAuth<u64, u64>: a tracked (proof-only, uncopyable) authority over a ghost map auth@@
//   from name to value, named by id(), a Loc (vstd's identifier for one ghost resource, so pieces
//   with equal ids belong to the same map). Registering a free name returns a receipt, a
//   GhostPersistentPointsTo: a tracked proof that the map at that id holds name -> value. A
//   receipt can be copied (duplicate) but never changed, so the binding it names is frozen.
//   Write wf() (well-formedness: the invariant every Registry keeps; stub: true), which ties the
//   Vecs to auth@@ both ways; new() (the empty map); register (None iff the name is taken, else
//   the map gains the binding and you get a receipt); lookup (the receipt's value: with a receipt
//   there is no "not found"); and register_and_share (register, and two receipts). wf is yours,
//   but new must establish it and every other ensures is frozen. The client first_claim_wins at
//   the bottom is given and frozen.
//
// GUIDE
//   Entries R1–R7: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   wf and each function below have a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use vstd::resource::map::{GhostMapAuth, GhostPersistentPointsTo};
use vstd::resource::Loc;

verus! {

broadcast use vstd::seq_lib::group_seq_properties;

/* SKELETON · wf
  wf() is all that register and lookup know about self, and new must make it true for the empty
  registry. Three clauses, joined with &&&:
    1. names and vals have the same length (lookup reads vals[i] where it found names[i]).
    2. every entry is bound in the map: for each index i of names, auth@@ has the key names[i]
       and maps it to vals[i]. Put #[trigger] on names[i].
    3. every key of the map is among names: forall|k: u64| …, with #[trigger] on the
       auth@@.contains_key(k) side. This is the direction that turns "not found in names" into
       "not in the map" (R1).                                                                  R1
  Checkpoints (measured with the solution's functions). With the stub's true: "postcondition
  not satisfied" on `r is None <==> old(self).auth@@.contains_key(name)` at both of register's
  returns, "precondition not satisfied" on register's insert, and in lookup "postcondition not
  satisfied" on `v == r.value()` at both returns plus "precondition not satisfied" on
  `self.vals[i]`. Without clause 3, or with clause 3 but no #[trigger] (Verus then picks
  names@.contains(k), which no line mentions): "precondition not satisfied" on register's insert,
  "postcondition not satisfied" on `r is None <==> …` at register's last line, and on
  `v == r.value()` at lookup's last line (the 0).
*/
// BEGIN SPEC
struct Registry {
    names: Vec<u64>,
    vals: Vec<u64>,
    auth: Tracked<GhostMapAuth<u64, u64>>,
}

impl Registry {
    spec fn id(&self) -> Loc {
        self.auth@.id()
    }

    spec fn wf(&self) -> bool
// END SPEC
    {
        &&& self.names.len() == self.vals.len()
        &&& forall|i: int|
            0 <= i < self.names.len() ==> self.auth@@.contains_key(#[trigger] self.names[i])
                && self.auth@@[self.names[i]] == self.vals[i]
        &&& forall|k: u64| #[trigger] self.auth@@.contains_key(k) ==> self.names@.contains(k)
    }

    /* SKELETON · new
      1. Allocate a fresh authority over the empty map, Map::empty(), with GhostMapAuth::new in a
         `let tracked` (R2). It also returns a submap that owns every key of the map (none
         here): bind it to `_all` and let it drop.                                             R2
      2. Build the Registry: two empty Vecs, and the authority wrapped as Tracked(..).
      Checkpoints (measured with the solution's wf). The stub's GhostMapAuth::dummy():
      "postcondition not satisfied" on `r.auth@@ == Map::<u64, u64>::empty()` and on `r.wf()`,
      with ✘ on `r.names.view().contains(k)` (dummy's ensures say nothing about its map, so
      it may have keys that the empty names lack).
    */
// BEGIN SPEC
    fn new() -> (r: Registry)
        ensures
            r.wf(),
            r.auth@@ == Map::<u64, u64>::empty(),
// END SPEC
    {
        let tracked (auth, _all) = GhostMapAuth::<u64, u64>::new(Map::empty());
        Registry { names: Vec::new(), vals: Vec::new(), auth: Tracked(auth) }
    }

    /* SKELETON · register
      About the ghost map, all you know is the ensures of its proof fns (R2, R4–R7). The authority
      sits in self.auth, a Tracked field behind &mut self: change it in place through
      self.auth.borrow_mut() (M087's R2), in proof code (a `let tracked` line).
      1. Scan names: for i in 0..self.names.len(), and return None on a match. Invariants:
         self.wf() (restated: inside a loop the requires are not known), and "name is not
         among names[0..i)", forall|j: int| 0 <= j < i ==> ….                                   R3
      2. After the loop name is in none of names, so by wf's clause 3 it is not a key of
         auth@@ (R1). Insert the binding into the authority through borrow_mut, keeping the
         points-to that insert returns in a `let tracked` (R4).                              R1 → R4
      3. Push name onto names and val onto vals, so that wf holds again. That old names stay
         in names@ after a push is a Seq fact: put
         `broadcast use vstd::seq_lib::group_seq_properties;` at file level, right after
         `verus! {` (M046).
      4. Persist the points-to into a receipt (R5) and return it as Some(Tracked(..)).          R5
      Checkpoints (measured on the solution). Without the "not among" invariant:
      "precondition not satisfied" on the insert, and "postcondition not satisfied" on
      `final(self).wf()`. No scan at all (insert at once, with no presence check): the same
      precondition failure, and "postcondition not satisfied" on `final(self).wf()` and on
      `r is None <==> …`. Without self.wf() in the invariant: "postcondition not satisfied" on
      `final(self).wf()` and on `r is None <==> …`, both at the `return None`. Without the
      broadcast use: "postcondition not satisfied" on `final(self).wf()`, with ✘ on
      `names.view().contains(k)`. Mode and borrow errors (no verification-results line):
      `self.auth@.insert(..)`: "cannot take mutable borrow of ghost-mode place" (`@` is a spec
      copy). `let Tracked(a) = self.auth;`: E0507 "cannot move out of `self.auth` which is
      behind a mutable reference", and rustc's help ("consider borrowing here": `&self.auth`)
      is E0507 again, "cannot move out of a shared reference" (`&mut self.auth`: "…of a mutable
      reference"). The insert as a plain statement: "cannot call function … with mode proof".
      Returning Some(Tracked(pt)) without persist: E0308 "mismatched types".
    */
// BEGIN SPEC
    fn register(&mut self, name: u64, val: u64) -> (r: Option<Tracked<GhostPersistentPointsTo<u64, u64>>>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).id() == old(self).id(),
            r is None <==> old(self).auth@@.contains_key(name),
            r is None ==> final(self).auth@@ == old(self).auth@@,
            r is Some ==> final(self).auth@@ == old(self).auth@@.insert(name, val),
            r matches Some(t) ==> t@.id() == old(self).id() && t@@ == (name, val),
// END SPEC
    {
        for i in 0..self.names.len()
            invariant
                self.wf(),
                forall|j: int| 0 <= j < i ==> self.names[j] != name,
        {
            if self.names[i] == name {
                return None;
            }
        }
        let tracked pt = self.auth.borrow_mut().insert(name, val);
        self.names.push(name);
        self.vals.push(val);
        Some(Tracked(pt.persist()))
    }

    /* SKELETON · lookup
      The receipt r is lent (Tracked<&..>), and so is self: read the authority as
      self.auth.borrow(), a &GhostMapAuth (R6).
      1. In a proof { } block, make the receipt agree with the authority (R6): afterwards
         auth@@ maps name to r.value().                                                        R6
      2. Scan names as in register; on a match return vals[i]. Invariants: self.wf(); the agree
         fact auth@@[name] == r.value() (a fact from before the loop is not known inside it);
         and "name is not among names[0..i)" (R3).                                         R6 → R3
      3. After the loop return any u64, such as 0: the loop can only end by returning. Verus
         sees that: after the loop the agree fact is known again, wf's clause 3 puts name in
         names, and the invariant says it is in none of them (R3).                             R3
      Checkpoints (measured on the solution). Without the agree: "invariant not satisfied
      before loop" on `self.auth@@[name] == r.value()`, and "postcondition not satisfied" on
      `v == r.value()` at the final 0. Without that invariant:
      "postcondition not satisfied" on `v == r.value()` at `return self.vals[i]`. Without the
      "not among" invariant: "postcondition not satisfied" on `v == r.value()` at the final 0.
      Without self.wf(): "postcondition not satisfied" at `return self.vals[i]`, and
      "precondition not satisfied" on `self.vals[i]`. `let Tracked(a) = self.auth;`: E0507
      "cannot move out of `self.auth` which is behind a shared reference", and rustc's help
      `&self.auth` is E0507 again ("cannot move out of a shared reference"). `r.agree(self.auth@)`
      is E0308, and its help `&self.auth@` gives "expression has mode spec, expected mode proof":
      `@` is a spec copy, agree wants the tracked authority. agree outside proof { }: "cannot
      call function … with mode proof".
    */
// BEGIN SPEC
    fn lookup(&self, name: u64, Tracked(r): Tracked<&GhostPersistentPointsTo<u64, u64>>) -> (v: u64)
        requires
            self.wf(),
            r.id() == self.id(),
            r.key() == name,
        ensures
            v == r.value(),
// END SPEC
    {
        proof {
            r.agree(self.auth.borrow());
        }
        for i in 0..self.names.len()
            invariant
                self.wf(),
                self.auth@@[name] == r.value(),
                forall|j: int| 0 <= j < i ==> self.names[j] != name,
        {
            if self.names[i] == name {
                return self.vals[i];
            }
        }
        0
    }
}

/* SKELETON · register_and_share
  1. Call reg.register(name, val) and match on the result; on None return None.
  2. On Some(t), t is a Tracked<GhostPersistentPointsTo<u64, u64>> that you own. Copy the
     receipt inside it with t.borrow().duplicate() in a `let tracked` (R7; .borrow() lends the
     value inside a Tracked, as in R6), and return the pair (t, Tracked(copy)).               R7
  Checkpoints (measured on the solution). The stub's None: "postcondition not satisfied" on
  `r is None <==> old(reg).auth@@.contains_key(name)`. `Some(Tracked(t)) =>` as the match
  arm: E0532 "expected tuple struct or tuple variant, found struct `Tracked`" (a Tracked(..)
  pattern works in a let or a parameter, not in a match arm). Returning (t, t): E0382 "use of
  moved value: `t`" (a tracked value is never copied; duplicate makes a second one).
*/
// BEGIN SPEC
fn register_and_share(reg: &mut Registry, name: u64, val: u64) -> (r: Option<
    (Tracked<GhostPersistentPointsTo<u64, u64>>, Tracked<GhostPersistentPointsTo<u64, u64>>),
>)
    requires
        old(reg).wf(),
    ensures
        final(reg).wf(),
        final(reg).id() == old(reg).id(),
        r is None <==> old(reg).auth@@.contains_key(name),
        r is None ==> final(reg).auth@@ == old(reg).auth@@,
        r is Some ==> final(reg).auth@@ == old(reg).auth@@.insert(name, val),
        r matches Some(p) ==> p.0@.id() == old(reg).id() && p.0@@ == (name, val)
            && p.1@.id() == old(reg).id() && p.1@@ == (name, val),
// END SPEC
{
    match reg.register(name, val) {
        Some(t) => {
            let tracked u = t.borrow().duplicate();
            Some((t, Tracked(u)))
        },
        None => None,
    }
}

// Given: a client. The first claim on name 7 wins; a second claim is refused, and both receipts
// still read the first value. It verifies from the contracts above alone.
// BEGIN SPEC
fn first_claim_wins() {
    let mut reg = Registry::new();
    let shared = register_and_share(&mut reg, 7, 100);
    assert(shared is Some);
    if let Some((mine, theirs)) = shared {
        let again = reg.register(7, 200);
        assert(again is None);
        let a = reg.lookup(7, Tracked(mine.borrow()));
        let b = reg.lookup(7, Tracked(theirs.borrow()));
        assert(a == 100 && b == 100);
    }
}
// END SPEC

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. auth@@ is the truth and the Vecs mirror it; wf says so in both directions (R1). A receipt
    comes only from inserting into the authority and persisting (R4, R5), and it proves its
    binding to whoever holds the authority (R6), so lookup cannot miss (R3).
H2. wf: equal lengths; each names[i] is a key of auth@@ mapping to vals[i]; each key of
    auth@@ is among names. register: scan (R3), None on a match; else insert through
    self.auth.borrow_mut() (R4), push both, persist (R5); file-level broadcast use of
    group_seq_properties. lookup: agree first (R6), then the same scan, with the agree fact in
    the invariant. register_and_share: match, t.borrow().duplicate() (R7).
H3. wf:     &&& self.names.len() == self.vals.len()
            &&& forall|i: int| 0 <= i < self.names.len() ==> self.auth@@.contains_key(#[trigger] self.names[i])
                    && self.auth@@[self.names[i]] == self.vals[i]
            &&& forall|k: u64| #[trigger] self.auth@@.contains_key(k) ==> self.names@.contains(k)
    register: let tracked pt = self.auth.borrow_mut().insert(name, val);  …  Some(Tracked(pt.persist()))
    lookup:   proof { r.agree(self.auth.borrow()); }   invariant self.wf(), self.auth@@[name] == r.value(),
              forall|j: int| 0 <= j < i ==> self.names[j] != name
*/
