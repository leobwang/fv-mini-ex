// E097 | Move a permission between keys | 2-3 min | module-private tracked token, Map::tracked_remove, Map::tracked_insert, tracked Option result, *final(m)
// GOAL
//   pages::Perm is the permission for one physical page frame. It is tracked: proofs can move it
//   but never copy it. Its field is private to mod pages, which exports no constructor, so no code
//   outside the module can make a Perm. m is a tracked map from virtual page numbers to
//   permissions, behind &mut: old(m) is the map on entry, *final(m) the whole map on return.
//   rekey moves the permission at key `from` to the different key `to`. If `to` already held a
//   permission, rekey hands that one back as evicted == Some(it) instead of dropping it; otherwise
//   evicted is None.
//
// GUIDE
//   Entries R1–R2 and W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The lemma below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · rekey
  1. Take the permission at `from` out of m into a `let tracked` binding.                       R1
  2. Start the result as a tracked Option holding None. If m has key `to`, take that permission
     out too and store it in the result as Some(..): a conditional take (R2). The branch is
     needed: tracked_remove requires the key to be present.                                     R2
  3. Put the permission from step 1 into m at `to`, then return the result (W1 has this shape).  R1
  Checkpoints (measured on the solution). Without step 2: "postcondition not satisfied" on
  `old(m).contains_key(to) ==> evicted == Some(old(m)[to])` only. The map clause still holds:
  tracked_insert overwrites, and the old permission at `to` is dropped without any error. Step 2
  without the `if`: "precondition not satisfied" at that tracked_remove, and "postcondition not
  satisfied" on `!old(m).contains_key(to) ==> evicted is None`. Without the tracked_insert: it
  still compiles (p is dropped), and "postcondition not satisfied" on the `*final(m) == …` clause.
*/
// BEGIN SPEC
pub mod pages {
    use vstd::prelude::*;

    pub tracked struct Perm {
        ghost frame: nat,
    }

    impl Perm {
        pub closed spec fn frame(self) -> nat {
            self.frame
        }
    }
}

proof fn rekey(tracked m: &mut Map<nat, pages::Perm>, from: nat, to: nat) -> (tracked evicted: Option<pages::Perm>)
    requires
        old(m).contains_key(from),
        from != to,
    ensures
        *final(m) == old(m).remove(from).insert(to, old(m)[from]),
        old(m).contains_key(to) ==> evicted == Some(old(m)[to]),
        !old(m).contains_key(to) ==> evicted is None,
// END SPEC
{
    let tracked p = m.tracked_remove(from);
    let tracked mut evicted: Option<pages::Perm> = None;
    if m.contains_key(to) {
        evicted = Some(m.tracked_remove(to));
    }
    m.tracked_insert(to, p);
    evicted
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. You cannot make a Perm, so every permission in the result must come out of m with
    tracked_remove (R1). Count them: the one at `from`, and the one at `to` if there is one.
H2. Remove `from` first. Then a conditional take at `to` into a tracked Option (R2), then
    tracked_insert at `to` (R1). W1 is the same take-then-insert at one key.
H3. The conditional take, between removing `from` and inserting at `to`:
      let tracked mut evicted: Option<pages::Perm> = None;
      if m.contains_key(to) { evicted = Some(m.tracked_remove(to)); }
*/
