// E099 | A points-to agrees with its authority | 1-2 min | vstd::resource::map GhostMapAuth and GhostPointsTo, agree, Loc ids
// GOAL
//   A ghost map resource has two kinds of tracked (proof-only, uncopyable) pieces. The authority
//   auth: GhostMapAuth<u64, u64> holds the whole map, auth@ (a Map<u64, u64>). A points-to
//   pt: GhostPointsTo<u64, u64> owns one entry of a map: the key pt.key() with the value
//   pt.value(). auth.id() and pt.id() (a Loc) name the map each piece belongs to. Prove that a
//   points-to of auth's map is in auth@: its key is present and holds its value.
//
// GUIDE
//   Entries R1–R2 and W1: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use vstd::resource::map::{GhostMapAuth, GhostPointsTo};

verus! {

/* SKELETON · read_through
  1. One call: ask the points-to to agree with the authority (R1). Its only `requires` is the id
     equality (R2), which is this function's `requires`.
  Checkpoint (measured on the solution). The empty body: "postcondition not satisfied" on both
  clauses; the tree marks `old(auth).view().dom().to_iset().contains(old(pt).key()) ✘`.
*/
// BEGIN SPEC
proof fn read_through(tracked auth: &GhostMapAuth<u64, u64>, tracked pt: &GhostPointsTo<u64, u64>)
    requires
        pt.id() == auth.id(),
    ensures
        auth@.contains_key(pt.key()),
        auth@[pt.key()] == pt.value(),
// END SPEC
{
    pt.agree(auth);
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Nothing links pt to auth@ until you ask for it: look for a proof fn of GhostPointsTo that
    takes the authority (R1).
H2. That lemma's `requires` is the id equality you are given (R2), and its `ensures` are exactly
    the two clauses here. W1 uses it the same way.
H3. pt.agree(auth);
*/
