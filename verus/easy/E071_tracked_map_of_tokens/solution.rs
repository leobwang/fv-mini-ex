// E071 | Tracked map of tokens | 2-3 min | tracked, let tracked, Map::tracked_remove, Map::tracked_insert
// GOAL
//   Tok is a tracked token: it exists only in proofs and cannot be copied. Its field is private to
//   the module `token`, so your proof cannot make a new Tok either, only move one. m is a tracked map from
//   int keys to tokens (behind &mut: old(m) is m on entry, final(m) is m on return). Move the
//   token stored at key `from` to the unused key `to`: afterwards the keys are the old keys minus
//   `from` plus `to`, the token at `to` is the one that was at `from`, and every other key keeps
//   its token. A tracked map changes only through its tracked_* methods.
//
// GUIDE
//   Entry R1 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The lemma below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · move_token
  1. Take the token at `from` out of m with tracked_remove, and bind it with `let tracked` (a
     plain `let` would make it a ghost value, which cannot go back into the map).               R1
  2. Put that token into m at `to` with tracked_insert.                                        R1
  Nothing else: the third `ensures` (every other key unchanged) follows from the Map facts.
  Checkpoints. Without step 2: "postcondition not satisfied" on the domain clause and on
  final(m)[to] == old(m)[from]. Steps 1 and 2 nested into one call: the borrow error "cannot
  borrow ... as mutable more than once at a time".
*/
// BEGIN SPEC
pub mod token {
    use vstd::prelude::*;

    pub tracked struct Tok {
        ghost id: int,
    }

    impl Tok {
        pub closed spec fn id(self) -> int {
            self.id
        }
    }
}

use token::Tok;

proof fn move_token(tracked m: &mut Map<int, Tok>, from: int, to: int)
    requires
        old(m).dom().contains(from),
        !old(m).dom().contains(to),
    ensures
        final(m).dom() == old(m).dom().remove(from).insert(to),
        final(m)[to] == old(m)[from],
        forall|k: int| k != from && k != to && old(m).dom().contains(k) ==> #[trigger] final(m)[k] == old(m)[k],
// END SPEC
{
    let tracked t = m.tracked_remove(from);
    m.tracked_insert(to, t);
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. A tracked map cannot be assigned a spec value such as m.remove(from).insert(to, ..): change it
    with its tracked_* methods (R1).
H2. Two calls: tracked_remove at `from` hands you the token, tracked_insert at `to` takes it back.
    They cannot be nested (both borrow m mutably), so bind the token in between (R1; W1 does the
    same twice).
H3. let tracked t = m.tracked_remove(from);  then insert t at `to`.
*/
