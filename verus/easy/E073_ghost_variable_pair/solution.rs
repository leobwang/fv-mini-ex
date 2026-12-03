// E073 | Ghost variable pair | 2-3 min | GhostVarAuth/GhostVar, agree, update
// GOAL
//   A ghost variable is split into two tracked halves with the same id: an authority auth
//   (GhostVarAuth<int>) and a fragment frag (GhostVar<int>); auth@ and frag@ are their values.
//   Prove peek (frag@ > 0 gives auth@ > 0) and bump (add one to the shared value: each half ends
//   one above where the OTHER half started), with vstd's agree and update.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each lemma below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use vstd::resource::ghost_var::{GhostVar, GhostVarAuth};

verus! {

/* SKELETON · peek
  1. The two halves have the same id (the requires), so one call tells the verifier that
     their values are equal. Both are borrowed read-only: no update here.                      R2
  Checkpoints. Without the step: "postcondition not satisfied" on the ensures.
*/
// BEGIN SPEC
proof fn peek(tracked auth: &GhostVarAuth<int>, tracked frag: &GhostVar<int>)
    requires
        auth.id() == frag.id(),
        frag@ > 0,
    ensures
        auth@ > 0,
// END SPEC
{
    auth.agree(frag);
}

/* SKELETON · bump
  1. One call writes a new value into both halves at once and keeps their ids. Choose the
     new value from the fragment's current value.                                              R3
  2. The clause "frag ends one above where auth started" mixes the two halves. Read R3's
     ensures: the update itself tells you what auth and frag held before it.                  R3
  Checkpoints. Without the step: "postcondition not satisfied" on the two value clauses (the
  id clauses hold anyway: nothing changed). With the new value frag@ + 2: the same two errors.
*/
// BEGIN SPEC
proof fn bump(tracked auth: &mut GhostVarAuth<int>, tracked frag: &mut GhostVar<int>)
    requires
        old(auth).id() == old(frag).id(),
    ensures
        final(auth).id() == old(auth).id(),
        final(frag).id() == old(frag).id(),
        final(auth)@ == old(frag)@ + 1,
        final(frag)@ == old(auth)@ + 1,
// END SPEC
{
    // WHY: update's ensures include old(auth)@ == old(frag)@, so no agree is needed first.
    auth.update(frag, frag@ + 1);
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The halves are tied only by their id (R1). agree reads (R2); update writes (R3).
H2. peek: auth.agree(frag) puts auth@ == frag@ in the context (R2). bump: auth.update(frag, v)
    sets both values to v (R3); its ensures also say the old values were equal, so the cross
    clause needs no separate agree.
H3. peek: auth.agree(frag);   bump: auth.update(frag, frag@ + 1);
*/
