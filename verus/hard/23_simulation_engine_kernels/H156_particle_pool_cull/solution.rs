// H156 | Particle pool: age and cull by swap-remove without skipping | 45-90 min | Vec::swap_remove on parallel Vecs, index map kept in step with a move, liveness by slot check, loop whose index does not always advance, invariant by id over a done and a pending region, exact log of removed ids, contains witness after push, no_duplicates, milestones
// GOAL
//   A particle system (sparks, smoke, debris) updates many short-lived particles in every tick of
//   a simulation. A tick is one step of integer time. The particles are kept in dense arrays, with
//   no gaps, so that the update loop reads memory in order. With n = ids.len() particles, the
//   places 0..n-1 are all in use, and place i holds one particle:
//     ids[i]    its id, a number below MAX_ID = 1024 by which the rest of the engine knows it;
//     ttl[i]    its time to live: how many ticks it has left.
//   Places change, ids do not. slot[id] is the place of particle id if it is in the pool, and an old
//   value without meaning if it is not. So the test for "id is in the pool" is live(id): slot[id]
//   is a place in use, and that place holds id. val(id) is the ttl of a live particle.
//   wf() ("well formed"): the lengths fit, and slot[ids[i]] == i for every place i in use.
//   Implement age_and_cull(p), the pool's work in one tick. It changes the pool in place:
//     - a particle with a ttl of 0 or 1 dies. It leaves the pool, and its id goes into the result
//       dead, exactly once, so that the engine can hand the id out again;
//     - every other particle stays, with a ttl that is smaller by 1;
//     - wf() holds again.
//   A particle is removed by swap-remove: the last particle moves into the free place, and n
//   shrinks by 1. That costs O(1), but it changes the order, so the contract speaks about ids and
//   says nothing about places or about the order of dead. The classic bug is to go on to place i + 1
//   after a removal at place i: the particle that was just moved into place i is then skipped.
//   Example: ids = [7, 3, 9, 4], ttl = [1, 5, 1, 1].
//     Place 0: 7 dies, 4 moves in:   ids = [4, 3, 9], ttl = [1, 5, 1].
//     Place 0 again: 4 dies, 9 moves in; again: 9 dies, 3 moves in: ids = [3], ttl = [5].
//     Place 0 again: 3 stays and gets older: ttl = [4]. The result is dead = [7, 4, 9].
//     With the bug, 4 is never looked at in this tick. It stays in the pool with ttl 1.
//   Use one loop, and swap-remove for each removal. (Part of the task; the spec does not check it.)
//   The layout is that of the sparse set in H026, here with a value per member and removals while
//   the loop runs. The MILESTONE helpers are optional.
//
// GUIDE
//   Entries R1–R7 and worked combinations W1, W2, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The milestones and the function below have a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
const MAX_ID: usize = 1024;

struct Pool {
    ids: Vec<u32>,     // ids[i]: the id of the particle in place i
    ttl: Vec<u32>,     // ttl[i]: the ticks it has left
    slot: Vec<usize>,  // slot[id]: the place of particle id, if it is in the pool
}

impl Pool {
    spec fn wf(&self) -> bool {
        &&& self.slot.len() == MAX_ID
        &&& self.ids.len() == self.ttl.len()
        &&& self.ids.len() <= MAX_ID
        &&& forall|i: int| 0 <= i < self.ids.len() ==>
                (#[trigger] self.ids[i]) < MAX_ID && self.slot[self.ids[i] as int] == i
    }

    // Particle id is in the pool: its slot is a place in use, and that place holds id.
    spec fn live(&self, id: u32) -> bool {
        &&& id < MAX_ID
        &&& self.slot[id as int] < self.ids.len()
        &&& self.ids[self.slot[id as int] as int] == id
    }

    // The ticks that a live particle has left.
    spec fn val(&self, id: u32) -> u32 {
        self.ttl[self.slot[id as int] as int]
    }
}
// END SPEC

/* SKELETON · the milestones: remove_at, age_at, lemma_push_contains
  remove_at and age_at are the two things that can happen to place i. Their contracts speak about
  ids, as the contract of age_and_cull does, and also say what happens to the slots. The loop will
  know about the pool only what these contracts say.                                          R3
  remove_at:
    1. swap_remove at i on both parallel Vecs, ids and ttl.                                   R1
    2. One particle has moved. Repair its slot, unless i was the last place: then nothing has
       moved, and there may be no place i any more. The slot of the removed particle can keep its
       old value (why is that particle not live?).                                         R1 R2
    No assert is needed.
  age_at: one write to ttl. No assert is needed.
  lemma_push_contains: contains is an `exists` over indices, so each way for y to be in
    s.push(x) needs its index: an old index of s, or the new last one. Use
    `assert forall|y: u32| #[trigger] s.push(x).contains(y) <==> … by { … }`.              R4 W1
  Checkpoints.
  - remove_at without the slot repair: "postcondition not satisfied" on wf() (✘ on the slot of the
    particle in place i) and on the clause that says who is live.
  - The repair without its test on i: "precondition not satisfied" twice, on the read p.ids[i] and on
    the write to p.slot (after a removal of the last place there is no place i).
  - swap_remove on ids only: "postcondition not satisfied" on wf() (✘ on the two lengths) and on
    the clause about val. On ttl only: on wf() and on the clause about ids.len().
  - With Vec::remove (which closes the gap by moving every later entry down by one) instead of
    swap_remove, on both: "postcondition not satisfied" on wf() and on who is live.
  - lemma_push_contains without the step for y == x, or without the one for an old y: "assertion
    failed" on the assert forall.
  (Try a checkpoint on a copy of this file: tools/check-file <copy>.)
*/
// MILESTONE (optional: change or delete)
// Remove the particle in place i; the last particle moves into its place.
fn remove_at(p: &mut Pool, i: usize)
    requires
        old(p).wf(),
        i < old(p).ids.len(),
    ensures
        final(p).wf(),
        final(p).ids.len() == old(p).ids.len() - 1,
        forall|id: u32| final(p).live(id) <==> old(p).live(id) && id != old(p).ids[i as int],
        forall|id: u32| final(p).live(id) ==> final(p).val(id) == old(p).val(id),
        forall|id: u32| final(p).live(id) ==> final(p).slot[id as int]
            == if old(p).slot[id as int] == old(p).ids.len() - 1 { i } else { old(p).slot[id as int] },
{
    p.ids.swap_remove(i);
    p.ttl.swap_remove(i);
    // WHY the test: if i was the last place, nothing has moved and place i is gone.
    if i < p.ids.len() {
        let moved = p.ids[i];
        p.slot.set(moved as usize, i);
    }
}

// MILESTONE (optional: change or delete)
// Take one tick from the particle in place i.
fn age_at(p: &mut Pool, i: usize)
    requires
        old(p).wf(),
        i < old(p).ids.len(),
        old(p).ttl[i as int] >= 1,
    ensures
        final(p).wf(),
        final(p).ids.len() == old(p).ids.len(),
        final(p).slot@ == old(p).slot@,
        forall|id: u32| final(p).live(id) <==> old(p).live(id),
        forall|id: u32| final(p).live(id) ==> final(p).val(id)
            == if id == old(p).ids[i as int] { old(p).val(id) - 1 } else { old(p).val(id) as int },
{
    let t = p.ttl[i];
    p.ttl.set(i, t - 1);
}

// MILESTONE (optional: change or delete)
// After a push, the members are the old ones and x.
proof fn lemma_push_contains(s: Seq<u32>, x: u32)
    ensures
        forall|y: u32| #[trigger] s.push(x).contains(y) <==> s.contains(y) || y == x,
{
    assert forall|y: u32| #[trigger] s.push(x).contains(y) <==> s.contains(y) || y == x by {
        if s.contains(y) {
            let k = choose|k: int| 0 <= k < s.len() && s[k] == y;
            assert(s.push(x)[k] == y);
        }
        assert(s.push(x)[s.len() as int] == x);
    }
}

/* SKELETON · age_and_cull
  1. An empty Vec dead, i = 0, and a while loop over the places, up to the CURRENT p.ids.len().
     Each pass handles the particle in place i: it dies (remove_at, and its id goes into dead)
     or it gets older (age_at). Decide for each of the two whether i moves on.               R5
  2. decreases: a quantity that gets smaller in both cases.                                   R5
  3. Invariants. State them by id (forall|id: u32| … p.live(id) …), because that is how the
     contracts of the milestones speak; `old(p)` is the pool at the start of the function.
       p.wf()                          restated: the reads and the milestones need it
       ★ accounting                    where every particle of the start is now
       ★ what dead holds               the particles in it are gone, and rightly so
       dead has no duplicates          the postcondition, word for word                       R7
       ★ the done region               the live particles with a slot left of i               R6
       ★ the pending region            the live particles with a slot from i on               R6
     ★ = the creative part. Test each one at both ends. At i = 0 with dead empty it must hold
     without work. At i == p.ids.len() no slot is left in the pending region, and the rest must
     give the postconditions.
  4. In the pass where the particle dies, two steps for the push:
       before the push: dead does not hold this id yet (one assert)                           R7
       lemma_push_contains for this push, called while dead is still the old Vec              W1
     In the other case no assert is needed.
  5. After the loop nothing more is needed: return dead.
  Checkpoints.
  - With i = i + 1 also after a removal (the classic bug): "invariant not satisfied at end of loop
    body" on the done region: the particle just moved into place i would count as done. Also
    "decreases not satisfied at end of loop" (after a removal in the last place, i would pass the
    end). With `i <= p.ids.len()` as an extra invariant, the error on that invariant replaces the
    decreases error.
  - Without i = i + 1 after age_at: "invariant not satisfied at end of loop body" on the pending
    region, and "decreases not satisfied at end of loop".
  - With `decreases p.ids.len()`: "decreases not satisfied at end of loop".
  - Dying test == 1 instead of <= 1: "precondition not satisfied" on the age_at call (a ttl of 0).
    With == 0: "invariant not satisfied at end of loop body" on the done region.
  - Without the assert before the push: "invariant not satisfied at end of loop body" on the
    invariant that dead has no duplicates. Without the lemma call, or with the call after the push:
    the same message on the accounting.
  - Without the accounting, or with only one direction of its <==>: "postcondition not satisfied" on
    the clause that says who is live and on the one that says what dead holds.
  - Without "gone" in what dead holds: "assertion failed" on the assert before the push. Without
    "rightly so" (its ttl at the start): "postcondition not satisfied" on the same two clauses as
    for the accounting.
  - Without the done region: "postcondition not satisfied" on who is live and on val. Without the
    pending region: "invariant not satisfied at end of loop body" on what dead holds and on the
    done region.
  - With both regions stated by place (forall|k: int| …, comparing p.ttl[k] with the ttl that the
    particle p.ids[k] had at the start, and nothing else): "invariant not satisfied at end of loop
    body" on both. The contracts speak about ids, and the verifier does not translate. (Depending on
    the trigger of your forall, "postcondition not satisfied" on who is live and on what dead holds
    can come on top. If the regions also say that p.ids[k] was live at the start, it still fails, but
    which of these errors you see varies.)
  (Try a checkpoint on a copy of this file: tools/check-file <copy>.)
  Not a checkpoint: a direct write to p.ttl in the loop instead of the age_at call. It is right too,
  but it may verify or fail, depending on how you write the invariants and even on how you prove
  lemma_push_contains. The verifier then has to find the effect of the write on every id by itself.
  If it fails on one of the two regions, call age_at: its contract states that effect.
*/
// BEGIN SPEC
fn age_and_cull(p: &mut Pool) -> (dead: Vec<u32>)
    requires
        old(p).wf(),
    ensures
        final(p).wf(),
        forall|id: u32| final(p).live(id) <==> old(p).live(id) && old(p).val(id) > 1,
        forall|id: u32| final(p).live(id) ==> final(p).val(id) == old(p).val(id) - 1,
        dead@.no_duplicates(),
        forall|id: u32| dead@.contains(id) <==> old(p).live(id) && old(p).val(id) <= 1,
// END SPEC
{
    let mut dead: Vec<u32> = Vec::new();
    let mut i: usize = 0;
    while i < p.ids.len()
        invariant
            p.wf(),
            forall|id: u32| old(p).live(id) <==> p.live(id) || dead@.contains(id),
            forall|id: u32| dead@.contains(id) ==> !p.live(id) && old(p).val(id) <= 1,
            dead@.no_duplicates(),
            forall|id: u32| p.live(id) && p.slot[id as int] < i ==>
                old(p).val(id) > 1 && p.val(id) == old(p).val(id) - 1,
            forall|id: u32| p.live(id) && p.slot[id as int] >= i ==> p.val(id) == old(p).val(id),
        decreases p.ids.len() - i,
    {
        if p.ttl[i] <= 1 {
            let id = p.ids[i];
            assert(!dead@.contains(id));
            proof { lemma_push_contains(dead@, id); }
            remove_at(p, i);
            dead.push(id);
            // WHY no i + 1 here: place i now holds another particle, not looked at yet.
        } else {
            age_at(p, i);
            i = i + 1;
        }
    }
    dead
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. remove_at: after the two swap_removes, the particle now in place i (if there is one) is the only
    one whose slot is wrong (R1, R2). age_and_cull: i moves on only when the particle in place i
    stays; in the other case the pool gets shorter (R5). A particle of the start is in one of three
    states: in dead, live and already older (slot < i), or live and untouched (slot >= i) (R6).
H2. The five ideas of the invariant next to wf(): (1) an id was live at the start exactly when it is
    live now or in dead; (2) an id in dead is not live now, and had a ttl of at most 1 at the start;
    (3) no duplicates in dead; (4) live with slot < i: its ttl at the start was above 1, and is now
    smaller by 1; (5) live with slot >= i: its ttl is the one from the start. The measure is
    p.ids.len() - i. Before the push, say that dead does not contain the id (R7): it is still live,
    so (2) excludes it. Then call lemma_push_contains(dead@, id) (W1).
H3. invariant p.wf(),
        forall|id: u32| old(p).live(id) <==> p.live(id) || dead@.contains(id),
        forall|id: u32| dead@.contains(id) ==> !p.live(id) && old(p).val(id) <= 1,
        dead@.no_duplicates(),
        forall|id: u32| p.live(id) && p.slot[id as int] < i ==>
            old(p).val(id) > 1 && p.val(id) == old(p).val(id) - 1,
        forall|id: u32| p.live(id) && p.slot[id as int] >= i ==> p.val(id) == old(p).val(id),
    decreases p.ids.len() - i,
    dying pass: let id = p.ids[i]; assert(!dead@.contains(id)); proof { lemma_push_contains(dead@, id); }
        remove_at(p, i); dead.push(id);    (i stays)
    remove_at's repair: if i < p.ids.len() { let moved = p.ids[i]; p.slot.set(moved as usize, i); }
    lemma_push_contains: s.push(x)[k] == y for y's old index k, and s.push(x)[s.len() as int] == x.
*/
