/* Guide for H145 (IOMMU domains: map, unmap, isolation).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). Other probes are broken alternatives that show
    an error on purpose.
  - When a postcondition or overflow check fails, the ✔/✘ tree under the error (--expand-errors)
    shows which part the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/hard/21_kernel_services/H145_iommu_domain_isolation/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H145` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a car park: levels stand for
devices, bays for IOVA pages, a parked car's plate for a frame, tickets for owned frames).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, u32/u64, Vec and v@,
spec fn, proof fn), and M037's push loops.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A car park with 2 levels of 4 bays. bays[l][b] is Some(car) when the car with plate `car` is
// parked in bay b of level l, and None when the bay is empty. tickets lists the plates of the
// cars that bought a ticket.
pub struct Lot {
    pub bays: Vec<Vec<Option<u32>>>,
    pub tickets: Vec<u32>,
}

impl Lot {
    pub open spec fn at(&self, l: int, b: int) -> Option<u32> {
        self.bays@[l]@[b]
    }

    pub open spec fn sized(&self) -> bool {
        &&& self.bays@.len() == 2
        &&& forall|l: int| 0 <= l < 2 ==> (#[trigger] self.bays@[l])@.len() == 4
    }

    // car is parked in some bay
    pub open spec fn parked(&self, car: u32) -> bool {
        exists|l: int, b: int| 0 <= l < 2 && 0 <= b < 4 && #[trigger] self.at(l, b) == Some(car)
    }

    // every ticket's car is parked
    pub open spec fn valid(&self) -> bool {
        &&& self.sized()
        &&& forall|t: int| 0 <= t < self.tickets.len() ==> self.parked(#[trigger] self.tickets@[t])
    }

    // ==== Part R ==============================================================================

    // R1 · `v[i][j]` and `v[i].set(j, x)` on a Vec<Vec<T>> change the CONTEXT. A read needs both
    // indexes in range (i < v.len() and j < v[i].len()). After the set, row i's view is the old
    // one updated at j, every other row is unchanged, and so is every length.
    fn r1_park(&mut self, l: usize, b: usize, car: u32)
        requires
            old(self).sized(),
            l < 2,
            b < 4,
        ensures
            final(self).sized(),
            final(self).at(l as int, b as int) == Some(car),
            forall|k: int, j: int| 0 <= k < 2 && 0 <= j < 4 && !(k == l && j == b)
                ==> #[trigger] final(self).at(k, j) == old(self).at(k, j),
    {
        // ? let e = self.bays[l][4];
        self.bays[l].set(b, Some(car));  // ◀ R1
    }

    // R2 · a goal `exists|x| P(x)` (here parked(car), an exists over bays) is proved only when a
    // term that matches its trigger, at a witness w with P(w), is already in the CONTEXT. The
    // verifier does not search. `assert(P(w));` supplies the term.
    proof fn r2_witness(lot: Lot, l: int, b: int, car: u32)
        requires
            lot.sized(),
            0 <= l < 2,
            0 <= b < 4,
            lot.bays@[l]@[b] == Some(car),
        ensures
            lot.parked(car),
    {
        assert(lot.at(l, b) == Some(car));  // ◀ R2
    }

    // R3 · `assert forall|x| R(x) implies Q(x) by { … }` with `let w = choose|w| P(w);` inside
    // changes the CONTEXT: it proves Q(x) for an arbitrary x, then the forall is known. When Q is
    // an exists that held BEFORE an update, choose names the old witness, and one assert says
    // the update left it alone, which is R2's witness for the new state.
    proof fn r3_keep(pre: Lot, post: Lot, l: int, b: int)
        requires
            pre.valid(),
            post.sized(),
            post.tickets@ == pre.tickets@,
            0 <= l < 2,
            0 <= b < 4,
            pre.at(l, b) is None,
            forall|k: int, j: int| 0 <= k < 2 && 0 <= j < 4 && !(k == l && j == b)
                ==> #[trigger] post.at(k, j) == pre.at(k, j),
        ensures
            post.valid(),
    {
        assert forall|t: int| 0 <= t < post.tickets.len() implies post.parked(#[trigger] post.tickets@[t]) by {
            let (k, j) = choose|k: int, j: int| 0 <= k < 2 && 0 <= j < 4 && #[trigger] pre.at(k, j) == Some(pre.tickets@[t]);
            // ? assert(pre.at(k, j) == Some(pre.tickets@[t]));
            assert(post.at(k, j) == pre.at(k, j));  // ◀ R3
        }
    }

    // R4 · `let ghost pre = *self;` before a change and `proof { Lot::lemma(pre, *self, …); }`
    // after it change the CONTEXT: the two-state lemma's `ensures` about its `post` becomes known
    // about the current *self. The lemma's `requires` are goals at the call, proved from the
    // writes in between.
    fn r4_staff_car(&mut self, l: usize, b: usize, car: u32)
        requires
            old(self).valid(),
            l < 2,
            b < 4,
            old(self).at(l as int, b as int) is None,
        ensures
            final(self).valid(),
    {
        let ghost pre = *self;
        self.bays[l].set(b, Some(car));
        proof {
            Lot::r3_keep(pre, *self, l as int, b as int);  // ◀ R4
        }
    }

    // R5 · an "at most one" fact, a forall over two positions, changes the CONTEXT: two bays that
    // hold the same car are the same bay. It is what lets you conclude, after emptying one bay,
    // that the car is parked NOWHERE: without it another bay might still hold it.
    proof fn r5_unique(pre: Lot, post: Lot, l: int, b: int, car: u32)
        requires
            pre.sized(),
            post.sized(),
            0 <= l < 2,
            0 <= b < 4,
            pre.at(l, b) == Some(car),
            forall|l1: int, b1: int, l2: int, b2: int| 0 <= l1 < 2 && 0 <= b1 < 4 && 0 <= l2 < 2 && 0 <= b2 < 4 && #[trigger] pre.at(l1, b1) == Some(car) && #[trigger] pre.at(l2, b2) == Some(car) ==> l1 == l2 && b1 == b2,  // ◀ R5
            post.at(l, b) is None,
            forall|k: int, j: int| 0 <= k < 2 && 0 <= j < 4 && !(k == l && j == b)
                ==> #[trigger] post.at(k, j) == pre.at(k, j),
        ensures
            !post.parked(car),
    {
    }

    // R6 · a loop around a `&mut self` call changes the GOAL LIST: the call's `requires` is a
    // goal on every pass, so the struct predicate it needs is a loop invariant, and so is every
    // frame fact about old(self) that the `ensures` will need (loop isolation: nothing about
    // self before the loop is known inside it otherwise).
    fn r6_clear_level(&mut self, l: usize)
        requires
            old(self).sized(),
            l < 2,
        ensures
            final(self).sized(),
            forall|j: int| 0 <= j < 4 ==> #[trigger] final(self).at(l as int, j) is None,
            forall|k: int, j: int| 0 <= k < 2 && k != l && 0 <= j < 4 ==> #[trigger] final(self).at(k, j) == old(self).at(k, j),
    {
        for b in 0..4
            invariant
                self.sized(),  // ◀ R6
                l < 2,
                forall|j: int| 0 <= j < b ==> #[trigger] self.at(l as int, j) is None,
                forall|k: int, j: int| 0 <= k < 2 && k != l && 0 <= j < 4 ==> #[trigger] self.at(k, j) == old(self).at(k, j),  // ◀ R6
        {
            self.leave(l, b);
        }
    }

    // (used by R6) the car in bay b of level l leaves.
    fn leave(&mut self, l: usize, b: usize)
        requires
            old(self).sized(),
            l < 2,
            b < 4,
        ensures
            final(self).sized(),
            final(self).at(l as int, b as int) is None,
            forall|k: int, j: int| 0 <= k < 2 && 0 <= j < 4 && !(k == l && j == b)
                ==> #[trigger] final(self).at(k, j) == old(self).at(k, j),
    {
        self.bays[l].set(b, None);
    }

    // ==== Part W ==============================================================================

    // W1 · R2 + R3: a ticketed car parks in an empty bay. Every ticket's car must still be
    // parked: split on whether ticket t is the new one (R2: its bay is the witness) or an old
    // one (R3: choose its old bay; the update did not touch it).
    proof fn w1_park(pre: Lot, post: Lot, l: int, b: int, car: u32)
        requires
            pre.valid(),
            post.sized(),
            post.tickets@ == pre.tickets@.push(car),
            0 <= l < 2,
            0 <= b < 4,
            pre.at(l, b) is None,
            forall|k: int, j: int| 0 <= k < 2 && 0 <= j < 4
                ==> #[trigger] post.at(k, j) == if k == l && j == b { Some(car) } else { pre.at(k, j) },
        ensures
            post.valid(),
    {
        assert forall|t: int| 0 <= t < post.tickets.len() implies post.parked(#[trigger] post.tickets@[t]) by {
            if t == pre.tickets.len() {
                assert(post.at(l, b) == Some(car));  // ◀ W1
            } else {
                let (k, j) = choose|k: int, j: int| 0 <= k < 2 && 0 <= j < 4 && #[trigger] pre.at(k, j) == Some(pre.tickets@[t]);
                assert(post.at(k, j) == pre.at(k, j));  // ◀ W1
            }
        }
    }
}

} // verus!
