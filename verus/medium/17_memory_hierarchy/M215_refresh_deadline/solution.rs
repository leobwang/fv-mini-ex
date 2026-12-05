// M215 | Round-robin refresh meets tREFW | 10-15 min | Ghost<Seq<int>> field, Seq::new and Seq::update, struct well_formed with &mut self, modular round-robin re-indexing, explicit #[trigger] on a spec fn, assert forall, witness choice, deadline bound
// GOAL
//   A DRAM cell leaks its charge, so every row must be refreshed at least once per refresh
//   window. A scaled-down JEDEC-style model (real DDR4: 8192 REFs per tREFW = 64 ms, tREFI =
//   7.8 us): the rows are split into 8 refresh bins (0..7); one REF command refreshes one bin;
//   consecutive REFs are at most tREFI = 64 cycles apart; the window is tREFW = 8 * tREFI = 512
//   cycles; no postponed or pulled-in refreshes. Time is a u64 cycle
//   count. The controller refreshes the bins round-robin: ptr is the next bin to refresh,
//   last_ref is the cycle of the most recent REF, and the ghost field last (proof-only) holds,
//   for each bin b, the cycle last[b] at which b was last refreshed. bin_after(p, k) = (p + k) % 8
//   is the bin k places after bin p in refresh order. The frozen well_formed is the invariant:
//   ptr < 8, last has 8 entries, and the bin k places after ptr (k < 8) was refreshed no earlier
//   than last_ref - (7 - k) * tREFI. Its forall is used only at a term bin_after(ptr, k) (the
//   #[trigger]).
//   1. new(now): every bin counts as refreshed at cycle now; ptr == 0 and last_ref == now.
//   2. refresh(now), for last_ref <= now <= last_ref + tREFI: refresh bin ptr at now, advance ptr
//      to (ptr + 1) % 8, set last_ref = now, and keep well_formed.
//   3. fresh(now), for last_ref <= now <= last_ref + tREFI: every bin was refreshed within the
//      window, now - last[b] <= tREFW. A safety bound: no "eventually refreshed" is stated.
//
// GUIDE
//   Entries R1–R6 and worked combination W1: one per construct, each an experiment (toggle its
//   step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
pub open spec fn bin_after(p: int, k: int) -> int {
    (p + k) % 8
}

pub struct Refresher {
    pub ptr: usize,
    pub last_ref: u64,
    pub last: Ghost<Seq<int>>,
}

impl Refresher {
    pub open spec fn well_formed(&self) -> bool {
        &&& self.ptr < 8
        &&& self.last@.len() == 8
        &&& forall|k: int|
            0 <= k < 8 ==> self.last@[#[trigger] bin_after(self.ptr as int, k)] >= self.last_ref - (7 - k) * 64
    }
}
// END SPEC

impl Refresher {
    /* SKELETON · new
      1. Return a struct literal. The ghost field is Ghost(s) for a spec value s: a Seq of 8
         entries, each now, built with Seq::new and a closure over the index.               R1
         well_formed then needs nothing: bin_after(0, k) is k, and now >= now - (7 - k) * 64.
      Checkpoints (try them on a copy, with tools/check-file <copy>.rs). With Seq::empty()
      as the ghost value: "postcondition not satisfied" on r.well_formed() (✘ the length 8)
      and on the forall clause. With entries 0 instead of now: the same two clauses, now
      with ✘ on well_formed's forall (0 >= now - (7 - k) * 64 is false for a large now).
    */
// BEGIN SPEC
    fn new(now: u64) -> (r: Self)
        ensures
            r.well_formed(),
            r.ptr == 0,
            r.last_ref == now,
            forall|b: int| 0 <= b < 8 ==> r.last@[b] == now,
// END SPEC
    {
        Refresher { ptr: 0, last_ref: now, last: Ghost(Seq::new(8, |b: int| now as int)) }
    }

    /* SKELETON · refresh
      1. Refresh bin ptr in ghost code, while self.ptr still names it: the ghost field
         becomes the old Seq with entry ptr updated to now.                                  R2
      2. Advance ptr to (ptr + 1) % 8 (no overflow: well_formed gives ptr < 8) and set
         last_ref = now.                                                                     R3
      3. well_formed's forall is now about the NEW ptr. Prove it for an arbitrary k with
         assert forall|k: int| 0 <= k < 8 implies … by { … } (its body: the forall's body
         with self, the current state).                                                      R5
         Below, p is old(self).ptr, the old pointer. Two kinds of k:
           the last place   the bin there is p, the bin just refreshed at now: step 1
                            already gives it; nothing to add.
           the others       the bin k places after the new ptr is also some number of places
                            after p. Work out which place (W1 does the same with the pointer
                            moving BACK), and write it as one equation between two bin_after
                            terms, new ptr on the left, old ptr on the right.               R3
                            The old forall fires only on a term bin_after(old(self).ptr as int,
                            _): asserting that equation puts it in place. That instance is a
                            bound against the old last_ref; old last_ref >= now - 64 turns it
                            into the bound needed against now. One assert covers every k (at
                            the last place it is true and harmless).                         R4
      Checkpoints. Without step 3's inner assert: "assertion failed" on the implies part of
      the assert forall. Without the whole assert forall: "postcondition not satisfied" on
      final(self).well_formed(), ✘ the forall. With step 2 before step 1 (ptr advanced
      first, so the wrong bin is refreshed): "postcondition not satisfied" on the clause
      final(self).last@ == … and "assertion failed" on the implies part. Without step 1:
      the same two errors.
    */
// BEGIN SPEC
    fn refresh(&mut self, now: u64)
        requires
            old(self).well_formed(),
            old(self).last_ref <= now <= old(self).last_ref + 64,
        ensures
            final(self).well_formed(),
            final(self).last@ == old(self).last@.update(old(self).ptr as int, now as int),
            final(self).ptr == (old(self).ptr + 1) % 8,
            final(self).last_ref == now,
// END SPEC
    {
        // WHY: update the ghost entry first, while self.ptr still names the bin being refreshed.
        self.last = Ghost(self.last@.update(self.ptr as int, now as int));
        self.ptr = (self.ptr + 1) % 8;
        self.last_ref = now;
        assert forall|k: int| 0 <= k < 8 implies
            self.last@[bin_after(self.ptr as int, k)] >= self.last_ref - (7 - k) * 64 by {
            // WHY: the old forall fires only on a term bin_after(old(self).ptr as int, _).
            assert(bin_after(self.ptr as int, k) == bin_after(old(self).ptr as int, k + 1));
        }
    }

    /* SKELETON · fresh
      1. The ensures is a forall over bins b: prove it with assert forall|b: int| 0 <= b < 8
         implies … by { … }.                                                                 R5
      2. Inside, b is some bin. Find its place in the refresh order: solve
         bin_after(ptr, k) == b for k, with a formula that lands in 0..7 for EVERY b, also
         when b < ptr (R6 solves the same kind of equation for another target). Name it with
         a let.                                                                              R6
      3. well_formed's forall fires only on the term bin_after(self.ptr as int, k): assert
         that it equals b (R3 proves the equation). The instance bounds last[b] against
         last_ref; k <= 7 and now <= last_ref + 64 give the 512 by themselves.               R4
      Checkpoints. Without step 3: "assertion failed" on the implies part of the assert
      forall. With a k that is negative for some b (outside the forall's 0 <= k < 8): the
      same error.
    */
// BEGIN SPEC
    proof fn fresh(&self, now: u64)
        requires
            self.well_formed(),
            self.last_ref <= now <= self.last_ref + 64,
        ensures
            forall|b: int| 0 <= b < 8 ==> now - self.last@[b] <= 512,
// END SPEC
    {
        assert forall|b: int| 0 <= b < 8 implies now - self.last@[b] <= 512 by {
            // WHY: the + 8 keeps k in 0..7 when b < ptr, inside the forall's range.
            let k = (b + 8 - self.ptr) % 8;
            assert(bin_after(self.ptr as int, k) == b);
        }
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. new is one struct literal with a Seq::new ghost value (R1). refresh is three field
    assignments, the ghost one first (R2), then one assert forall (R5) with one assert inside
    (R3, R4), shaped like W1 mirrored. fresh is one assert forall (R5) with a let and one assert
    inside (R6, R4).
H2. The well_formed forall is used only at bin_after(<that state's ptr>, <some k>). In refresh
    the needed fact is the OLD state's forall at k + 1 (the pointer moved forward by one, so
    every place shifts by one); in fresh it is the forall at the k with bin_after(ptr, k) == b,
    which is b - ptr, plus 8 when that is negative. Asserting an equation between two bin_after terms puts the term in
    place, and the verifier proves such an equation by itself (literal modulus 8).
H3. new:     Refresher { ptr: 0, last_ref: now, last: Ghost(Seq::new(8, |b: int| now as int)) }
    refresh: self.last = Ghost(self.last@.update(self.ptr as int, now as int));
             self.ptr = (self.ptr + 1) % 8;  self.last_ref = now;
             assert forall|k: int| 0 <= k < 8 implies
                 self.last@[bin_after(self.ptr as int, k)] >= self.last_ref - (7 - k) * 64 by {
                 assert(bin_after(self.ptr as int, k) == bin_after(old(self).ptr as int, k + 1));
             }
    fresh:   assert forall|b: int| 0 <= b < 8 implies now - self.last@[b] <= 512 by {
                 let k = (b + 8 - self.ptr) % 8;
                 assert(bin_after(self.ptr as int, k) == b);
             }
*/
