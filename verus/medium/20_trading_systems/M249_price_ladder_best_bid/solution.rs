// M249 | Price ladder with a cached best bid | 10-15 min | &mut self with a frozen wf, Vec::set, Option<usize> cache, downward while scan, decreases, loop isolation
// GOAL
//   A price ladder is the bid side of one order book as a fixed array of 16 price levels, as in
//   array-based books of low-latency trading systems. Level k is the price base + k ticks (a tick
//   is the minimum price step; base is not stored), and qty[k] is the total size, in shares,
//   resting at that price (0 = empty). The best bid is the highest nonempty level. The ladder
//   caches it in best, so a quote reads it without a scan. wf, the ladder's invariant, is frozen
//   (given inside BEGIN/END SPEC; you may not change it):
//     qty has 16 entries, and
//     best == Some(i)   i < 16, qty[i] > 0, and every level above i is empty;
//     best == None      every level is empty.
//   update(level, new_qty) sets qty[level] to new_qty (no other level changes) and keeps wf. wf
//   allows only one best for each qty, so these two clauses pin the new state. By case:
//     new_qty > 0, no best or level above it    best moves up to level
//     new_qty > 0, level at or below best       best stays
//     new_qty == 0, level is not best           best stays
//     new_qty == 0, level is best               best moves down to the highest nonempty level
//                                               below level, or None when there is none
//   Only the last case reads any level: it scans down from level. The verifier checks the new
//   state, not the cost, so a rescan of the whole ladder from the top on every update also passes;
//   it defeats the cache (up to 16 reads per update), so it is not the exercise.
//
// GUIDE
//   Entries R1–R4 and a worked combination W1: one per construct, each an experiment (toggle its
//   step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · update  (the cache-respecting version: a full rescan on every update also verifies)
  1. Write the new size into its level: self.qty.set(level, new_qty). Every case below
     starts from it, and it alone pins the qty clause.                                        R1
  2. new_qty > 0: the level is nonempty now. If there is no best, or level is above it, the
     best moves up: assign self.best. Otherwise leave best alone: a field you do not assign
     keeps its old value.                                                                     R2
  3. new_qty == 0 and level is not the best: nothing more; best keeps its old value.          R1
  4. new_qty == 0 and level is the best: rescan DOWNWARD for the highest nonempty level below
     it. A while loop with an index i that starts at level and stops at 0; the guard tests
     i > 0 before it reads self.qty[i - 1]; decreases i.                                      R3
     Invariants (inside the loop the requires and wf are forgotten):
       i <= level, and level < 16           restated, so i - 1 is a valid index               R3
       self.qty.len() == 16                 restated from wf                                  R3
       every level from i up is empty       at the start: above level by wf, and level     R4 W1
                                            itself because step 1 emptied it
     (A range that stops at level, as R4's stops at from, also verifies: the loop does not
     assign self, so after it the verifier knows wf's facts about the levels above level.)
     W1 scans upward on a cache without Option; this scan runs down, so take its bound,
     guard, decreases and empty range from R3 and R4.
  5. After the loop: i == 0 means every level is empty, so best is None; otherwise level
     i - 1 is nonempty and the new best.                                                   R2 R4
  Checkpoints. With `self.best = None;` in place of the rescan: "postcondition not satisfied"
  on final(self).wf(), ✘ (mut_ref_future(old(self))).wf(). Without step 2's assignment for a
  level above the best: the same error on the same clause. Without the invariant
  self.qty.len() == 16: "precondition not satisfied" on the guard's self.qty[i - 1]. Without
  the empty-range invariant: "postcondition not satisfied" on final(self).wf(),
  ✘ …qty.view().index(j) == 0. With the guard written self.qty[i - 1] == 0 && i > 0:
  "possible arithmetic underflow/overflow", ✘ 0 <= i - 1.
*/
// BEGIN SPEC
struct Ladder {
    qty: Vec<u64>,
    best: Option<usize>,
}

impl Ladder {
    spec fn wf(&self) -> bool {
        &&& self.qty.len() == 16
        &&& match self.best {
            Some(i) => i < 16 && self.qty[i as int] > 0
                && forall|j: int| i < j < 16 ==> self.qty[j] == 0,
            None => forall|j: int| 0 <= j < 16 ==> self.qty[j] == 0,
        }
    }

    fn update(&mut self, level: usize, new_qty: u64)
        requires
            old(self).wf(),
            level < 16,
        ensures
            final(self).wf(),
            final(self).qty@ == old(self).qty@.update(level as int, new_qty),
// END SPEC
    {
        self.qty.set(level, new_qty);
        if new_qty > 0 {
            match self.best {
                Some(b) => {
                    if level > b {
                        self.best = Some(level);
                    }
                },
                None => {
                    self.best = Some(level);
                },
            }
        } else if self.best == Some(level) {
            let mut i: usize = level;
            // WHY: `i > 0` first: `&&` reads self.qty[i - 1] only when i - 1 cannot underflow.
            while i > 0 && self.qty[i - 1] == 0
                invariant
                    i <= level,
                    level < 16,
                    self.qty.len() == 16,
                    // WHY: true at i == level only because old wf says every level above the best is empty
                    // and set just emptied the best level itself.
                    forall|j: int| i <= j < 16 ==> self.qty[j] == 0,
                decreases i,
            {
                i = i - 1;
            }
            self.best = if i == 0 { None } else { Some(i - 1) };
        }
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Four cases (GOAL); only the last, emptying the best level, needs a loop (a loop on every
    update would also verify, but it throws the cache away). The other three are a set (R1) and at
    most one assignment to best (R2).
H2. The rescan is R3's downward while loop. Its invariants: the bounds on i and the length of
    self.qty restated (loop isolation, R3), and "every level from i up is empty" (R4). That
    holds at the start because wf said every level above the old best was empty, and set made
    the best level itself empty. (A range that stops at level also verifies: the loop does not
    assign self, so after it the old facts about the levels above level are known again.) After
    the loop the false guard picks None or Some(i - 1).
H3. let mut i: usize = level;
    while i > 0 && self.qty[i - 1] == 0
        invariant
            i <= level, level < 16, self.qty.len() == 16,
            forall|j: int| i <= j < 16 ==> self.qty[j] == 0,
        decreases i,
    { i = i - 1; }
    self.best = if i == 0 { None } else { Some(i - 1) };
*/
