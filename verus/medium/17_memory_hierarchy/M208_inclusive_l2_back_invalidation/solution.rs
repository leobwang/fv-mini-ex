// M208 | Inclusive L2 with back-invalidation | 15-20 min | struct well_formed, cross-level inclusion invariant, &mut self with old/final, Option == and match, in-place loop with frame invariants, Vec::set
// GOAL
//   Named subset: reads only (no data, no dirty bits). 4 cores, each with a private direct-mapped
//   L1 of 8 sets (one line per set), share one direct-mapped L2 of 32 sets. Addresses are line
//   numbers y: u64; line y lives in L1 set y % 8 and in L2 set y % 32. l1 has 32 slots: core c's
//   set s is slot 8 * c + s, so slot(c, y) = 8 * c + y % 8 is where core c keeps line y. l2[s] is
//   L2 set s. Some(y) is a valid slot holding y; None is an invalid (empty) slot.
//   well_formed (frozen): the two lengths, every line in the set it belongs to, and INCLUSION:
//   every line in any L1 is also in the L2, at l2[y % 32].
//   Implement access(c, x) for core c < 4 reading line x. l2_victim(x) is Some(v) when L2 set
//   x % 32 holds a line v != x (the L2 must evict it), and None otherwise. Inclusion then forces
//   BACK-INVALIDATION: every L1 copy of v is dropped. invalidate(o, b) is the slot o after that:
//   None if b is Some and o == b, else o. Then x fills L2 set x % 32 and core c's slot; every
//   other slot is invalidate(old slot, l2_victim(x)), and access returns l2_victim(x).
//   The ensures name every slot of the final state, so the struct has no separate view fn.
//
// GUIDE
//   Entries R1–R7 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
pub open spec fn slot(c: int, y: u64) -> int {
    8 * c + (y % 8) as int
}

pub open spec fn invalidate(o: Option<u64>, b: Option<u64>) -> Option<u64> {
    if b is Some && o == b { None } else { o }
}

pub struct Hierarchy {
    pub l1: Vec<Option<u64>>,
    pub l2: Vec<Option<u64>>,
}
// END SPEC

impl Hierarchy {
// BEGIN SPEC
    pub open spec fn inclusive(&self) -> bool {
        forall|i: int| 0 <= i < 32 && #[trigger] self.l1@[i] is Some ==>
            self.l2@[(self.l1@[i]->0 % 32) as int] == self.l1@[i]
    }

    pub open spec fn well_formed(&self) -> bool {
        &&& self.l1.len() == 32
        &&& self.l2.len() == 32
        &&& forall|i: int| 0 <= i < 32 && #[trigger] self.l1@[i] is Some ==> self.l1@[i]->0 % 8 == i % 8
        &&& forall|s: int| 0 <= s < 32 && #[trigger] self.l2@[s] is Some ==> self.l2@[s]->0 % 32 == s
        &&& self.inclusive()
    }

    pub open spec fn l2_victim(&self, x: u64) -> Option<u64> {
        match self.l2@[(x % 32) as int] {
            Some(v) => if v != x { Some(v) } else { None },
            None => None,
        }
    }
// END SPEC

    /* SKELETON · access
      1. t = x % 32 as a usize index: reduce first, then cast.                                  R1
      2. back = the line that L2 set t evicts: match on self.l2[t]. Some(v) with v != x gives
         Some(v); anything else gives None (that is l2_victim).                                 R2
      3. If back is Some(v) (if let), back-invalidate: scan all 32 L1 slots, for j in 0..32,
         and set slot j to None when it == Some(v).                                       R2 R3 R6
         Invariants. Inside the loop the `requires` and the `if let` fact back == Some(v) are
         not known (R4, R5), so write Some(v), not back, in them:
           self.l1.len() == 32                         every read and set is in bounds        R4
           the slots scanned so far are invalidated:
             forall|i: int| 0 <= i < j ==> self.l1@[i] == invalidate(old(self).l1@[i], Some(v))
           the slots not scanned yet are unchanged:
             forall|i: int| j <= i < 32 ==> self.l1@[i] == old(self).l1@[i]                     R6
      4. After the if: set l2[t], then core c's slot 8 * c + x % 8, to Some(x). Return back.     R3
         Nothing more to write: well_formed holds again because no L1 still holds the line
         that L2 set t evicted.                                                            R1 R7
      Checkpoints (try them on a copy: tools/check-file <copy>.rs).
      Without the step-3 loop: "postcondition not satisfied" on final(self).well_formed() (the
      tree marks inclusive() ✘) and on the forall clause about final(self).l1@[i].
      Without the unchanged-slots invariant: only "invariant not satisfied at end of loop body",
      on the scanned-slots invariant.
      Without the length invariant: "precondition not satisfied" at the read and the set in
      the loop and at the step-4 set of core c's slot, and "postcondition not satisfied" on
      final(self).well_formed().
      With back instead of Some(v) in the scanned-slots invariant: "invariant not satisfied at
      end of loop body" on it.
    */
// BEGIN SPEC
    fn access(&mut self, c: usize, x: u64) -> (back_inv: Option<u64>)
        requires
            old(self).well_formed(),
            c < 4,
        ensures
            final(self).well_formed(),
            back_inv == old(self).l2_victim(x),
            final(self).l2@[(x % 32) as int] == Some(x),
            final(self).l1@[slot(c as int, x)] == Some(x),
            forall|i: int| 0 <= i < 32 && i != slot(c as int, x) ==>
                final(self).l1@[i] == invalidate(old(self).l1@[i], back_inv),
            forall|s: int| 0 <= s < 32 && s != x % 32 ==> final(self).l2@[s] == old(self).l2@[s],
// END SPEC
    {
        let t = (x % 32) as usize;
        let back = match self.l2[t] {
            Some(v) => if v != x { Some(v) } else { None },
            None => None,
        };
        if let Some(v) = back {
            // WHY: the loop forgets back == Some(v) (loop isolation), so the invariants say Some(v).
            for j in 0..32
                invariant
                    self.l1.len() == 32,
                    forall|i: int| 0 <= i < j ==> self.l1@[i] == invalidate(old(self).l1@[i], Some(v)),
                    forall|i: int| j <= i < 32 ==> self.l1@[i] == old(self).l1@[i],
            {
                if self.l1[j] == Some(v) {
                    self.l1.set(j, None);
                }
            }
        }
        // WHY: the fills come after the snoop, so the loop's invariants compare with old(self).
        self.l2.set(t, Some(x));
        self.l1.set(8 * c + (x % 8) as usize, Some(x));
        back
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Three phases: find the L2 victim (R2), drop every L1 copy of it (the loop, R4–R6), then fill
    L2 and core c's slot (R3). Inclusion (R7) is why the middle phase exists; W1 is the same
    order with one copy instead of a loop.
H2. The loop scans all 32 slots, j in 0..32, inside `if let Some(v) = back`. Its invariant has
    three parts: the length (R4), the slots below j are invalidate(old, Some(v)), and the slots
    from j on are still old(self)'s (R6). Write Some(v), not back, in them (R5).
H3. for j in 0..32
        invariant
            self.l1.len() == 32,
            forall|i: int| 0 <= i < j ==> self.l1@[i] == invalidate(old(self).l1@[i], Some(v)),
            forall|i: int| j <= i < 32 ==> self.l1@[i] == old(self).l1@[i],
    body: if self.l1[j] == Some(v) { self.l1.set(j, None); }
*/
