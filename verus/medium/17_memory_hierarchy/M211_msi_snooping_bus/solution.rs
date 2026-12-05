// M211 | MSI snooping on a shared bus | 15-20 min | struct well_formed with &mut self, Ghost field, search loop with a sentinel, invalidation loop, witness for a forall on the left of ==>
// GOAL
//   One cache line is shared by n <= 64 cores on a snooping bus. Core k holds the line in state
//   state[k]: 0 = I (invalid: no copy), 1 = S (shared: a read-only copy), 2 = M (modified: the one
//   writable copy). copy[k] is the value core k holds, mem is the value in main memory, and the
//   ghost field last (proof-only) is the value of the most recent write. Every operation is one
//   atomic bus transaction: there are no messages in flight. The frozen well_formed is the
//   coherence invariant: the two Vecs have the same length n <= 64 and every state is 0, 1 or 2;
//   SWMR (single writer, multiple readers): if some core is M, every other core is I; every S or M
//   copy equals last; and if no core is M (no_owner()), then mem == last.
//   1. read(c): a hit (c is S or M) returns copy[c]. A miss fetches the line in S: an M owner, if
//      there is one, first writes its copy back to mem and drops to S. read returns last, c ends
//      in S (or stays M), and every other core keeps its state, except that an M owner drops to S.
//   2. write(c, v): invalidate every other core one at a time, as the bus snoops do, then c holds
//      v in M, and last becomes v. Rebuilding state instead is banned: vec! and the Vec methods
//      on the BANNED line.
//   Both keep well_formed.
// BANNED: vec, resize, clear, truncate, split_off, push, insert, append, extend_from_slice, to_vec, slice_to_vec, collect
//
// GUIDE
//   Entries R1–R7 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
pub struct Bus {
    pub state: Vec<u8>,
    pub copy: Vec<u64>,
    pub mem: u64,
    pub last: Ghost<u64>,
}

impl Bus {
    pub open spec fn no_owner(&self) -> bool {
        forall|k: int| 0 <= k < self.state.len() ==> self.state[k] != 2
    }

    pub open spec fn well_formed(&self) -> bool {
        &&& self.copy.len() == self.state.len()
        &&& self.state.len() <= 64
        &&& forall|k: int| 0 <= k < self.state.len() ==> self.state[k] <= 2
        &&& forall|j: int, k: int|
            0 <= j < self.state.len() && 0 <= k < self.state.len() && j != k && self.state[j] == 2
                ==> self.state[k] == 0
        &&& forall|k: int| 0 <= k < self.state.len() && self.state[k] != 0 ==> self.copy[k] == self.last@
        &&& self.no_owner() ==> self.mem == self.last@
    }
}
// END SPEC

impl Bus {
    /* SKELETON · read
      1. A hit (state[c] is S or M): return copy[c] at once. Nothing has changed, and
         well_formed's copy clause at c gives copy[c] == last.                                R1
      2. A miss: look for an M owner with a loop over the cores, for k in 0..n, keeping a
         sentinel owner = n for "none found yet". Invariants, one role each:                  R2
           n == self.state.len()             inside the loop nothing else says so             R3
           owner <= n                        the sentinel or a real core
           owner < n ==> owner is M          found
           owner == n ==> no core below k is M          not found yet
      3. Found: write the owner's copy back to mem, then drop the owner to S (state 1, not   R4
         0: the last ensures clause turns an M core other than c into S and keeps the rest).
         Not found: the not-found invariant at k = n is no_owner(), so mem == last already.
      4. Fill c from mem in S (copy, then state) and return mem. No assert is needed.         R4
      Checkpoints (try them on a copy, with tools/check-file <copy>.rs). Without step 1:
      "postcondition not satisfied" on the clause final(self).state[c as int] == if ... (an M
      core c is found as the owner and drops to S). Without any one of the three owner
      invariants: "postcondition not satisfied" on final(self).well_formed() and on
      r == old(self).last@. Without the R3 invariant: "precondition not satisfied" at
      self.state[k]. Without the write-back in step 3: "postcondition not satisfied" on
      final(self).well_formed() (✘ the copy clause and mem == last) and on r == old(self).last@.
    */
// BEGIN SPEC
    fn read(&mut self, c: usize) -> (r: u64)
        requires
            old(self).well_formed(),
            c < old(self).state.len(),
        ensures
            final(self).well_formed(),
            final(self).last@ == old(self).last@,
            final(self).state.len() == old(self).state.len(),
            r == old(self).last@,
            final(self).state[c as int] == if old(self).state[c as int] == 2 { 2u8 } else { 1u8 },
            forall|k: int|
                0 <= k < old(self).state.len() && k != c
                    ==> final(self).state[k] == if old(self).state[k] == 2 { 1u8 } else { old(self).state[k] },
// END SPEC
    {
        if self.state[c] != 0 {
            return self.copy[c];
        }
        let n = self.state.len();
        let mut owner: usize = n;
        for k in 0..n
            invariant
                n == self.state.len(),
                owner <= n,
                owner < n ==> self.state[owner as int] == 2,
                owner == n ==> forall|j: int| 0 <= j < k ==> self.state[j] != 2,
        {
            if self.state[k] == 2 {
                owner = k;
            }
        }
        if owner < n {
            // WHY: the owner's copy is the only up-to-date value; once it drops to S, nobody is
            // M, so no_owner() holds and mem must already equal last.
            self.mem = self.copy[owner];
            self.state.set(owner, 1);
        }
        let x = self.mem;
        self.copy.set(c, x);
        self.state.set(c, 1);
        x
    }

    /* SKELETON · write
      1. Snoop the other cores in a loop, for k in 0..n: if k != c, set state[k] to 0.        R5
         Invariants: n == self.state.len() (the loop changes self.state, so only the
         invariant knows its length), and every visited core other than c is I.             R5
      2. c takes the line in M: copy[c] = v, then state[c] = 2.                               R4
      3. last becomes v, in ghost code.                                                       R6
      4. no_owner() is now false, because core c is M, but the verifier does not look for
         that core: name it with an assert that state[c] is 2.                                R7
      Checkpoints. Without step 4: "postcondition not satisfied" on final(self).well_formed(),
      ✘ mem == last. Without the visited invariant: "postcondition not satisfied" on
      final(self).well_formed(), ✘ on the state bound and on SWMR. Without the length
      invariant: "invariant not satisfied at end of loop body" on the visited invariant,
      "precondition not satisfied" at both state.set calls, and "assertion failed" at the step-4
      assert. Without step 3: "postcondition not
      satisfied" on final(self).well_formed() (✘ the copy clause) and on final(self).last@ == v.
    */
// BEGIN SPEC
    fn write(&mut self, c: usize, v: u64)
        requires
            old(self).well_formed(),
            c < old(self).state.len(),
        ensures
            final(self).well_formed(),
            final(self).last@ == v,
            final(self).state.len() == old(self).state.len(),
            final(self).state[c as int] == 2,
// END SPEC
    {
        let n = self.state.len();
        for k in 0..n
            invariant
                n == self.state.len(),
                forall|j: int| 0 <= j < k && j != c ==> self.state[j] == 0,
        {
            if k != c {
                self.state.set(k, 0);
            }
        }
        self.copy.set(c, v);
        self.state.set(c, 2);
        self.last = Ghost(v);
        // WHY: no_owner() is a forall on the left of ==>; it is refuted only at a named core.
        assert(self.state[c as int] == 2);
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. read is an early return (R1), a search loop with a sentinel (R2, R3) and a write-back (R4).
    write is a loop that clears entries (R5), then two set calls, a ghost update (R6) and one
    assert (R7). The last well_formed clause, no_owner() ==> mem == last, is where the
    write-back and the assert are needed.
H2. read's loop keeps owner <= n, owner < n ==> state[owner] == 2, and owner == n ==> no M
    below k. write's loop keeps the length and "every visited k != c is I". After write, name
    the M core (R7).
H3. read:  invariant n == self.state.len(), owner <= n,
               owner < n ==> self.state[owner as int] == 2,
               owner == n ==> forall|j: int| 0 <= j < k ==> self.state[j] != 2,
           then if owner < n { self.mem = self.copy[owner]; self.state.set(owner, 1); }
    write: invariant n == self.state.len(), forall|j: int| 0 <= j < k && j != c ==> self.state[j] == 0,
           then self.last = Ghost(v); assert(self.state[c as int] == 2);
*/
