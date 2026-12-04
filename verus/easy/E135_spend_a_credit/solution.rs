// E135 | Spend a send credit | 1-2 min | &mut self, old/final on struct fields, bool result specified with ==, guarded u32 subtraction
// GOAL
//   Named subset: InfiniBand Architecture Vol 1, RC (reliable connected) transport only, with
//   end-to-end flow control reduced to one counter. A send credit stands for one receive WQE (work
//   queue element: a buffer the responder has posted for an incoming SEND), and avail is the number
//   of credits the requester holds. Implement try_consume: if a credit is held (avail > 0), spend
//   it (avail drops by one) and return ok == true; otherwise return false and leave avail
//   unchanged. The sender transmits a SEND only after ok == true, so it never sends without a
//   credit, and since ok must be true whenever a credit is held, "never send" does not pass.
//
// GUIDE
//   Entries R1–R3 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
struct Credits {
    avail: u32,
}
// END SPEC

impl Credits {
    /* SKELETON · try_consume
      1. No credit held? Test self.avail == 0 and return false there, changing nothing. The
         else value of the second ensures is then avail itself. The test also keeps the
         subtraction in step 2 in range.                                                 R3 R2
      2. Otherwise spend the credit: assign self.avail one less.                            R1
      3. Return true. Each return proves both ensures clauses for the value it returns;
         W1 is the same shape for two units at a time.                                   R2 W1
      Checkpoints. Without step 1's test (always spend): "possible arithmetic
      underflow/overflow" on self.avail - 1, ✘ 0 <= … avail - 1. Without step 2:
      "postcondition not satisfied" on the final(self).avail clause. Returning true in step 1:
      "postcondition not satisfied" on both clauses, at this exit. Always false (the stub):
      "postcondition not satisfied" on ok == (old(self).avail > 0).
    */
// BEGIN SPEC
    fn try_consume(&mut self) -> (ok: bool)
        ensures
            ok == (old(self).avail > 0),
            final(self).avail == if ok { old(self).avail - 1 } else { old(self).avail as int },
// END SPEC
    {
        if self.avail == 0 {
            return false;
        }
        self.avail = self.avail - 1;
        true
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Two cases: a credit is held, or not (R2). Only the first changes avail (R1), and its
    subtraction is safe only after the test (R3).
H2. Test self.avail == 0 first and return false there, changing nothing (R3). Otherwise subtract
    one from self.avail and return true. W1 is the same shape for two units at a time.
H3. if self.avail == 0 {
        return false;
    }
    self.avail = self.avail - 1;
    true
*/
