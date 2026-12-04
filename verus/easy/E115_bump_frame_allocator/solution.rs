// E115 | Bump frame allocator | 2-3 min | Ghost<Set<nat>> field, ghost update in proof { } in a &mut self method, wf() predicate, Option result with match ensures
// GOAL
//   A bump allocator hands out physical frames (4 KiB pages, numbered 0, 1, 2, ...) in order and
//   never takes one back. next is the next frame to hand out, end is one past the last frame of
//   memory, and the ghost set used (proof-only state) holds every frame handed out so far. wf()
//   says next <= end and used is exactly the frames 0 .. next - 1. Implement alloc: on success
//   return Some(f) with f < end, f not in used before (fresh), and used grown by exactly f; return
//   None only when memory is exhausted (next == end), changing nothing. Both keep wf().
//
// GUIDE
//   Entries R1–R4 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
struct Bump {
    next: u64,
    end: u64,
    used: Ghost<Set<nat>>,
}

impl Bump {
    spec fn wf(&self) -> bool {
        &&& self.next <= self.end
        &&& forall|f: nat| self.used@.contains(f) <==> f < self.next
    }
}
// END SPEC

impl Bump {
    /* SKELETON · alloc
      1. Is a frame left? Test self.next < self.end. If not, return None and change nothing:
         wf() at entry gives next <= end, so next == end, which is the None arm.            R4
      2. Otherwise hand out f = self.next and move next on by one. f + 1 cannot overflow,
         since f < end.                                                                      R1
      3. Record f in the ghost set, in a proof block: used grows by exactly f.               R2
      4. Return Some(f). Freshness (f was not in used) and wf() for the new state follow
         from wf() at entry with no assert. W1 is the same shape with a free set.        R3 W1
      Checkpoints. Without step 3: "postcondition not satisfied" on final(self).wf() and on
      the match clause. Without the advance in step 2: "postcondition not satisfied" on
      final(self).wf(), ✘ f < next. Without step 1's test (always allocate): "possible
      arithmetic underflow/overflow" on f + 1, and "postcondition not satisfied" on
      final(self).wf() and on the match clause. Always None (the stub): "postcondition not
      satisfied" on the match clause, ✘ next == end.
    */
// BEGIN SPEC
    fn alloc(&mut self) -> (r: Option<u64>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).end == old(self).end,
            match r {
                Some(f) => {
                    &&& f < old(self).end
                    &&& !old(self).used@.contains(f as nat)
                    &&& final(self).used@ == old(self).used@.insert(f as nat)
                },
                None => old(self).next == old(self).end && *final(self) == *old(self),
            },
// END SPEC
    {
        if self.next < self.end {
            let f = self.next;
            self.next = f + 1;
            proof { self.used@ = self.used@.insert(f as nat); }
            Some(f)
        } else {
            None
        }
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Two cases: a frame is left, or memory is exhausted (R4). On success two fields change,
    next (R1) and the ghost set used (R2); the rest follows from wf() at entry (R3).
H2. Test self.next < self.end; when it fails, return None at once. Otherwise hand out
    self.next, add one to next, insert the frame into used in a proof block (R2), and return
    Some. No assert is needed: W1 is the same pattern with a free set.
H3. let f = self.next;
    self.next = f + 1;
    proof { self.used@ = self.used@.insert(f as nat); }
*/
