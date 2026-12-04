// M074 | A page-range iterator for for-loops | 10-15 min | IteratorSpecImpl, total Iterator::next without requires, user iterator in a for loop, it.index@, peek
// GOAL
//   A page is 4096 bytes. Pages { cur, end } yields the addresses cur, cur + 4096,
//   cur + 2 * 4096, ... (page-sized steps from cur) that still leave a whole page below end:
//   npages(cur, end) of them, where
//   npages(cur, end) = (end - cur) / 4096 (integer division) if cur <= end, and 0 otherwise. Its
//   spec is frozen in `impl IteratorSpecImpl for Pages`: remaining() is the sequence of addresses
//   next() will still yield, decrease() the termination measure of a for loop, and peek(i) the
//   address i steps ahead. Write Pages's Iterator::next. It has no requires, so it must meet
//   vstd's contract for next (return the head of remaining() and drop it, or return None when
//   remaining() is empty) for any field values, including cur > end. Then write collect_pages,
//   which collects the pages from start to end with `for p in it: (Pages { cur: start, end })`.
//   (A while loop computing start + 4096 * k also verifies, and teaches nothing here: the point is
//   a for loop over your own iterator.)
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The method and the function below each have a SKELETON: the order in which those entries are
//   used.

use vstd::prelude::*;
use vstd::std_specs::iter::IteratorSpecImpl;

verus! {

// BEGIN SPEC
pub struct Pages {
    pub cur: u64,
    pub end: u64,
}

pub open spec fn npages(cur: u64, end: u64) -> nat {
    if cur <= end { ((end - cur) / 4096) as nat } else { 0 }
}

impl IteratorSpecImpl for Pages {
    open spec fn obeys_prophetic_iter_laws(&self) -> bool { true }

    open spec fn remaining(&self) -> Seq<u64> {
        Seq::new(npages(self.cur, self.end), |i: int| (self.cur + 4096 * i) as u64)
    }

    open spec fn will_return_none(&self) -> bool { true }

    open spec fn decrease(&self) -> Option<nat> { Some(npages(self.cur, self.end)) }

    open spec fn peek(&self, index: int) -> Option<u64> {
        if 0 <= index < npages(self.cur, self.end) { Some((self.cur + 4096 * index) as u64) } else { None }
    }
}
// END SPEC

/* SKELETON · next
  next is checked against vstd's contract for Iterator::next, written over the frozen spec fns
  above: if remaining() is not empty, return Some(remaining()[0]) and leave remaining() equal to
  the old one without its head; otherwise return None and leave remaining() as it was. Nothing
  is written here, and remaining() cannot be called in the body (a cyclic-definition error).    R1
  1. One `if` whose guard says "remaining() is not empty" in exec terms on the fields, that is
     npages(cur, end) > 0. next has no requires, so cur > end is possible: the guard itself
     must be safe in both branches of npages, and when it holds it must also make the step
     cur + 4096 safe. Work out the formula (W1 is the one-step version).                    R2, W1
  2. Guard true: keep cur, move cur one page on, return Some of the kept value. That the new
     remaining() is the old one without its head is seen by itself (no `=~=`).             R1, R2
  3. Guard false: return None, leaving self alone (remaining() is empty, so it stays).     R1
  Checkpoints. Deleting `self.cur <= self.end &&` from the solution's guard: "possible arithmetic
  underflow/overflow" on `self.end - self.cur`, with ✘ on `0 <= (mut_ref_current(self)).end -
  (mut_ref_current(self)).cur`. Moving `Some(...)` after the advance (returning the new cur):
  "postcondition not satisfied", pointing at next's ensures in vstd (std_specs/iter.rs) and at
  your `if` ("at the end of the function body"), with ✘ on `%return.0 =~=
  (mut_ref_current(old(self))).remaining().index(0)`. A guard of only `self.cur < self.end`:
  overflow on `self.cur + 4096` and the same postcondition. `self.cur + 4096 <= self.end`:
  overflow on that addition.
*/
// BEGIN SPEC
impl Iterator for Pages {
    type Item = u64;

    fn next(&mut self) -> (r: Option<u64>)
// END SPEC
    {
        if self.cur <= self.end && self.end - self.cur >= 4096 {  // WHY: no requires: cur > end is legal
            let p = self.cur;
            self.cur = self.cur + 4096;
            Some(p)
        } else {
            None
        }
    }
// BEGIN SPEC
}
// END SPEC

/* SKELETON · collect_pages
  1. An empty Vec r, then the loop `for p in it: (Pages { cur: start, end })`. The parentheses are
     needed: a bare struct literal there is a parse error. In the body p is a u64 (not a
     reference), and p == start + 4096 * it.index@ and it.index@ < npages(start, end) are known
     by themselves (from peek). No decreases: decrease() is the measure.                        R3
  2. Body: push p.                                                                              W2
  3. Invariants, both through the ghost position it.index@:
       the length of r: one entry per pass so far                                               R3
       every entry pushed so far is its page address:
         forall|j: int| 0 <= j < it.index@ ==> …     (the forall ensures, bound r.len() → it.index@)  W2
  4. After the loop it.index@ == npages(start, end) is known by itself, so the length invariant is
     the first ensures. The `% 4096 == 0` half follows from `requires start % 4096 == 0` with no
     help. Return r.                                                                            R3
  Checkpoints. Without the length invariant: "postcondition not satisfied" on both ensures, and
  "invariant not satisfied at end of loop body" on the forall invariant. Without the forall
  invariant: "postcondition not satisfied" on the forall ensures, with ✘ on
  `r.view().index(i) == old(start) + 4096 * i`.
*/
// BEGIN SPEC
fn collect_pages(start: u64, end: u64) -> (r: Vec<u64>)
    requires
        start % 4096 == 0,
        start <= end,
    ensures
        r.len() == (end - start) / 4096,
        forall|i: int| 0 <= i < r.len() ==> r[i] == start + 4096 * i && r[i] % 4096 == 0,
// END SPEC
{
    let mut r: Vec<u64> = Vec::new();
    for p in it: (Pages { cur: start, end })
        invariant
            r.len() == it.index@,  // WHY: at the exit it.index@ == npages(start, end), the length
            forall|j: int| 0 <= j < it.index@ ==> r[j] == start + 4096 * j,
    {
        r.push(p);
    }
    r
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. next is one `if` on the fields that says npages(cur, end) > 0, then a one-page step (R1, R2,
    W1). collect_pages is W2's loop, over Pages instead of Span (R3, W2).
H2. Test cur <= end first: then end - cur cannot underflow. Then ask for a whole page of room,
    end - cur >= 4096, which also makes cur + 4096 safe. In the loop keep the length of r and the
    entries so far, both through it.index@; every other fact arrives by itself.
H3. next:       if self.cur <= self.end && self.end - self.cur >= 4096 {
                    let p = self.cur; self.cur = self.cur + 4096; Some(p)
                } else { None }
    invariant:  r.len() == it.index@,
                forall|j: int| 0 <= j < it.index@ ==> r[j] == start + 4096 * j,
*/
