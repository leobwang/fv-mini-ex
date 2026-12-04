// E088 | Read a struct through its view | 2-3 min | impl View, self@ with a tuple view, overflow-safe comparison
// GOAL
//   A Span { start, len } (u64 fields) is the half-open integer range [start, start + len). Its
//   view self@ is the pair (start, start + len) of ints: self@.0 is the first point, self@.1 is
//   one past the last. Span has no invariant and contains has no precondition, so start + len
//   may exceed u64::MAX. Implement contains: r is true exactly when self@.0 <= x < self@.1.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The method below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
struct Span {
    start: u64,
    len: u64,
}

impl View for Span {
    type V = (int, int);

    closed spec fn view(&self) -> (int, int) {
        (self.start as int, self.start as int + self.len as int)
    }
}
// END SPEC

impl Span {
    /* SKELETON · contains
      1. Read the ensures through the view (R1): self@.0 is self.start and self@.1 is
         self.start + self.len, both as ints. So r must say start <= x and x < start + len,
         compared as mathematical integers.
      2. The exec sum self.start + self.len may not fit in u64 (R2). Move start across the
         second comparison: for start <= x, x < start + len is x - start < len.
      3. Test start <= x first, so that x - start is checked knowing it (R3): `A && B` checks B
         knowing A, and an early return works too.
      Checkpoints (measured on the solution). Without step 2 (`x < self.start + self.len`):
      "possible arithmetic underflow/overflow" on `self.start + self.len`, ✘
      `self.start + self.len < 18446744073709551616`. Without step 3 (only
      `x - self.start < self.len`): "possible arithmetic underflow/overflow" on
      `x - self.start`, ✘ `0 <= x - self.start`. Returning false (the stub): "postcondition not
      satisfied".
    */
    // BEGIN SPEC
    fn contains(&self, x: u64) -> (r: bool)
        ensures r == (self@.0 <= x && x < self@.1),
    // END SPEC
    {
        // WHY: never form self.start + self.len, which may exceed u64::MAX.
        x >= self.start && x - self.start < self.len
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Unfold the view (R1): the ensures says start <= x && x < start + len, over int. The exec
    code cannot write start + len as it stands (R2).
H2. Rewrite the second comparison without the sum, x - start < len (R2), and evaluate it only
    after start <= x is known (R3).
H3. x >= self.start && x - self.start < self.len
*/
