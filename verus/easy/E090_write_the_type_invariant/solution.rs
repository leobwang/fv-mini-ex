// E090 | Write the type invariant | 2-3 min | #[verifier::type_invariant] body, invariant checked at every construction, possible division by zero
// GOAL
//   A Progress { done, total } (private u32 fields) is a job of total steps, done of them
//   finished. Specs see the fields only through done() and total() (as int). You write the body
//   of its type invariant inv (the stub is false), then new(done, total), remaining() ==
//   total - done, and percent() == done * 100 / total, rounded down (spec `/` on int). inv must
//   be strong enough for remaining and percent, and weak enough for every value new may build.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
pub struct Progress {
    done: u32,
    total: u32,
}

impl Progress {
    pub closed spec fn done(self) -> int {
        self.done as int
    }

    pub closed spec fn total(self) -> int {
        self.total as int
    }
}
// END SPEC

impl Progress {
    /* SKELETON · inv
      1. Read remaining and percent first. Each exec operation there adds a goal that no
         `requires` covers: the u32 subtraction must not go below 0 (an underflow goal), and
         the division needs a nonzero divisor (R4). After use_type_invariant (R1) the only
         fact about the fields is inv, so inv must state both: one `&&&` line per goal (R2).
      2. Then read new: it must build a Progress from ANY arguments its `requires` allow, and
         that literal must satisfy inv (R3). So inv may ask for nothing more than those
         `requires` give. Check each line against them.
      Checkpoints (measured on the solution). The stub `false`: "constructed value may fail to
      meet its declared type invariant" in new. The body `true`: "possible arithmetic
      underflow/overflow" in remaining and "possible division by zero" in percent. Only the
      line for remaining: the division by zero alone. Only the line for percent: the underflow
      alone.
    */
    // BEGIN SPEC
    #[verifier::type_invariant]
    spec fn inv(self) -> bool
    // END SPEC
    {
        &&& self.done <= self.total
        &&& 0 < self.total
    }

    /* SKELETON · new
      1. One struct literal from the two arguments. Its inv goal (R3) is proved from the
         `requires`; nothing else is known here, since there is no old value.
      Checkpoints. An inv line that the `requires` do not give (`self.done < self.total`, say):
      "constructed value may fail to meet its declared type invariant" on the literal.
    */
    // BEGIN SPEC
    pub fn new(done: u32, total: u32) -> (r: Progress)
        requires
            done <= total,
            0 < total,
        ensures
            r.done() == done,
            r.total() == total,
    // END SPEC
    {
        Progress { done, total }
    }

    /* SKELETON · remaining
      1. Ask for the invariant of self (R1), then subtract in u32.
      Checkpoints. Without the R1 step: "possible arithmetic underflow/overflow" on the
      subtraction.
    */
    // BEGIN SPEC
    pub fn remaining(&self) -> (r: u32)
        ensures
            r == self.total() - self.done(),
    // END SPEC
    {
        proof { use_type_invariant(self); }
        self.total - self.done
    }

    /* SKELETON · percent
      1. Ask for the invariant of self (R1).
      2. Widen done to u64 before multiplying by 100 (done * 100 may not fit in u32), then
         divide by total, widened too (R4).
      Checkpoints. Without the R1 step: "possible division by zero". Multiplying in u32
      (`self.done * 100`): "possible arithmetic underflow/overflow".
    */
    // BEGIN SPEC
    pub fn percent(&self) -> (r: u64)
        ensures
            r == self.done() * 100 / self.total(),
    // END SPEC
    {
        proof { use_type_invariant(self); }
        self.done as u64 * 100 / self.total as u64
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Write inv last in your head, first on the page: look at what remaining and percent cannot
    prove without it (R2), and at what new can promise (R3).
H2. remaining needs done <= total for the u32 subtraction; percent needs total != 0 for the
    division (R4). new's `requires` give exactly these two facts. The method bodies are one line
    each after `proof { use_type_invariant(self); }` (R1).
H3. inv: `&&& self.done <= self.total` and `&&& 0 < self.total`.
    new: Progress { done, total }. remaining: self.total - self.done.
    percent: self.done as u64 * 100 / self.total as u64.
*/
