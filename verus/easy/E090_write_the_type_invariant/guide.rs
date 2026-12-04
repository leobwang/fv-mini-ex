/* Guide for E090 (Write the type invariant).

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
  - From a terminal: `tools/check-file verus/easy/E090_write_the_type_invariant/guide.rs` verifies
    the file as it stands; `tools/guide_sync.py -v verus E090` runs every experiment and prints
    what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects (a Window of
addresses and a plain division, no Progress).
Assumed: E064 and E089 (#[verifier::type_invariant] with a given body, use_type_invariant,
pub closed spec fn observers), u32/u64 overflow checks and widening with `as u64`.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A Window is a nonempty run of consecutive u32 addresses start, start + 1, ..., start + len - 1.
// Its fields are private; specs see them through the observers start() and len().
pub struct Window {
    start: u32,
    len: u32,
}

impl Window {
    // The type invariant. Its body is the list of facts the methods below need: one `&&&` line
    // per fact (R2). The two `// ?` lines inside it are probes for R3.
    #[verifier::type_invariant]
    spec fn inv(self) -> bool {
        &&& 0 < self.len  // ◀ R2
        &&& self.start + self.len <= u32::MAX  // ◀ R2
        // ? &&& self.len <= 100
        // ? &&& false
    }

    pub closed spec fn start(self) -> int {
        self.start as int
    }

    pub closed spec fn len(self) -> int {
        self.len as int
    }

    // ==== Part R ==================================================================================

    // R1 · `proof { use_type_invariant(self); }` changes the CONTEXT: from that line on, inv of
    // the Window you are handed is known. Before it nothing is known about the fields, even though
    // every Window satisfies inv. (As in E064 and E089.)
    pub fn r1_end(&self) -> (r: u32)
        ensures
            r == self.start() + self.len(),
    {
        // ? assert(self.start + self.len <= u32::MAX);
        proof { use_type_invariant(self); }  // ◀ R1
        self.start + self.len
    }

    // R2 · the BODY of the #[verifier::type_invariant] spec fn decides what R1 puts in the
    // context. So write it from the methods' side: each exec goal that no `requires` covers
    // (an overflow, an underflow, a division) is a fact the invariant must state. Here last()
    // needs 0 < len for `len - 1` and start + len <= u32::MAX for the `+`; r1_end needs the
    // second fact too. A body that is too weak (`true`, or a missing line) leaves those goals
    // unproved.
    pub fn r2_last(&self) -> (r: u32)
        ensures
            r == self.start() + self.len() - 1,
    {
        proof { use_type_invariant(self); }
        self.start + (self.len - 1)
    }

    // R3 · every struct literal `Window { .. }` adds a GOAL: inv of the new value, proved from
    // what is known at the literal (here the `requires`). So the body cannot be too STRONG either:
    // it may ask for nothing that a constructor cannot show. The two probes inside inv make it too
    // strong (`false` is the extreme: no value satisfies it), and the literal below then fails.
    pub fn r3_new(start: u32, len: u32) -> (w: Window)
        requires
            0 < len,
            start + len <= u32::MAX,
        ensures
            w.start() == start,
            w.len() == len,
    {
        // ? let bad = Window { start, len: 0 };
        Window { start, len }
    }
}

// R4 · exec `a / b` on unsigned integers adds a GOAL: b != 0 ("possible division by zero"). There
// is no overflow goal. Here the `requires` gives 0 < n; in a method, the invariant can (R2).
fn r4_share(total: u32, n: u32) -> (r: u32)
    requires
        0 < n,
    ensures
        r == total / n,
{
    // ? let bad = total / (n - 1);
    total / n
}

} // verus!
