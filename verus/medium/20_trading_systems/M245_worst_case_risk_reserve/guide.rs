/* Guide for M245 (Worst-case exposure reserve).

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
  - From a terminal: `tools/check-file verus/medium/20_trading_systems/M245_worst_case_risk_reserve/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M245` runs every experiment and prints what it says.
  To try a step of the exercise on its own, copy problem.rs or your solution and run
  `tools/check-file <copy>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a camera dolly on a rail
instead of a trading position).
Assumed: Verus basics (fn, requires/ensures, if/else, match, i64/u64, struct, &mut and
old/final, spec fn, proof blocks).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A window of slot numbers [lo, hi), as a receiver keeps for the slots it can accept. Its type
// invariant: lo <= hi. The fields are private; specs read them through low() and high().
pub struct Window {
    lo: u64,
    hi: u64,
}

impl Window {
    #[verifier::type_invariant]
    spec fn ok(self) -> bool {
        self.lo <= self.hi
    }

    pub closed spec fn low(self) -> int {
        self.lo as int
    }

    pub closed spec fn high(self) -> int {
        self.hi as int
    }

    // ==== Part R ==============================================================================

    // R1 · `#[verifier::type_invariant]` and `proof { use_type_invariant(&*self); }` change the
    // CONTEXT. Every Window satisfies ok, but the verifier does not assume it for the self you
    // are handed until this line asks for it. In a `&mut self` method, self is a mutable
    // reference, so pass `&*self` (a shared reference to the current value).
    pub fn r1_close(&mut self) -> (n: u64)
        ensures
            n == old(self).high() - old(self).low(),
            final(self).low() == old(self).high(),
            final(self).high() == old(self).high(),
    {
        // ? assert(self.lo <= self.hi);
        // ? proof { use_type_invariant(self); }
        proof { use_type_invariant(&*self); }  // ◀ R1
        let n = self.hi - self.lo;
        self.lo = self.hi;
        n
    }

    // R2 · `pub closed spec fn` observers change the CONTEXT. A pub fn's requires/ensures may not
    // name a private field (they must make sense outside this module), so they name low() and
    // high(). Inside the module the observer's body is known: low() IS self.lo as int, so a
    // requires about self.low() is a fact about the field lo in the body. Here that fact is what
    // keeps `self.lo - k` from going below 0.
    pub fn r2_below(&self, k: u64) -> (n: u64)
        requires
            k <= self.low(),  // ◀ R2
            // ? k <= self.lo,
        ensures
            n == self.low() - k,
    {
        // ? assert(self.low() == self.lo as int);
        self.lo - k
    }

    // R3 · an assignment to a field, `self.f = e;`, adds a GOAL to the GOAL LIST right there:
    // ok of the new value ("value may fail to meet its declared type invariant after
    // assignment"). The check is at each assignment, not at the end of the method, so when two
    // fields change, the state between the two assignments must satisfy ok too. Sliding the
    // window right by d: raise hi first, then lo (the first probe raises lo first). A struct
    // assignment `*self = Window { .. };` changes both fields at once and is checked once, on the
    // finished value (the second probe). The first probe is this entry's main experiment: Verus
    // reports the check at the probe's line, although hi is raised later. The step shows the other
    // half of the rule: a field you do not assign keeps its old value.
    pub fn r3_slide(&mut self, d: u64)
        requires
            old(self).high() + d <= u64::MAX,
        ensures
            final(self).low() == old(self).low() + d,
            final(self).high() == old(self).high() + d,
    {
        proof { use_type_invariant(&*self); }
        let new_lo = self.lo + d;
        let new_hi = self.hi + d;
        // ? self.lo = new_lo;
        // ? *self = Window { lo: new_lo, hi: new_hi };
        self.hi = new_hi;
        self.lo = new_lo;  // ◀ R3
    }
}

// R4 · widening to i128 changes the GOAL: exec `x + a` with x: i64 and a: u64 needs one type,
// and in i64 or u64 it has an overflow (or underflow) goal that nothing proves. In i128 every
// i64 and u64 fits, and so does any sum or difference of a few of them, so the test is exact
// and adds no goal. A negative bound is written `-(b as i128)`.
fn r4_within(x: i64, a: u64, lim: u64) -> (r: bool)
    ensures
        r <==> x + a <= lim,
{
    // ? let bad = x + a as i64 <= lim as i64;
    // ? let room = lim - a;
    (x as i128) + (a as i128) <= lim as i128
}

// ==== Part W ==================================================================================

// A camera dolly on a straight rail whose ends are at -half and +half (in cm). x is where it
// stands now; queued is the total length of the moves to the right that are queued but not yet
// run. The right end is a hard bumper the dolly must never touch, so the invariant keeps the
// worst case strictly inside: x + queued < half.
pub struct Dolly {
    x: i64,
    queued: u64,
    half: u64,
}

impl Dolly {
    #[verifier::type_invariant]
    spec fn on_rail(self) -> bool {
        &&& self.half <= 1_000_000_000
        &&& self.x >= -self.half
        &&& self.x + self.queued < self.half
    }

    pub closed spec fn at(self) -> int {
        self.x as int
    }

    pub closed spec fn queued_right(self) -> int {
        self.queued as int
    }

    pub closed spec fn half_len(self) -> int {
        self.half as int
    }

    // W1 · R1 + R3 + R4: queue one more move of d cm to the right, if after it the worst case
    // still stops short of the bumper (strictly). R1 bounds queued (queued < half - x <= 2 * 10^9),
    // so `queued + d` cannot overflow; R4 makes the test exact; R3 checks on_rail at the one
    // assignment, which the test just passed provides, together with the conjuncts R1 supplies.
    pub fn w1_queue_right(&mut self, d: u64) -> (ok: bool)
        requires
            d <= 1_000_000_000,
        ensures
            ok <==> old(self).at() + old(self).queued_right() + d < old(self).half_len(),
            final(self).at() == old(self).at(),
            final(self).half_len() == old(self).half_len(),
            ok ==> final(self).queued_right() == old(self).queued_right() + d,
            !ok ==> final(self).queued_right() == old(self).queued_right(),
    {
        // ? let early = self.queued + d;
        proof { use_type_invariant(&*self); }
        // ? let sum = self.queued + d;
        // ? let room = self.half - self.queued;
        if (self.x as i128) + (self.queued as i128) + (d as i128) < self.half as i128 {
            self.queued = self.queued + d;  // ◀ W1
            true
        } else {
            false
        }
    }
}

} // verus!
