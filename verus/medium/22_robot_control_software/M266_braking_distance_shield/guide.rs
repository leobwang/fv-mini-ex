/* Guide for M266 (Braking-distance shield for a static obstacle).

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
  - From a terminal: `tools/check-file verus/medium/22_robot_control_software/M266_braking_distance_shield/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M266` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on an object that is not the exercise's (greedy change-making).
Assumed: Verus basics (fn, requires/ensures, while loops with invariants and decreases, i32/i64/u32,
spec fn, proof fn, Seq, int arithmetic in spec code).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// digits(n) = the sum of the decimal digits of n (0 for n <= 0). It is defined from a smaller
// argument, n / 10, and its result is an int: nothing in its type says that it is >= 0.
spec fn digits(n: int) -> int
    decreases n,
{
    if n <= 0 { 0 } else { n % 10 + digits(n / 10) }
}

// ==== Part R ==================================================================================

// R1 · a recursive spec fn unfolds ONE level for each call that appears. A call that only an
// unfolding produced stays folded. An assert that mentions it changes the CONTEXT: one more level.
proof fn r1_unfold()
    ensures
        digits(57) == 12,
{
    assert(digits(5) == 5 + digits(0));  // ◀ R1
    // ? assert(digits(57) == 7 + digits(5));
    // ? assert(digits(123) == 6);
}

// R2 · `done + rest == whole`. A loop that computes a spec fn defined from a smaller argument gets
// the invariant "what is added so far, plus the spec fn of what is left, is the answer". One pass
// is one unfolding of digits(m). It changes the GOAL LIST: every pass must keep the sum.
fn r2_digits(n: u8) -> (acc: u32)
    ensures
        acc == digits(n as int),
{
    let mut m = n;
    let mut acc: u32 = 0;
    while m > 0
        invariant
            acc + digits(m as int) == digits(n as int),  // ◀ R2
            acc <= 9 * (n - m),
        decreases m,
    {
        // ? assert(digits(m as int) == m % 10 + digits(m as int / 10));
        acc = acc + (m % 10) as u32;
        m = m / 10;
    }
    // ? assert(digits(m as int) == 0);
    acc
}

// R3 · a bound by PROGRESS. The loop has no counter i, but `n - m` says how far m has come down.
// A pass adds at most 9 and lowers m by at least 1, so `acc <= 9 * (n - m)` is kept. It changes the
// GOAL LIST, and in exchange the next `+` is safe. (A literal times a difference is linear.)
fn r3_bound(n: u32) -> (acc: u32)
    requires
        n <= 1_000_000,
    ensures
        acc <= 9_000_000,
{
    let mut m = n;
    let mut acc: u32 = 0;
    while m > 0
        invariant
            m <= n <= 1_000_000,  // ◀ R3
            acc <= 9 * (n - m),  // ◀ R3
        decreases m,
    {
        acc = acc + m % 10;
        m = m / 10;
    }
    acc
}

// R4 · a fact about every level of the recursion needs INDUCTION: a proof fn that calls itself at
// the smaller argument. The call changes the CONTEXT: the lemma's own `ensures` at n / 10 becomes
// known. `decreases n` is what makes the self-call legal.
proof fn r4_nonneg(n: int)
    ensures
        digits(n) >= 0,
    decreases n,
{
    if n > 0 {
        // ? assert(digits(n) >= 0);
        r4_nonneg(n / 10);  // ◀ R4
    }
}

// R5 · a bound on a sum of spec values bounds ONE part only if the other part is known to be >= 0.
// Calling the lemma in a `proof { }` block changes the CONTEXT of the exec code after it.
fn r5_part(x: i32, n: u32) -> (y: i32)
    requires
        x + digits(n as int) <= 1000,
    ensures
        y == x + 1,
{
    // ? assert(x <= 1000);
    proof { r4_nonneg(n as int); }  // ◀ R5
    // ? assert(digits(n as int) >= 0);
    x + 1
}

// R6 · an untrusted input (no `requires` about it): test its range BEFORE computing with it. The
// early return changes the CONTEXT: below the line, the range is known, and `level + delta` is safe.
const STEP: i32 = 10;

fn r6_untrusted(level: i32, delta: i32) -> (r: i32)
    requires
        0 <= level <= 100,
    ensures
        r == if -STEP <= delta <= STEP { level + delta } else { level as int },
{
    // ? let bad = level + delta;
    if delta < -STEP || delta > STEP { return level; }  // ◀ R6
    level + delta
}

// R7 · an invariant of a run over an input sequence. knob is one step, turned replays the steps
// front to back and peels off the LAST one. The self-call on ds.drop_last() is the induction
// hypothesis: it changes the CONTEXT with "the state before the last step is in range".
spec fn knob(l: int, d: int) -> int {
    if 0 <= l + d <= 100 { l + d } else { l }
}

spec fn turned(l: int, ds: Seq<int>) -> int
    decreases ds.len(),
{
    if ds.len() == 0 { l } else { knob(turned(l, ds.drop_last()), ds.last()) }
}

proof fn r7_in_range(l: int, ds: Seq<int>)
    requires
        0 <= l <= 100,
    ensures
        0 <= turned(l, ds) <= 100,
    decreases ds.len(),
{
    // ? r7_in_range(l, ds.drop_last());
    if ds.len() > 0 {
        r7_in_range(l, ds.drop_last());  // ◀ R7
    }
}

// ==== Part W ==================================================================================

// W1 · R2 + R3: a cash machine pays the amount c greedily in 25s, 5s and 1s. coins(c) is the
// number of coins still to come, and the loop counts them.
spec fn coins(c: int) -> int
    decreases c,
{
    if c <= 0 {
        0
    } else if c >= 25 {
        1 + coins(c - 25)
    } else if c >= 5 {
        1 + coins(c - 5)
    } else {
        1 + coins(c - 1)
    }
}

fn w1_coins(c0: i32) -> (k: i32)
    requires
        0 <= c0 <= 10_000,
    ensures
        k == coins(c0 as int),
        0 <= k <= 10_000,
{
    let mut c = c0;
    let mut k: i32 = 0;
    while c > 0
        invariant
            0 <= c <= c0 <= 10_000,  // ◀ W1
            k + coins(c as int) == coins(c0 as int),  // ◀ W1
            0 <= k <= c0 - c,  // ◀ W1
        decreases c,
    {
        c = if c >= 25 { c - 25 } else if c >= 5 { c - 5 } else { c - 1 };
        k = k + 1;
    }
    k
}

} // verus!
