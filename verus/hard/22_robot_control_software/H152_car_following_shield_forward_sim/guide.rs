/* Guide for H152 (Car-following shield that simulates both vehicles forward (RSS-style)).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). Other probes are broken alternatives that show
    an error on purpose.
  - When a postcondition or precondition check fails, the ✔/✘ tree under the error (--expand-errors)
    shows which part the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal:
    `tools/check-file verus/hard/22_robot_control_software/H152_car_following_shield_forward_sim/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus H152` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects (draining tanks).
Part W: entries combined, on questions that are not the exercise's.
Assumed: Verus basics (fn, requires/ensures, while loops with invariants and decreases, i64,
spec fn, proof fn, tuples, int arithmetic in spec code).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A water tank holds m litres and loses d litres per hour, down to 0. sip(m, d) is one hour,
// drain(m, d, k) the level after k hours. drain peels off the LAST hour.
spec fn sip(m: int, d: int) -> int {
    if m < d { 0 } else { m - d }
}

spec fn drain(m: int, d: int, k: int) -> int
    decreases k,
{
    if k <= 0 { m } else { sip(drain(m, d, k - 1), d) }
}

// After k hours, tank a (losing 2 per hour) still holds more than tank b (losing 3 per hour).
spec fn fuller(a: int, b: int, k: int) -> bool {
    drain(a, 2, k) > drain(b, 3, k)
}

// After k hours of losing 7 per hour, a tank that started with m does not hold exactly 13.
spec fn lucky(m: int, k: int) -> bool {
    drain(m, 7, k) != 13
}

// ==== Part R ==================================================================================

// R1 · a recursive spec fn unfolds ONE level for each call that appears. A call that only an
// unfolding produced stays folded. An assert that mentions it changes the CONTEXT: one more level.
proof fn r1_unfold(m: int)
    requires
        m >= 10,
    ensures
        drain(m, 5, 2) == m - 10,
{
    // ? assert(drain(m, 5, 2) == sip(drain(m, 5, 1), 5));
    // ? assert(drain(m, 5, 1) == m - 5);
    assert(drain(m, 5, 0) == m);  // ◀ R1
    assert(drain(m, 5, 1) == m - 5);  // ◀ R1
}

// R2 · INDUCTION on the number of steps. The self-call at k - 1 changes the CONTEXT: the lemma's
// own `ensures` for one hour less becomes known, and one unfolding of drain adds the last hour.
proof fn r2_in_range(m: int, d: int, k: int)
    requires
        0 <= m,
        0 <= d,
    ensures
        0 <= drain(m, d, k) <= m,
    decreases k,
{
    if k > 0 {
        // ? assert(drain(m, d, k) <= m);
        r2_in_range(m, d, k - 1);  // ◀ R2
    }
}

// R3 · induction from a start that is not 0: "whatever holds at hour k still holds at every later
// hour j". k stays fixed, j comes down to k, and `decreases j` allows the self-call.
proof fn r3_stays_empty(m: int, d: int, k: int, j: int)
    requires
        0 <= d,
        0 <= k <= j,
        drain(m, d, k) == 0,
    ensures
        drain(m, d, j) == 0,
    decreases j,
{
    // ? r3_stays_empty(m, d, k, j - 1);
    if k < j {
        r3_stays_empty(m, d, k, j - 1);  // ◀ R3
    }
}

// R4 · a `forall` in the CONTEXT is used only at terms that match its trigger, here
// fuller(a, b, _). A goal about the levels themselves mentions no such term. The assert names one:
// it is an instance of the forall, and one unfolding of it is the goal.
proof fn r4_now(a: int, b: int)
    requires
        forall|k: int| k >= 0 ==> #[trigger] fuller(a, b, k),
    ensures
        a > b,
{
    // ? assert(a > b);
    assert(fuller(a, b, 0));  // ◀ R4
}

// R5 · a `forall` GOAL whose every instance needs a lemma: `assert forall|k| R(k) implies P(k) by
// { … }`. In the block k is an arbitrary value with R(k). The lemma call there is for that k.
proof fn r5_all_hours(m: int)
    requires
        0 <= m < 13,
    ensures
        forall|k: int| k >= 0 ==> #[trigger] lucky(m, k),
{
    // ? assert(forall|k: int| k >= 0 ==> #[trigger] lucky(m, k));
    assert forall|k: int| k >= 0 implies #[trigger] lucky(m, k) by {
        r2_in_range(m, 7, k);  // ◀ R5
    }
}

// R6 · an exec step that mirrors a spec step on pairs. (level, litres lost so far) after one hour
// is the spec fn leak. The caller learns only the `ensures`: it is what ties the two together.
// A pair of i64 is not a pair of int, so cast the parts: (r.0 as int, r.1 as int).
spec fn leak(c: (int, int), d: int) -> (int, int) {
    (sip(c.0, d), c.1 + c.0 - sip(c.0, d))
}

fn leak_exec(m: i64, lost: i64) -> (r: (i64, i64))
    requires
        0 <= m <= 1000,
        0 <= lost <= 1000,
    ensures
        (r.0 as int, r.1 as int) == leak((m as int, lost as int), 7),  // ◀ R6
{
    let n = if m < 7 { 0 } else { m - 7 };
    (n, lost + (m - n))
}

fn r6_caller() -> (r: (i64, i64))
    ensures
        r.0 == 13,
        r.1 == 7,
{
    leak_exec(20, 0)
}

// R7 · a bool that decides a forall, `ensures b == (forall …)`. `return false` changes the GOAL:
// the forall must be false, so the verifier needs one k where it fails. An assert that mentions the
// trigger term at that k supplies it.
fn r7_starts_at_13(m: i64) -> (b: bool)
    requires
        0 <= m <= 13,
    ensures
        b == (forall|k: int| k >= 0 ==> #[trigger] lucky(m as int, k)),
{
    if m == 13 {
        assert(!lucky(m as int, 0));  // ◀ R7
        return false;
    }
    proof {
        r5_all_hours(m as int);
    }
    true
}

// R8 · a GHOST COUNTER. The loop has no exec counter, but its invariant talks about "after k
// hours". `let ghost mut k` is a proof-only variable, changed in a proof block. It changes the
// GOAL LIST: invariants may use k. Two of them turn k into an overflow bound: the sum grows by at
// most 1000 per hour, and there are at most m0 hours, because every hour costs the level at least 1.
fn r8_litre_hours(m0: i64) -> (t: i64)
    requires
        0 <= m0 <= 1000,
    ensures
        0 <= t <= 1_000_000,
{
    let mut m = m0;
    let mut t: i64 = 0;
    let ghost mut k: int = 0;
    while m > 0
        invariant
            0 <= m <= m0 <= 1000,
            k + m <= m0,  // ◀ R8
            0 <= t <= 1000 * k,  // ◀ R8
        decreases m,
    {
        t = t + m;
        m = if m < 7 { 0 } else { m - 7 };
        proof { k = k + 1; }  // ◀ R8
    }
    t
}

// ==== Part W ==================================================================================

// W1 · R3 + R5 + R7 + R8: decide a claim about ALL hours with a loop that ends. Simulate hour by
// hour until the tank is empty. Hours before k: checked, an invariant. Hours from k on: nothing
// changes any more (R3).
fn w1_never_13(m0: i64) -> (b: bool)
    requires
        0 <= m0 <= 1000,
    ensures
        b == (forall|k: int| k >= 0 ==> #[trigger] lucky(m0 as int, k)),
{
    let mut m = m0;
    let ghost mut k: int = 0;
    while m > 0
        invariant
            k >= 0,
            0 <= m <= 1000,
            m == drain(m0 as int, 7, k),  // ◀ W1
            forall|j: int| 0 <= j < k ==> #[trigger] lucky(m0 as int, j),  // ◀ W1
        decreases m,
    {
        if m == 13 {
            assert(!lucky(m0 as int, k));  // ◀ W1
            return false;
        }
        m = if m < 7 { 0 } else { m - 7 };
        proof { k = k + 1; }
    }
    // ? assert(forall|j: int| j >= 0 ==> #[trigger] lucky(m0 as int, j));
    assert forall|j: int| j >= 0 implies #[trigger] lucky(m0 as int, j) by {
        if j >= k {
            r3_stays_empty(m0 as int, 7, k, j);  // ◀ W1
        }
    }
    true
}

// W2 · R4 + R5: from one forall to another. What is known at hour i is used for the goal at hour k,
// and i need not be k. fuller_later(a, b, k) speaks about the hour after hour k.
spec fn fuller_later(a: int, b: int, k: int) -> bool {
    drain(a, 2, k + 1) > drain(b, 3, k + 1)
}

proof fn w2_other_hour(a: int, b: int)
    requires
        forall|k: int| k >= 0 ==> #[trigger] fuller(a, b, k),
    ensures
        forall|k: int| k >= 0 ==> #[trigger] fuller_later(a, b, k),
{
    // ? assert(forall|k: int| k >= 0 ==> #[trigger] fuller_later(a, b, k));
    assert forall|k: int| k >= 0 implies #[trigger] fuller_later(a, b, k) by {
        // ? assert(fuller(a, b, k));
        assert(fuller(a, b, k + 1));  // ◀ W2
    }
}

} // verus!
