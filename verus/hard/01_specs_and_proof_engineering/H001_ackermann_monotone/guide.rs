/* Guide for H001 (Ackermann monotonicity).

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
  - From a terminal: `tools/check-file verus/hard/01_specs_and_proof_engineering/H001_ackermann_monotone/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H001` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no ack, no pow2).
Assumed: Verus basics (spec fn with decreases, proof fn, requires/ensures, assert, a lemma call),
a lexicographic `decreases m, n` on a lemma, induction hypotheses as recursive calls, a lemma call
at a spec-fn value, and unfolding one more level with an assert (M007).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// trip(n) = 3 * n, written as a recursion so that the verifier does not see it as arithmetic:
// it unfolds trip(n + 1) to trip(n) + 3 by itself, but trip(x + y) or trip(x) <= trip(y) for
// symbolic x, y needs a lemma.
pub open spec fn trip(n: nat) -> nat
    decreases n,
{
    if n == 0 { 0 } else { trip((n - 1) as nat) + 3 }
}

// nest(n) = 3^n: trip applied n times to 1. Its recursive call sits INSIDE a call of trip, so
// facts about nest(n) come from facts about trip at the nested argument nest(n - 1).
pub open spec fn nest(n: nat) -> nat
    decreases n,
{
    if n == 0 { 1 } else { trip(nest((n - 1) as nat)) }
}

// trip grows past its argument: n >= 1 ==> trip(n) > n, by induction on n.
proof fn lemma_trip_gt(n: nat)
    requires
        n >= 1,
    ensures
        trip(n) > n,
    decreases n,
{
    if n > 1 {
        lemma_trip_gt((n - 1) as nat);
    }
}

// ==== Part R ==================================================================================

// R1 · an induction on the UPPER END of an interval: `requires a < b` with `decreases b`. The
// recursive call at (a, b - 1) is the induction hypothesis, and its `requires a < b - 1` is a
// GOAL at the call: open that case with `if a < b - 1`. The case a == b - 1 is one unfolding.
proof fn r1_trip_lt(a: nat, b: nat)
    requires
        a < b,
    ensures
        trip(a) < trip(b),
    decreases b,
{
    // ? r1_trip_lt(a, (b - 1) as nat);
    if a < b - 1 {
        r1_trip_lt(a, (b - 1) as nat);  // ◀ R1
    }
}

// R2 · a non-strict fact from a strict lemma: a call adds the callee's `requires` to the GOAL
// LIST, so a strict lemma (requires a < b) cannot be called when a == b may hold. Split: call it
// under `if a < b`; in the case a == b the goal holds as it stands.
proof fn r2_trip_le(a: nat, b: nat)
    requires
        a <= b,
    ensures
        trip(a) <= trip(b),
{
    // ? r1_trip_lt(a, b);
    if a < b {
        r1_trip_lt(a, b);  // ◀ R2
    }
}

// R3 · a lemma at a nested argument: r1_trip_lt(b, trip(b)) compares trip at b and at the spec
// value trip(b). Its `requires b < trip(b)` is a GOAL about that value, which another lemma
// supplies first: each call changes the CONTEXT for the calls after it.
proof fn r3_nested(b: nat)
    requires
        b >= 1,
    ensures
        trip(b) < trip(trip(b)),
{
    // ? assert(b < trip(b));
    lemma_trip_gt(b);  // ◀ R3
    r1_trip_lt(b, trip(b));  // ◀ R3
}

// R4 · lemma call order. A call adds the callee's ensures to the CONTEXT; the text order of the
// lemmas does not matter. Lemmas that call each other in a cycle are one recursion: Verus accepts
// it only with a `decreases` on each of them that every call in the cycle lowers, and without
// one it stops before verifying anything. Here no cycle is needed: prove lemmas bottom-up, each
// one calling only lemmas below it.
proof fn r4_low(n: nat)
    ensures
        trip(n) >= n,
{
    // ? r4_high(n);
    if n >= 1 {
        lemma_trip_gt(n);  // ◀ R4
    }
}

proof fn r4_high(n: nat)
    ensures
        trip(n) <= trip(trip(n)),
{
    r4_low(n);  // ◀ R4
    r2_trip_le(n, trip(n));
}

// R5 · unfolding at literals is a CHAIN of asserts: each `assert(f(k) == v);` unfolds f(k) one
// level, to an expression in f(k - 1), and needs f(k - 1)'s value already known. So the chain
// starts at f(0) and climbs; the last level then unfolds by itself inside the goal.
proof fn r5_chain()
    ensures
        trip(3) == 9,
{
    // ? assert(trip(3) == trip(2) + 3);
    assert(trip(0) == 0);  // ◀ R5
    assert(trip(1) == 3);  // ◀ R5
    assert(trip(2) == 6);  // ◀ R5
}

// ==== Part W ==================================================================================

// W1 · induction hypothesis + R3: nest(n) > n. nest(n) unfolds to trip(x) with x = nest(n - 1).
// The hypothesis gives x > n - 1, so x >= 1, which is the requires of lemma_trip_gt at the
// nested argument x; that call gives trip(x) > x >= n.
proof fn w1_nest_gt(n: nat)
    ensures
        nest(n) > n,
    decreases n,
{
    if n > 0 {
        w1_nest_gt((n - 1) as nat);  // ◀ W1
        // ? assert(nest(n) > n);
        lemma_trip_gt(nest((n - 1) as nat));  // ◀ W1
    }
}

// W2 · W1 + R2: trip(n + 1) <= nest(n + 1). The right side unfolds to trip(nest(n)), so the goal
// compares trip at n + 1 and at the nested argument nest(n): the non-strict lemma there, once
// W1 has given n + 1 <= nest(n).
proof fn w2_compare(n: nat)
    ensures
        trip(n + 1) <= nest(n + 1),
{
    w1_nest_gt(n);  // ◀ W2
    r2_trip_le(n + 1, nest(n));  // ◀ W2
}

} // verus!
