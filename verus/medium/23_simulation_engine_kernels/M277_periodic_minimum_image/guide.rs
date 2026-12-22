/* Guide for M277 (Periodic box: wrap and minimum image).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). Other probes are broken alternatives that show
    an error on purpose.
  - When a postcondition or precondition fails, the ✔/✘ tree under the error (--expand-errors)
    shows which part the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/medium/23_simulation_engine_kernels/M277_periodic_minimum_image/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M277` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a ring of slots, a timetable).
Assumed: Verus basics (fn, requires/ensures, i32/i64, `as int`, spec fn, proof fn, if in exec and
proof code, forall and exists in spec code).
*/
use vstd::prelude::*;
use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_fundamental_div_mod_converse_mod};

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A bus timetable: bus number k leaves at minute first + k * gap. Buses run every `gap` minutes and
// always have: k is any integer, also a negative one.
spec fn leaves(first: int, gap: int, k: int) -> int {
    first + k * gap
}

// ==== Part R ==================================================================================

// R1 · exec `x % d` on a signed type is NOT the spec's `x % d`. Exec `%` takes the sign of x
// (-7 % 5 is -2); in spec code the result is always in 0 .. d (-7 % 5 is 3). After the exec line the
// CONTEXT says what the result is, by the sign of x: for x > 0 it is the spec's x % d, for x < 0 it
// is -((-x) % d). At x == 0 both are 0, but Verus sees that only when x == 0 is singled out.
fn r1_positive(x: i32, d: i32) -> (m: i32)
    requires
        d > 0,
        x > 0,  // ◀ R1
    ensures
        m == x as int % d as int,
{
    x % d
}

fn r1_any_sign(x: i32, d: i32)
    requires
        d > 0,
{
    let m = x % d;
    // ? assert(-d < m < d);
    // ? assert(x < 0 ==> m == -((-x) % (d as int)));
    // ? assert(x >= 0 ==> m == x as int % d as int);
    // ? assert(x == 0 ==> m == x as int % d as int);
}

// R2 · `lemma_fundamental_div_mod(x, d);` (vstd, requires d != 0) changes the CONTEXT: afterwards
// x == d * (x / d) + x % d is known. For a variable d Verus knows by itself only 0 <= x % d < d. The
// arguments are ints, and x may be negative.
proof fn r2_split(x: int, d: int)
    requires
        d > 0,
    ensures
        d * (x / d) <= x,
{
    // ? assert(0 <= x % d < d);
    lemma_fundamental_div_mod(x, d);  // ◀ R2
}

// R3 · `lemma_fundamental_div_mod_converse_mod(x, d, q, r);` changes the CONTEXT in the other
// direction. YOU name a quotient q and a remainder r. Its `requires` become goals: 0 <= r < d and
// x == q * d + r. Afterwards r == x % d is known: only one r in 0 .. d fits.
proof fn r3_name_it(x: int, d: int, q: int, r: int)
    requires
        0 <= r < d,
        x == q * d + r,
    ensures
        x % d == r,
{
    // ? lemma_fundamental_div_mod_converse_mod(x, d, q, r - d);
    lemma_fundamental_div_mod_converse_mod(x, d, q, r);  // ◀ R3
}

// R4 · `assert((a + b) * d == a * d + b * d) by (nonlinear_arith);` changes the CONTEXT. For Verus a
// product of two unknowns is one opaque number: it does not multiply out a sum by itself. After the
// step, what is left is linear in a * d and b * d.
proof fn r4_multiply_out(a: int, b: int, d: int, t: int)
    requires
        t == a * d,
    ensures
        t + b * d == (a + b) * d,
{
    // ? assert(a * d == d * a);
    assert((a + b) * d == a * d + b * d) by (nonlinear_arith);  // ◀ R4
}

// R5 · `assert(F) by (nonlinear_arith) requires A;` changes the CONTEXT: F is known afterwards. F is
// proved from A ALONE, so every bound that F needs is listed there, and each one is a goal first.
// Verus does not multiply an inequality by itself: n >= 1 does not give n * p >= p.
proof fn r5_at_least_one(n: int, p: int)
    requires
        n >= 1,
        p >= 0,
    ensures
        n * p >= p,
{
    // ? assert(n * p >= p);
    // ? assert(n * p >= p) by (nonlinear_arith) requires p >= 0;
    assert(n * p >= p) by (nonlinear_arith) requires n >= 1, p >= 0;  // ◀ R5
}

// The same holds for an equation: when n is a name for a sum, multiplying out n * d (R4) needs the
// fact n == a + b in that list.
proof fn r5_named_sum(n: int, a: int, b: int, d: int)
    requires
        n == a + b,
    ensures
        n * d == a * d + b * d,
{
    // ? assert(n * d == a * d + b * d) by (nonlinear_arith);
    assert(n * d == a * d + b * d) by (nonlinear_arith) requires n == a + b;  // ◀ R5
}

// R6 · a GOAL `exists|k| t == #[trigger] leaves(first, gap, k)` needs a witness, and the verifier does
// not search for one. It tries only the values w for which a term leaves(first, gap, w) already
// appears. An assert about that term proves the fact for your w and makes the term appear.
proof fn r6_witness(first: int, gap: int, t: int)
    requires
        t == first + 3 * gap,
    ensures
        exists|k: int| t == #[trigger] leaves(first, gap, k),
{
    assert(t == leaves(first, gap, 3));  // ◀ R6
}

// R7 · `assert forall|k: int| A(k) implies B(k) by { … }` changes the GOAL: inside the block k is one
// arbitrary int, A(k) is known and B(k) is the goal. So the block can hold steps about this k, and an
// `if` can split on it. Afterwards the whole forall is known. With no condition A, write
// `assert forall|k: int| B(k) by { … }`. Here: only bus 0 leaves at minute `first`.
proof fn r7_every_k(first: int, gap: int)
    requires
        gap >= 1,
    ensures
        forall|k: int| k != 0 ==> #[trigger] leaves(first, gap, k) != first,
{
    assert forall|k: int| k != 0 implies #[trigger] leaves(first, gap, k) != first by {
        // ? assert(k * gap != 0);
        if k >= 1 {
            assert(k * gap >= gap) by (nonlinear_arith) requires k >= 1, gap >= 1;  // ◀ R7
        } else {
            // ? assert(k <= -1);
            assert(k * gap <= -gap) by (nonlinear_arith) requires k <= -1, gap >= 1;  // ◀ R7
        }
    }
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3 + R4: the slot before x - that is, (x - 1) % d - in a ring of d slots, for x > 0.
//   x == d * q + m (R1, R2). When m == 0 the slot before is d - 1, one lap earlier: quotient q - 1.
fn w1_slot_before(x: i32, d: i32) -> (r: i32)
    requires
        x > 0,
        d > 0,
    ensures
        r == (x - 1) % (d as int),
{
    let m = x % d;
    let r = if m == 0 { d - 1 } else { m - 1 };
    proof {
        let q = x as int / d as int;
        lemma_fundamental_div_mod(x as int, d as int);  // ◀ W1
        assert((q - 1) * d == q * d - d) by (nonlinear_arith);  // ◀ W1
        let k = if m == 0 { q - 1 } else { q };
        // ? assert(x - 1 == q * d + r);
        // ? assert(x - 1 == k * d + r);
        lemma_fundamental_div_mod_converse_mod(x - 1, d as int, k, r as int);  // ◀ W1
    }
    r
}

// W2 · R1 + R2 + R6: the last bus that has left by minute now, for now > first. The witness is computed
//   from the inputs: with q = (now - first) / gap, the lemma says how q * gap, now and r are related.
fn w2_last_bus(first: i32, gap: i32, now: i32) -> (r: i32)
    requires
        0 <= first < now,
        gap > 0,
    ensures
        r <= now < r + gap,
        exists|k: int| r == #[trigger] leaves(first as int, gap as int, k),
{
    let r = now - (now - first) % gap;
    proof {
        let q = (now - first) / (gap as int);
        // ? assert(exists|k: int| r == #[trigger] leaves(first as int, gap as int, k));
        lemma_fundamental_div_mod(now - first, gap as int);  // ◀ W2
        assert(r == leaves(first as int, gap as int, q));  // ◀ W2
    }
    r
}

} // verus!
