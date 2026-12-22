/* Guide for M262 (Differential-drive odometry from wrapping encoders).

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
  - From a terminal: `tools/check-file verus/medium/22_robot_control_software/M262_wheel_odometry_wrapping_encoders/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M262` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on an object that is not the exercise's (a meter that only counts up).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, u8/u16/i64, Vec and v@,
spec fn, int arithmetic in spec code).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// meter(c, t): c[k] is reading k of an 8-bit meter that only counts up and wraps from 255 to 0;
// t[k] is the true count, an int that never wraps. The meter moves by less than 0x100 = 2^8
// between two readings.
spec fn meter(c: Seq<u8>, t: Seq<int>) -> bool {
    &&& t.len() == c.len()
    &&& forall|k: int| 0 <= k < c.len() ==> {
            &&& #[trigger] c[k] == t[k] % 0x100
            &&& k >= 1 ==> 0 <= t[k] - t[k - 1] < 0x100
        }
}

// ==== Part R ==================================================================================

// R1 · a `forall` with trigger `c[k]` in `requires` changes the CONTEXT only at the indices that
// appear: what it says about index i becomes known once the code (or an assert) reads c[i].
// Facts about the ghost t[i] come along with it.
fn r1_fire(c: &Vec<u8>, i: usize, Ghost(t): Ghost<Seq<int>>)
    requires
        1 <= i < c.len(),
        meter(c@, t),
    ensures
        0 <= t[i as int] - t[i - 1] < 0x100,
{
    let x = c[i];  // ◀ R1
    // ? assert(x == t[i as int] % 0x100);
    // ? assert(x == t[i as int]);
}

// R2 · a signed step from two wrapped readings. `cur.wrapping_sub(prev)` is the true difference
// mod 2^8, a value in 0 .. 0x100. Under the half-range window a negative difference lands in the
// upper half, so subtracting 0x100 there changes the CONTEXT from "equal mod 2^8" to "equal".
fn r2_signed(prev: u8, cur: u8, Ghost(tp): Ghost<int>, Ghost(tc): Ghost<int>) -> (d: i64)
    requires
        prev == tp % 0x100,
        cur == tc % 0x100,
        -0x80 < tc - tp < 0x80,  // ◀ R2
    ensures
        d == tc - tp,
{
    // ? let bad: u8 = cur - prev;
    // ? assert(cur as int - prev as int == tc - tp);
    let u = cur.wrapping_sub(prev);
    // ? assert(u == (tc - tp) % 0x100);
    let mut d = u as i64;
    if u >= 0x80 {
        d = d - 0x100;  // ◀ R2
    }
    d
}

// R3 · a helper fn with a ghost argument. A call `f(x, Ghost(e))` changes the GOAL LIST (f's
// `requires` with e put in) and then the CONTEXT (f's `ensures`, and nothing else from f's body).
fn r3_halve(c: u32, Ghost(t): Ghost<int>) -> (h: u32)
    requires
        c == 2 * t,
    ensures h == t,  // ◀ R3
{
    c / 2
}

fn r3_call(c: u32, Ghost(t): Ghost<int>) -> (r: u32)
    requires
        c == 2 * t,
        c <= 1000,
    ensures
        r == t + 1,
{
    // ? let bad = r3_halve(c + 2, Ghost(t));
    r3_halve(c + 2, Ghost(t + 1))
}

// R4 · a telescoping sum. The loop adds the differences h[i] - h[i - 1]; the invariant names their
// sum without any recursive spec fn, "last entry seen minus the first", and changes the GOAL LIST:
// each pass must turn h[i - 1] - h[0] into h[i] - h[0]. The loop starts at i = 1, so the last
// entry seen is h[i - 1].
fn r4_telescope(h: &Vec<u16>) -> (acc: i64)
    requires
        1 <= h.len(),  // ◀ R4
    ensures
        acc == h[h.len() - 1] - h[0],
{
    let mut acc: i64 = 0;
    for i in 1..h.len()
        invariant
            acc == h[i - 1] - h[0],  // ◀ R4
    {
        acc = acc + (h[i] as i64 - h[i - 1] as i64);
        // ? assert(acc == h[i as int] - h[0]);
    }
    acc
}

// R5 · a two-sided bound on a signed total changes the GOAL LIST: it is proved for each pass, and
// in exchange the next `+` stays inside i64. A bound of the form literal * i is linear, so the
// verifier proves it without help. A signed total can leave the range at either end.
fn r5_bound(v: &Vec<i8>) -> (acc: i64)
    requires
        v.len() <= 1000,
    ensures
        -0x80 * v.len() <= acc <= 0x80 * v.len(),
{
    let mut acc: i64 = 0;
    for i in 0..v.len()
        invariant
            v.len() <= 1000,  // ◀ R5
            -0x80 * i <= acc,  // ◀ R5
            acc <= 0x80 * i,  // ◀ R5
    {
        acc = acc + v[i] as i64;
    }
    acc
}

// R6 · loop isolation: inside a loop the function's `requires` are NOT known. A model predicate
// restated in the invariant is back in the CONTEXT of every pass (it mentions nothing the loop
// changes, so keeping it costs nothing).
fn r6_restate(c: &Vec<u8>, Ghost(t): Ghost<Seq<int>>)
    requires
        meter(c@, t),
{
    for i in 1..c.len()
        invariant
            meter(c@, t),  // ◀ R6
    {
        let x = c[i];
        assert(x == t[i as int] % 0x100);
    }
}

// ==== Part W ==================================================================================

// W1 · R1 + R4 + R5 + R6: the total count of the up-only meter over a whole log of readings.
//   invariant: the model restated (R6), the total as "last true count seen minus the first" (R4),
//   and a bound for the next `+` (R5); body: one wrapped difference, exact because the meter only
//   counts up by less than 2^8 (no sign to recover, unlike R2).
fn w1_total(c: &Vec<u8>, Ghost(t): Ghost<Seq<int>>) -> (acc: u64)
    requires
        1 <= c.len() <= 1000,
        meter(c@, t),
    ensures
        acc == t.last() - t[0],
{
    let mut acc: u64 = 0;
    for i in 1..c.len()
        invariant
            c.len() <= 1000,
            meter(c@, t),  // ◀ W1
            acc == t[i - 1] - t[0],  // ◀ W1
            acc <= 0x100 * i,  // ◀ W1
    {
        // ? assert(c[i as int] - c[i - 1] == t[i as int] - t[i - 1]);
        let d = c[i].wrapping_sub(c[i - 1]);
        // ? assert(d == t[i as int] - t[i - 1]);
        acc = acc + d as u64;
    }
    // ? assert(acc == c[c.len() - 1] - c[0]);
    acc
}

} // verus!
