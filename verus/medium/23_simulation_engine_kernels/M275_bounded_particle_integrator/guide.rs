/* Guide for M275 (Bounded particle: no overflow over any number of steps).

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
  - From a terminal: `tools/check-file verus/medium/23_simulation_engine_kernels/M275_bounded_particle_integrator/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M275` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on an object that is not the exercise's (a heating pad, no walls).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, i32, Vec and v@, spec fn,
proof fn, int arithmetic in spec code).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A heating pad. Its temperature t (relative to the room, Q8.8: one unit is 1/0x100 degree) stays in
// -T_MAX ..= T_MAX. In each tick the heater input q (negative cools) adds q / 8, and the pad loses
// t / 32 to the room.
const T_MAX: i32 = 0x6400;   // 100 degrees
const Q_MAX: i32 = 0x1_0000;

struct Pad {
    t: i32,
}

impl Pad {
    spec fn ok(self) -> bool {
        -T_MAX <= self.t <= T_MAX
    }
}

// The temperature one tick later: `/` rounds down, and the result is cut to the allowed range.
spec fn after(t: int, q: int) -> int {
    let u = t + q / 8 - t / 32;
    if u < -T_MAX { -T_MAX as int } else if u > T_MAX { T_MAX as int } else { u }
}

// The temperature after one tick per entry of qs, from t0. It peels off the LAST input.
spec fn temp(t0: int, qs: Seq<i32>) -> int
    decreases qs.len(),
{
    if qs.len() == 0 { t0 } else { after(temp(t0, qs.drop_last()), qs.last() as int) }
}

// ==== Part R ==================================================================================

// R1 · `assert((q >> k) == q / 2^k) by (bit_vector);` changes the CONTEXT. Exec `>>` on a signed
// integer rounds down, exactly like `/` in spec code, but the verifier does not connect the two: for
// it `q >> 3` is a value with no arithmetic meaning. The bit-vector solver proves the link. Exec `/`
// is no way round: on signed integers it rounds toward zero, so -1 / 8 is 0 in exec code, -1 in spec.
fn r1_eighth(q: i32) -> (r: i32)
    ensures
        r == q as int / 8,
{
    // ? let bad = q / 8; assert(bad == q as int / 8);
    // ? assert((q >> 3) == q / 8);
    assert((q >> 3) == q / 8) by (bit_vector);  // ◀ R1
    q >> 3
}

// R2 · every exec `+`, `-`, `*` adds an OVERFLOW goal to the GOAL LIST. It is proved from the bounds
// known on the operands, so BOTH operands need one. A cut or a check after the sum comes too late.
fn r2_add(t: i32, d: i32) -> (u: i32)
    requires
        -T_MAX <= t <= T_MAX,  // ◀ R2
        -0x2000 <= d <= 0x2000,  // ◀ R2
    ensures
        -T_MAX <= u <= T_MAX,
{
    let u = t + d;
    if u < -T_MAX { -T_MAX } else if u > T_MAX { T_MAX } else { u }
}

// R3 · mirroring at a limit changes the GOAL: beyond the end 100, the point y goes to 200 - y. That is
// inside 0 ..= 100 only when y overshoots by at most the whole length. In the branch the verifier
// knows y > 100 (so 200 - y < 100); the lower end needs a bound on the move d.
fn r3_mirror(x: i32, d: i32) -> (r: i32)
    requires
        0 <= x <= 100,
        0 <= d <= 1000,
        d <= 100,  // ◀ R3
    ensures
        0 <= r <= 100,
{
    let y = x + d;
    if y > 100 {
        // ? assert(y <= 200);
        200 - y
    } else {
        y
    }
}

// R4 · a `&mut` parameter with the SAME predicate in `requires` (about `old(h)`, h at the start) and in
// `ensures` (about `final(h)`, h at the return) changes the GOAL LIST: every call must keep it. In
// return the caller may call again, and again: the bound does not get worse with the number of calls.
fn r4_warm(h: &mut Pad)
    requires
        old(h).ok(),
    ensures
        final(h).t >= old(h).t,
        final(h).ok(),  // ◀ R4
{
    if h.t < T_MAX {
        h.t = h.t + 1;
    }
}

fn r4_twice(h: &mut Pad)
    requires
        old(h).ok(),
    ensures
        final(h).ok(),
{
    r4_warm(h);
    // ? assert(h.t >= old(h).t);
    // ? assert(h.t <= old(h).t + 1);
    r4_warm(h);
}

// R5 · `forall|k| 0 <= k < qs.len() ==> lo <= qs[k] <= hi` as an invariant changes the CONTEXT of the
// loop body: a `requires` is not known inside a loop, so the bound on the entries is restated. The
// body then knows it for the entry it reads.
fn r5_double(q: i32) -> (r: i32)
    requires
        -1000 <= q <= 1000,
    ensures
        r == 2 * q,
{
    2 * q
}

fn r5_all(qs: &Vec<i32>)
    requires
        forall|k: int| 0 <= k < qs.len() ==> -1000 <= #[trigger] qs[k] <= 1000,
{
    for i in 0..qs.len()
        invariant
            forall|k: int| 0 <= k < qs.len() ==> -1000 <= #[trigger] qs[k] <= 1000,  // ◀ R5
    {
        let r = r5_double(qs[i]);
        // ? assert(r <= 2000);
    }
}

// R6 · `assert(s.take(k + 1).drop_last() =~= s.take(k));` changes the CONTEXT. s.take(k) is the first
// k entries of s. A recursive spec fn that peels off the last entry turns temp(t0, s.take(k + 1))
// into one more tick after temp(t0, s.take(k + 1).drop_last()), and the verifier does not see that
// this shorter sequence is s.take(k) until `=~=` makes it compare them entry by entry.
proof fn r6_one_more(t0: int, qs: Seq<i32>, k: int)
    requires
        0 <= k < qs.len(),
    ensures
        temp(t0, qs.take(k + 1)) == after(temp(t0, qs.take(k)), qs[k] as int),
{
    // ? assert(qs.take(k + 1).last() == qs[k]);
    assert(qs.take(k + 1).drop_last() =~= qs.take(k));  // ◀ R6
}

proof fn r6_all(t0: int, qs: Seq<i32>)
    ensures
        temp(t0, qs.take(qs.len() as int)) == temp(t0, qs),
{
    assert(qs.take(qs.len() as int) =~= qs);  // ◀ R6
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R4: one tick of the pad, exactly the spec fn `after`.
//   A `by (bit_vector)` assert accepts variables, not struct fields: copy h.t into a variable first.
fn w1_tick(h: &mut Pad, q: i32)
    requires
        old(h).ok(),
        -Q_MAX <= q <= Q_MAX,
    ensures
        final(h).t == after(old(h).t as int, q as int),
        final(h).ok(),
{
    let t = h.t;
    assert((q >> 3) == q / 8) by (bit_vector);  // ◀ W1
    assert((t >> 5) == t / 32) by (bit_vector);  // ◀ W1
    let u = t + (q >> 3) - (t >> 5);
    // ? assert(-T_MAX <= u <= T_MAX);
    h.t = if u < -T_MAX { -T_MAX } else if u > T_MAX { T_MAX } else { u };
}

// W2 · W1 + R5 + R6 in a loop: the temperature after a whole trace of inputs.
//   invariant: every input is in range (R5), the pad is ok (R4), and its temperature is the spec's
//   after the first i inputs; in the body: unfold temp one tick (R6); after the loop: all of qs (R6).
fn w2_trace(h: &mut Pad, qs: &Vec<i32>)
    requires
        old(h).ok(),
        forall|k: int| 0 <= k < qs.len() ==> -Q_MAX <= #[trigger] qs[k] <= Q_MAX,
    ensures
        final(h).t == temp(old(h).t as int, qs@),
{
    for i in 0..qs.len()
        invariant
            forall|k: int| 0 <= k < qs.len() ==> -Q_MAX <= #[trigger] qs[k] <= Q_MAX,  // ◀ W2
            h.ok(),  // ◀ W2
            h.t == temp(old(h).t as int, qs@.take(i as int)),  // ◀ W2
    {
        assert(qs@.take(i + 1).drop_last() =~= qs@.take(i as int));  // ◀ W2
        w1_tick(h, qs[i]);
        // ? assert(h.t == temp(old(h).t as int, qs@.take(i + 1)));
    }
    // ? assert(h.t == temp(old(h).t as int, qs@));
    assert(qs@.take(qs.len() as int) =~= qs@);  // ◀ W2
}

} // verus!
