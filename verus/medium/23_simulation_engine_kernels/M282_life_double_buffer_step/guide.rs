/* Guide for M282 (Game of Life step into a second buffer).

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
  - From a terminal: `tools/check-file verus/medium/23_simulation_engine_kernels/M282_life_double_buffer_step/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M282` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a training diary: no grid whose
width is a variable, no rule on 8 neighbours).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, Vec and v@, spec fn,
proof fn, int arithmetic in spec code).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A training diary: s[d] is the distance (km) run on day d, one entry per day.
// km(s, d) is that distance, and 0 for every day before or after the diary.
spec fn km(s: Seq<u8>, d: int) -> int {
    if 0 <= d < s.len() { s[d] as int } else { 0 }
}

// The distance run on the day before d and the day after d together.
spec fn around(s: Seq<u8>, d: int) -> int {
    km(s, d - 1) + km(s, d + 1)
}

// ==== Part R ==================================================================================

// R1 · `assert(F) by (nonlinear_arith) requires A;` changes the GOAL LIST, then the CONTEXT. Verus
// does not multiply inequalities by itself. In this block it does, but it sees only the facts A:
// each A is first a goal at this point, then F is proved from them, and afterwards F is known.
// Crates of n bottles stand in a row: crate p comes before crate q, so it also starts before it.
proof fn r1_crates(p: int, q: int, n: int)
    requires
        0 <= p < q,
        1 <= n,
    ensures
        0 <= p * n < q * n,
{
    // ? assert(p * n < q * n);
    // ? assert(0 <= p * n < q * n) by (nonlinear_arith);
    assert(0 <= p * n < q * n) by (nonlinear_arith) requires 0 <= p < q, 1 <= n;  // ◀ R1
}

// R2 · a bound below the Vec's length changes the CONTEXT for the two GOALS of the exec line
// `v[p * n]`: the `*` must not overflow, and the index must be in range. (The exercise's index has a
// third, the `+`.) A Vec's length is a usize, so "the index is below v.len()" pays for all of them.
fn r2_first_bottle(v: &Vec<u8>, q: usize, n: usize, p: usize) -> (x: u8)
    requires
        v.len() == q * n,
        p < q,
        1 <= n,
    ensures
        x == v[p * n],
{
    proof { r1_crates(p as int, q as int, n as int); }  // ◀ R2
    // ? assert(p * n < v.len());
    v[p * n]
}

// R3 · a guarded read changes the CONTEXT: after the two early returns, d is a real day. The day
// number is SIGNED, because the day before day 0 is day -1; `d as usize` keeps its value once
// 0 <= d is known. The `ensures` says that the exec fn returns the spec fn's value (exec code
// cannot call a spec fn).
fn r3_km(s: &Vec<u8>, d: i64) -> (x: u8)
    requires
        s.len() <= 1000,
    ensures
        x == km(s@, d as int),
{
    if d < 0 { return 0; }  // ◀ R3
    if d >= s.len() as i64 { return 0; }  // ◀ R3
    s[d as usize]
}

fn r3_day_before(s: &Vec<u8>, d: usize) -> (x: u8)
    requires
        s.len() <= 1000,
        d < s.len(),
    ensures
        x == km(s@, d - 1),
{
    // ? let bad = d - 1;
    r3_km(s, d as i64 - 1)
}

// R4 · `v.set(k, x)` through a `&mut Vec` changes the CONTEXT: the length stays, entry k is x, and
// every other entry is what it was. In `ensures`, old(v) is v at the start and final(v) is v at the
// return.
fn r4_correct(v: &mut Vec<u8>, k: usize, x: u8)
    requires
        k < old(v).len(),
    ensures
        final(v).len() == old(v).len(),
        final(v)[k as int] == x,
        forall|m: int| 0 <= m < old(v).len() && m != k ==> final(v)[m] == old(v)[m],
{
    v.set(k, x);  // ◀ R4
    // ? assert(forall|m: int| k < m < v.len() ==> v[m] == old(v)[m]);
    // ? assert(forall|m: int| 0 <= m < v.len() ==> v[m] == old(v)[m]);
}

// R5 · two nested loops change the GOAL LIST: each has its own invariant. The outer one covers the
// finished weeks (a < i), the inner one the days of week i done so far (b < j). At j == 7 the two
// together are the outer invariant for i + 1. `requires`, the outer invariant and i < weeks are NOT
// known in the inner loop: restate what it needs. (The finished weeks need no line in the inner
// loop here, because the loops only read v. In W2 they do.)
fn r5_no_long_run(v: &Vec<u8>, weeks: usize) -> (ok: bool)
    requires
        v.len() == weeks * 7,
    ensures
        ok ==> forall|a: int, b: int| 0 <= a < weeks && 0 <= b < 7 ==> #[trigger] v[a * 7 + b] <= 42,
{
    for i in 0..weeks
        invariant
            v.len() == weeks * 7,
            forall|a: int, b: int| 0 <= a < i && 0 <= b < 7 ==> #[trigger] v[a * 7 + b] <= 42,  // ◀ R5
    {
        for j in 0..7usize
            invariant
                v.len() == weeks * 7,  // ◀ R5
                i < weeks,  // ◀ R5
                forall|b: int| 0 <= b < j ==> #[trigger] v[i * 7 + b] <= 42,  // ◀ R5
        {
            if v[i * 7 + j] > 42 {
                return false;
            }
        }
    }
    true
}

// R6 · `assert forall|a: int| P implies Q by { … }` changes the CONTEXT: inside the braces `a` is
// arbitrary and P is known; prove Q for this one `a` there, with whatever lemma it needs.
// Afterwards the whole forall is known. The #[trigger] term is the one the goal will read. Here the
// attribute is needed: Verus finds no trigger in `v[p * n]` by itself.
proof fn r6_first_bottles(v: Seq<u8>, q: int, n: int)
    requires
        1 <= n,
        v.len() == q * n,
        forall|m: int| 0 <= m < v.len() ==> v[m] <= 42,
    ensures
        forall|p: int| 0 <= p < q ==> #[trigger] v[p * n] <= 42,
{
    assert forall|p: int| 0 <= p < q implies #[trigger] v[p * n] <= 42 by {
        // ? assert(v[p * n] <= 42);
        r1_crates(p, q, n);  // ◀ R6
    }
    // ? assert(forall|p: int| 0 <= p < q ==> v[p * n] <= 42);
}

// ==== Part W ==================================================================================

// W1 · R3 + R4: from one buffer into a second one. For every day, write the distance of the days
// around it. s is shared (&) and only read; out is exclusive (&mut), and its old entries do not
// matter. The loop changes out, so even its length must be in the invariant.
fn w1_around(s: &Vec<u8>, out: &mut Vec<u16>)
    requires
        s.len() <= 1000,
        old(out).len() == s.len(),
    ensures
        final(out).len() == s.len(),
        forall|d: int| 0 <= d < s.len() ==> #[trigger] final(out)[d] == around(s@, d),
{
    for i in 0..s.len()
        invariant
            s.len() <= 1000,
            out.len() == s.len(),  // ◀ W1
            forall|d: int| 0 <= d < i ==> #[trigger] out[d] == around(s@, d),  // ◀ W1
    {
        let d = i as i64;
        let x = r3_km(s, d - 1) as u16 + r3_km(s, d + 1) as u16;
        out.set(i, x);  // ◀ W1
    }
}

// W2 · R4 + R5: fill a table of weeks, 7 entries each: the entry of week a, day b is b if the week is
// even and 0 if it is odd. The width is the literal 7, so the index a * 7 + b is linear, and the
// verifier sees by itself that the write hits no entry written before.
fn w2_plan(t: &mut Vec<u8>, weeks: usize)
    requires
        old(t).len() == weeks * 7,
    ensures
        final(t).len() == weeks * 7,
        forall|a: int, b: int| 0 <= a < weeks && 0 <= b < 7 ==>
            #[trigger] final(t)[a * 7 + b] == if a % 2 == 0 { b } else { 0 },
{
    for i in 0..weeks
        invariant
            t.len() == weeks * 7,
            forall|a: int, b: int| 0 <= a < i && 0 <= b < 7 ==>
                #[trigger] t[a * 7 + b] == if a % 2 == 0 { b } else { 0 },
    {
        for j in 0..7usize
            invariant
                i < weeks,
                t.len() == weeks * 7,
                forall|a: int, b: int| 0 <= a < i && 0 <= b < 7 ==> #[trigger] t[a * 7 + b] == if a % 2 == 0 { b } else { 0 },  // ◀ W2
                forall|b: int| 0 <= b < j ==> #[trigger] t[i * 7 + b] == if i % 2 == 0 { b } else { 0 },  // ◀ W2
        {
            t.set(i * 7 + j, if i % 2 == 0 { j as u8 } else { 0 });
            // ? assert(t[i * 7 + j] == if i % 2 == 0 { j as int } else { 0 });
        }
    }
}

// The index question behind W2: week a comes before week i, so is entry (a, b) stored before entry
// (i, j)? With the width 7 the verifier knows it. With a width n that is a variable it does not.
proof fn w2_earlier_week(a: int, b: int, i: int, j: int, n: int)
    requires
        0 <= a < i,
        0 <= b < 7,
        7 <= n,
        0 <= j,
{
    // ? assert(a * 7 + b < i * 7 + j);
    // ? assert(a * n + b < i * n + j);
}

} // verus!
