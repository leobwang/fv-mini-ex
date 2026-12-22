/* Guide for H151 (OctoMap-style log-odds raytrace update, all octants).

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
  - From a terminal: `tools/check-file verus/hard/22_robot_control_software/H151_logodds_raytrace_update/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus H151` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (seats in a hall, a list of doors).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, Vec with push and set, v@,
spec fn, proof fn, int arithmetic in spec code) and M270 (the first octant, one error term).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// boxes(w, t, q) = q is the number of full boxes that t items give, w items to a box.
spec fn boxes(w: int, t: int, q: int) -> bool {
    w * q <= t < w * q + w
}

// climbed(up, f0, f) = how many floors a lift has moved from f0 to f, in its direction of travel.
spec fn climbed(up: bool, f0: u32, f: int) -> int {
    if up { f - f0 } else { f0 - f }
}

// seat_no(w, r, c) = the number of seat c in row r of a hall whose rows have w seats.
spec fn seat_no(w: int, r: int, c: int) -> int {
    r * w + c
}

// What is stored for seat c in row r of a hall kept as one flat list.
spec fn seat_in(hall: Seq<u8>, w: u32, r: int, c: int) -> u8 {
    hall[seat_no(w as int, r, c)]
}

// Visit number i of a guard goes to door d: the list holds pairs (door, minute).
spec fn visit(list: Seq<(u32, u32)>, i: int, d: int) -> bool {
    0 <= i < list.len() && list[i].0 == d
}

// Door d is among the first k visits.
spec fn visited(list: Seq<(u32, u32)>, k: int, d: int) -> bool {
    exists|i: int| i < k && visit(list, i, d)
}

// ==== Part R ==================================================================================

// R1 · a direction as a branch. The difference of two u32 values may be negative, so the code asks
// for the direction first. Each branch has its own overflow GOAL, proved from what is known in that
// branch.
fn r1_ride(up: bool, f0: u32, k: u32) -> (f: u32)
    requires
        up ==> f0 + k <= 200,  // ◀ R1
        !up ==> k <= f0,  // ◀ R1
    ensures
        climbed(up, f0, f as int) == k,
{
    // ? let bad: u32 = f0 - k;
    if up { f0 + k } else { f0 - k }
}

// R2 · two inputs that swap roles. The names `long` and `short` say who is who, but inside the
// loop nothing is known about them (loop isolation): an equation in the invariant puts their
// definition back into the CONTEXT.
fn r2_roles(p: u32, q: u32)
{
    let (long, short) = if p >= q { (p, q) } else { (q, p) };
    for i in 0..long
        invariant
            (long, short) == if p >= q { (p, q) } else { (q, p) },  // ◀ R2
    {
        // ? assert(short <= long);
        let rest = if p >= q { p - i } else { q - i };
    }
}

// R3 · an error term with two variable rates, and a loop that may run zero times. b litres flow in
// per tick, a bucket holds n >= b. The window `level < n` is false when n == 0, so the invariant
// has it under `n > 0 ==>`; inside `for i in 0..n` the condition n > 0 holds by itself.
fn r3_buckets(n: u32, b: u32) -> (m: u32)
    requires
        b <= n,
    ensures
        n > 0 ==> n * m <= b * n < n * m + n,
{
    let mut m: u32 = 0;
    let mut level: u64 = 0;
    // ? assert(level < n);
    assert(b * 0 == 0 && n * 0 == 0);  // ◀ R3
    for i in 0..n
        invariant
            b <= n,
            m <= i,  // ◀ R3
            level == b * i - n * m,  // ◀ R3
            n > 0 ==> level < n,  // ◀ R3
    {
        assert(b * (i + 1) == b * i + b) by (nonlinear_arith);  // ◀ R3
        assert(n * (m + 1) == n * m + n) by (nonlinear_arith);  // ◀ R3
        level = level + b as u64;
        if level >= n as u64 {
            m = m + 1;
            level = level - n as u64;
        }
    }
    m
}

// R4 · cancel a factor in an inequality. nonlinear_arith changes the GOAL LIST: every `requires` of
// the assert is a goal here, and F is proved from them alone, so the ranges of the factors
// have to be among them.
proof fn r4_cancel(w: int, q: int, b: int, i: int)
    requires
        0 <= b,
        0 <= i < w,
        w * q <= b * i,
    ensures
        q <= b,
{
    // ? assert(q <= b);
    // ? assert(q <= b) by (nonlinear_arith) requires w * q <= b * i;
    assert(q <= b) by (nonlinear_arith) requires 0 <= b, 0 <= i < w, w * q <= b * i;  // ◀ R4
}

// The same for an equation: two multiples of w that lie in one window of width w are equal. The
// window may stay folded in a named spec fn; the step sees through it.
proof fn r4_equal(w: int, t: int, q: int, q2: int)
    requires
        boxes(w, t, q),
        boxes(w, t, q2),
    ensures
        q == q2,
{
    // ? assert(q == q2);
    // ? assert(q == q2) by (nonlinear_arith) requires boxes(w, t, q);
    assert(q == q2) by (nonlinear_arith) requires boxes(w, t, q), boxes(w, t, q2);  // ◀ R4
}

// R5 · a flat index stays in range, and two seats with the same number are the same seat. Both are
// product facts, so the verifier knows neither.
proof fn r5_range(w: int, h: int, r: int, c: int)
    requires
        0 <= c < w,
        0 <= r < h,
    ensures
        0 <= seat_no(w, r, c) < w * h,
{
    assert(0 <= r * w + c < w * h) by (nonlinear_arith) requires 0 <= c < w, 0 <= r < h;  // ◀ R5
}

proof fn r5_same(w: int, r: int, c: int, r2: int, c2: int)
    requires
        0 <= c < w,
        0 <= c2 < w,
        seat_no(w, r, c) == seat_no(w, r2, c2),
    ensures
        r == r2,
        c == c2,
{
    // ? assert(r == r2 ==> c == c2);
    assert(r == r2) by (nonlinear_arith) requires 0 <= c < w, 0 <= c2 < w, r * w + c == r2 * w + c2;  // ◀ R5
}

// The same number in exec code: here the product itself needs a bound, or it may overflow.
fn r5_number(w: u32, h: u32, r: u32, c: u32) -> (j: u32)
    requires
        w <= 500 && h <= 500,
        c < w && r < h,
    ensures
        j == seat_no(w as int, r as int, c as int),
{
    assert(r * w <= 500 * 500) by (nonlinear_arith) requires r < h, h <= 500, w <= 500;  // ◀ R5
    r * w + c
}

// R6 · a capped update. The range that every entry has is a `forall` over the Vec; reading v[j] uses
// it, so v[j] + d fits u8 (CONTEXT). The same `forall` in ensures is a GOAL that the cap proves.
fn r6_brighten(v: &mut Vec<u8>, j: usize, d: u8)
    requires
        j < old(v).len(),
        d <= 50,
        forall|k: int| 0 <= k < old(v).len() ==> #[trigger] old(v)[k] <= 200,  // ◀ R6
    ensures
        final(v).len() == old(v).len(),
        forall|k: int| 0 <= k < final(v).len() ==> #[trigger] final(v)[k] <= 200,
        forall|k: int| 0 <= k < final(v).len() && k != j ==> #[trigger] final(v)[k] == old(v)[k],
{
    let x = v[j] + d;
    let x = if x > 200 { 200 } else { x };  // ◀ R6
    v.set(j, x);
}

// R7 · `exists` under a name. "Among the first k + 1" is "among the first k, or number k". The
// verifier needs the witness i = k for the last part: a mention of visit(list, k, ..), the term
// that the exists is triggered on, supplies it.
proof fn r7_grow(list: Seq<(u32, u32)>, k: int, d: int)
    requires
        0 <= k < list.len(),
    ensures
        visited(list, k + 1, d) <==> visited(list, k, d) || d == list[k].0,
{
    // ? assert(visited(list, k, d) ==> visited(list, k + 1, d));
    // ? assert(d == list[k].0 ==> visited(list, k + 1, d));
    assert(d == list[k].0 ==> visit(list, k, d));  // ◀ R7
}

// ==== Part W ==================================================================================

// W1 · R5 + R6: write one seat, and say what happened to EVERY seat by row and column.
fn w1_mark(hall: &mut Vec<u8>, w: u32, h: u32, r: u32, c: u32, x: u8)
    requires
        w <= 500 && h <= 500,
        c < w && r < h,
        old(hall).len() == w * h,
    ensures
        final(hall).len() == w * h,
        forall|r2: int, c2: int| 0 <= r2 < h && 0 <= c2 < w ==> #[trigger] seat_in(final(hall)@, w, r2, c2)
            == if r2 == r && c2 == c { x } else { seat_in(old(hall)@, w, r2, c2) },
{
    proof { r5_range(w as int, h as int, r as int, c as int); }  // ◀ W1
    let j = r5_number(w, h, r, c);
    hall.set(j as usize, x);
    assert forall|r2: int, c2: int| 0 <= r2 < h && 0 <= c2 < w implies #[trigger] seat_in(hall@, w, r2, c2)
        == if r2 == r && c2 == c { x } else { seat_in(old(hall)@, w, r2, c2) } by {
        if seat_no(w as int, r2, c2) == j {
            r5_same(w as int, r2, c2, r as int, c as int);  // ◀ W1
        }
    }
}

// W2 · R6 + R7: count one visit at every listed door. No door is listed twice.
fn w2_count(doors: &mut Vec<u32>, list: &Vec<(u32, u32)>)
    requires
        forall|i: int, j: int| 0 <= i < j < list.len() ==> #[trigger] list[i].0 != #[trigger] list[j].0,
        forall|i: int| 0 <= i < list.len() ==> #[trigger] list[i].0 < old(doors).len(),
        forall|d: int| 0 <= d < old(doors).len() ==> #[trigger] old(doors)[d] <= 1000,
    ensures
        final(doors).len() == old(doors).len(),
        forall|d: int| 0 <= d < final(doors).len() ==> #[trigger] final(doors)[d]
            == old(doors)[d] + if visited(list@, list.len() as int, d) { 1int } else { 0 },
{
    for k in 0..list.len()
        invariant
            forall|i: int, j: int| 0 <= i < j < list.len() ==> #[trigger] list[i].0 != #[trigger] list[j].0,  // ◀ W2
            forall|i: int| 0 <= i < list.len() ==> #[trigger] list[i].0 < doors.len(),
            forall|d: int| 0 <= d < old(doors).len() ==> #[trigger] old(doors)[d] <= 1000,
            doors.len() == old(doors).len(),
            forall|d: int| 0 <= d < doors.len() ==> #[trigger] doors[d] == old(doors)[d] + if visited(list@, k as int, d) { 1int } else { 0 },  // ◀ W2
    {
        let d = list[k].0 as usize;
        doors.set(d, doors[d] + 1);
        // ? assert(forall|d2: int| visited(list@, k + 1, d2) <==> visited(list@, k as int, d2) || d2 == d);
        assert forall|d2: int| visited(list@, k + 1, d2) <==> visited(list@, k as int, d2) || d2 == d by {
            r7_grow(list@, k as int, d2);  // ◀ W2
        }
    }
}

} // verus!
