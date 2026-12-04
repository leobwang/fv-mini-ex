/* Guide for M194 (Packed varlen position ids).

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
  - From a terminal: `tools/check-file verus/medium/16_ml_llm_systems/M194_varlen_position_ids/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M194` runs every experiment and prints what it says.
  - To try a SKELETON checkpoint, copy problem.rs to a file of your own (say try.rs, in this
    folder), edit the copy and run `tools/check-file <path of the copy>`: it verifies any other
    .rs file with the learner settings (./check --scratch). Delete the copy afterwards.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a bus timetable whose trip
windows stand in for the packed ranges, and the minutes left before the next departure for the
per-entry values; nothing in it is indexed by trip, so the exercise's foralls are not shown).
Assumed: Verus basics (fn, requires/ensures, while loops with invariants and decreases, u32,
usize, Vec and v@, push, spec fn, proof fn, if/else), and loop isolation: inside a loop the
function's `requires` are not known.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A bus timetable: t[k] is the departure minute of trip k, and trip k runs during the minutes m
// with t[k] <= m < t[k + 1]. gap(t, k) is the time between two departures. spaced(t) says every
// gap is at least one minute; its forall has the trigger gap(t, k), a spec fn term.
pub open spec fn gap(t: Seq<u32>, i: int) -> int {
    t[i + 1] - t[i]
}

pub open spec fn spaced(t: Seq<u32>) -> bool {
    forall|k: int| 0 <= k < t.len() - 1 ==> #[trigger] gap(t, k) >= 1
}

// within(m, h): minute m is one of the first h minutes. A named range, so a forall over it has a
// spec fn trigger and no bound by w.len().
pub open spec fn within(m: int, h: int) -> bool {
    0 <= m < h
}

// ==== Part R ==================================================================================

// R1 · a forall whose trigger is a spec fn term changes the CONTEXT only where that term appears.
// spaced(t) says gap(t, k) >= 1 for every k, but a goal about t[k] and t[k + 1] does not mention
// gap, so the forall stays unused. `assert(gap(t, k) >= 1);` writes the term, the forall fires at
// k, and the assert verifies; afterwards gap's body (t[k + 1] - t[k] >= 1) is known.
proof fn r1_next(t: Seq<u32>, k: int)
    requires
        spaced(t),
        0 <= k < t.len() - 1,
    ensures
        t[k] < t[k + 1],
{
    // ? assert(t[k] < t[k + 1]);
    assert(gap(t, k) >= 1);  // ◀ R1
}

// R2 · exec `x - lo` on unsigned integers adds an UNDERFLOW goal to the GOAL LIST: lo <= x. In a
// loop that counts x up from lo, the invariant lo <= x <= hi gives it; the guard x < hi gives only
// the upper side. Here w collects the minutes since lo, each below hi - lo. The probe subtracts
// the other way round.
fn r2_since(lo: u32, hi: u32) -> (w: Vec<u32>)
    requires
        lo <= hi,
    ensures
        forall|j: int| 0 <= j < w.len() ==> w[j] < hi - lo,
{
    let mut w: Vec<u32> = Vec::new();
    let mut x = lo;
    while x < hi
        invariant
            lo <= x <= hi,  // ◀ R2
            forall|j: int| 0 <= j < w.len() ==> w[j] < x - lo,
        decreases hi - x,
    {
        // ? let back: u32 = lo - x;
        w.push(x - lo);
        x = x + 1;
    }
    w
}

// R3 · an inner loop changes the CONTEXT like any loop (loop isolation): inside it, the outer
// loop's invariant and guard are not known, and a variable the inner loop changes is described
// only by the inner invariant. Here n rows of 3 seats, each seat gets 5. The inner loop pushes to
// w, so it restates the outer fact about w's entries; without it, the outer invariant is not
// maintained. The probe shows that even the outer guard r < n is unknown in the inner body.
fn r3_rows(n: usize) -> (w: Vec<u32>)
    requires
        n <= 1000,
    ensures
        w.len() == 3 * n,
        forall|j: int| 0 <= j < w.len() ==> w[j] == 5,
{
    let mut w: Vec<u32> = Vec::new();
    let mut r: usize = 0;
    while r < n
        invariant
            n <= 1000,
            r <= n,
            w.len() == 3 * r,
            forall|j: int| 0 <= j < w.len() ==> w[j] == 5,
        decreases n - r,
    {
        let mut c: usize = 0;
        while c < 3
            invariant
                c <= 3,
                w.len() == 3 * r + c,
                forall|j: int| 0 <= j < w.len() ==> w[j] == 5,  // ◀ R3
            decreases 3 - c,
        {
            // ? assert(r < n);
            w.push(5);
            c = c + 1;
        }
        r = r + 1;
    }
    w
}

// R4 · `w.push(x)` keeps w[j] for every j below the OLD length, and only there. A forall in an
// invariant whose condition does not bound j by w.len() (here within(j, h), with no length fact
// about w in the second loop) therefore carries the bound itself: `j < w.len() &&` before the
// entry fact. It changes the GOAL LIST: the bound is proved once, and then every push keeps it.
fn r4_keep(h: usize, n: usize) -> (w: Vec<u32>)
    ensures
        forall|j: int| #[trigger] within(j, h as int) ==> w[j] == 0,
{
    let mut w: Vec<u32> = Vec::new();
    for i in 0..h
        invariant
            w.len() == i,
            forall|j: int| 0 <= j < i ==> w[j] == 0,
    {
        w.push(0);
    }
    for c in 0..n
        invariant
            forall|j: int| #[trigger] within(j, h as int) ==>
                j < w.len() &&  // ◀ R4
                w[j] == 0,
    {
        w.push(9);
    }
    w
}

// R5 · a recursive proof fn with `decreases` is an induction. It changes the CONTEXT of every
// caller: the call's `ensures` at the call's arguments is known afterwards. spaced(t) speaks of
// neighbours only; any two departures a <= b need a chain of b - a gaps, which no single forall
// instance gives. Here: call the lemma on the shorter chain (a, b - 1), then add the last gap
// with R1. With a == b there is nothing to do.
proof fn r5_lift(t: Seq<u32>, a: int, b: int)
    requires
        spaced(t),
        0 <= a <= b < t.len(),
    ensures
        t[a] + (b - a) <= t[b],
    decreases b - a,
{
    // ? assert(t[a] <= t[b]);
    if a < b {
        r5_lift(t, a, b - 1);  // ◀ R5
        assert(gap(t, b - 1) >= 1);  // ◀ R5
    }
}

// R6 · `let k = choose|k: int| P(k);` changes the CONTEXT: when exists|k: int| P(k) is known, P
// holds for the chosen k. The `exists` hides its witness; choose gives it a name, so a lemma can be
// called at it. Here: some departure is at minute m, so trip 0 does not leave later than m.
proof fn r6_first(t: Seq<u32>, m: int)
    requires
        spaced(t),
        exists|k: int| 0 <= k < t.len() && t[k] == m,
    ensures
        t[0] <= m,
{
    let k = choose|k: int| 0 <= k < t.len() && t[k] == m;
    // ? assert(t[0] <= t[k]);
    r5_lift(t, 0, k);  // ◀ R6
}

// ==== Part W ==================================================================================

// W1 · R1 + R3: for every minute of the timetable, the minutes left before the next departure.
// An outer loop over the trips, and an inner loop over the minutes m of trip k that pushes
// next - m (the guard m < next keeps it from underflowing, and makes it at least 1).
//   outer invariant: the timetable facts restated, w.len() == t[k] (trip k's minutes start
//     there), and the fact about w's entries;
//   before the inner loop: fire spaced at k (R1), so m <= next holds at entry;
//   inner invariant: m <= next, w.len() == m, and the fact about w's entries restated (R3).
fn w1_minutes_left(t: &Vec<u32>) -> (w: Vec<u32>)
    requires
        spaced(t@),
        t.len() >= 2,
        t[0] == 0,
    ensures
        w.len() == t@.last(),
        forall|j: int| 0 <= j < w.len() ==> w[j] >= 1,
{
    let mut w: Vec<u32> = Vec::new();
    let n = t.len() - 1;
    let mut k: usize = 0;
    while k < n
        invariant
            spaced(t@),
            n == t.len() - 1,
            k <= n,
            w.len() == t[k as int],
            forall|j: int| 0 <= j < w.len() ==> w[j] >= 1,
        decreases n - k,
    {
        let first = t[k];
        let next = t[k + 1];
        assert(gap(t@, k as int) >= 1);  // ◀ W1
        let mut m = first;
        while m < next
            invariant
                m <= next,
                w.len() == m,
                forall|j: int| 0 <= j < w.len() ==> w[j] >= 1,  // ◀ W1
            decreases next - m,
        {
            w.push(next - m);
            m = m + 1;
        }
        k = k + 1;
    }
    w
}

} // verus!
