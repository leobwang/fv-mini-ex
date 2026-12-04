/* Guide for M085 (Open-addressing lookup with linear probing).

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
  - From a terminal: `tools/check-file verus/medium/06_heap_data_structures/M085_open_addressing_lookup/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M085` runs every experiment and
    prints what it says. tools/check-file accepts only problem.rs, solution.rs and guide.rs (a
    scratch copy gives "not a problem file"): to try a SKELETON checkpoint in problem.rs, edit
    problem.rs in place, save, and undo afterwards. Plain `./check verus M085` prints only the
    last 25 lines of a failing run; `./check -v verus M085` prints all of it.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a ring of lamps, not a table).
Assumed: Verus basics (fn, requires/ensures, while loops with invariants and decreases, Vec and
v@, Option and match, spec fn), loop isolation (M037), a search loop with an early return (M029),
proving an exists by naming its witness (E014).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A ring of n lamps around a fountain, numbered 0 .. n - 1. lamps[i] is lamp i's brightness, and
// 0 means it is off. ahead(s, e, n) is the lamp e steps clockwise from lamp s: past lamp n - 1
// the count wraps round to lamp 0. A walker with ticket number x starts at lamp start(x, n).
spec fn ahead(s: int, e: int, n: int) -> int {
    (s + e) % n
}

spec fn glows(l: Seq<u32>, i: int) -> bool {
    l[i] > 0
}

spec fn start(x: u32, n: int) -> int {
    x as int % n
}

// The glowing lamps clockwise from lamp s form one unbroken run: when the lamp e steps ahead
// glows, so does every lamp f < e steps ahead.
spec fn one_run(l: Seq<u32>, s: int) -> bool {
    forall|f: int, e: int| 0 <= f < e < l.len() && #[trigger] glows(l, ahead(s, e, l.len() as int))
        ==> glows(l, #[trigger] ahead(s, f, l.len() as int))
}

// ==== Part R ==================================================================================

// R1 · exec `(s + e) % n` changes the GOAL LIST: it adds the overflow goal s + e <= usize::MAX
// before the `%` wraps anything. With s < n and e < n, the bound n < usize::MAX / 2 makes the
// sum safe. The exec result is the spec value (s + e) % n, so it matches ahead by itself.
fn r1_step(s: usize, e: usize, n: usize) -> (r: usize)
    requires
        s < n,
        e < n,
        n < usize::MAX / 2,  // ◀ R1
    ensures
        r == ahead(s as int, e as int, n as int),
{
    // ? assert(s + e < n ==> (s + e) % (n as int) == s + e);
    (s + e) % n
}

// R2 · a value computed before a loop changes the CONTEXT only up to the loop. Inside the loop
// (loop isolation) the verifier knows only the invariant, so `let s = …` before it is an
// arbitrary usize in the body. Restate what the body needs, `s == start(x, n)`, as an invariant.
// (`x as usize` before `%` is exact here only because x is a u32; a u64 must take `%` first.)
fn r2_restate(x: u32, n: usize, m: usize)
    requires
        0 < n < usize::MAX / 2,
        m <= n,
{
    let s = (x as usize) % n;
    // ? assert(s == start(x, n as int));
    let mut e: usize = 0;
    while e < m
        invariant
            0 < n < usize::MAX / 2,
            e <= m <= n,
            s == start(x, n as int),  // ◀ R2
        decreases m - e,
    {
        // ? assert(s < n);
        let lamp = (s + e) % n;
        e = e + 1;
    }
}

// R3 · `assert(j == ahead(s, d, n));` changes the CONTEXT: it puts the term ahead(s, d, n) there.
// A forall in the context is used only at terms that match its trigger, here ahead(s, e, n).
// The exec index j equals that value, but it is a different term, so on its own it fires nothing.
fn r3_name(lamps: &Vec<u32>, s: usize, m: usize, d: usize) -> (b: u32)
    requires
        0 < lamps.len() < usize::MAX / 2,
        s < lamps.len(),
        d < m <= lamps.len(),
        forall|e: int| 0 <= e < m ==> glows(lamps@, #[trigger] ahead(s as int, e, lamps.len() as int)),
    ensures
        b > 0,
{
    let j = (s + d) % lamps.len();
    // ? assert(glows(lamps@, j as int));
    assert(j == ahead(s as int, d as int, lamps.len() as int));  // ◀ R3
    lamps[j]
}

// R4 · `assert(glows(lamps@, j));` changes the CONTEXT: it puts the term glows(lamps@, j) there.
// The goal `exists|i| … glows(lamps@, i) …` is proved only from a term that matches its trigger.
// The exec test lamps[j] > 0 is the same fact, but not that term.
fn r4_witness(lamps: &Vec<u32>, j: usize) -> (r: Option<u32>)
    requires
        j < lamps.len(),
    ensures
        r is Some ==> exists|i: int| 0 <= i < lamps.len() && #[trigger] glows(lamps@, i) && lamps@[i] == r->0,
{
    if lamps[j] > 0 {
        assert(glows(lamps@, j as int));  // ◀ R4
        Some(lamps[j])
    } else {
        None
    }
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3: a walker starts at lamp start(x, n) and counts the glowing lamps clockwise
// until the first lamp that is off. The lamps form one run (one_run), so every lamp beyond that
// one is off too. Invariant: start and one_run restated (R2), and every lamp passed so far glows.
// At the first lamp that is off: name it as ahead(s, d, n) (R3), so one_run fires there.
fn w1_run(lamps: &Vec<u32>, x: u32) -> (m: usize)
    requires
        0 < lamps.len() < usize::MAX / 2,
        one_run(lamps@, start(x, lamps.len() as int)),
    ensures
        m <= lamps.len(),
        forall|e: int| 0 <= e < m ==> #[trigger] glows(lamps@, ahead(start(x, lamps.len() as int), e, lamps.len() as int)),
        forall|e: int| m <= e < lamps.len() ==> !#[trigger] glows(lamps@, ahead(start(x, lamps.len() as int), e, lamps.len() as int)),
{
    let n = lamps.len();
    let s = (x as usize) % n;
    let mut d: usize = 0;
    while d < n
        invariant
            n == lamps.len(),
            0 < n < usize::MAX / 2,
            d <= n,
            s == start(x, n as int),  // ◀ W1
            one_run(lamps@, s as int),  // ◀ W1
            forall|e: int| 0 <= e < d ==> #[trigger] glows(lamps@, ahead(s as int, e, n as int)),  // ◀ W1
        decreases n - d,
    {
        let j = (s + d) % n;
        if lamps[j] == 0 {
            assert(j == ahead(s as int, d as int, n as int));  // ◀ W1
            return d;
        }
        d = d + 1;
    }
    d
}

} // verus!
