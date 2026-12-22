/* Guide for M265 (Joint position, velocity and acceleration limiter).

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
  - From a terminal: `tools/check-file verus/medium/22_robot_control_software/M265_joint_limit_filter/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M265` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (water tanks).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, i16/i32, Vec and v@, push,
spec fn, struct, Option, int arithmetic in spec code).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A water tank holds up to `cap` liters and loses `drain` liters per tick. level[k] is the water
// now in tank k.
#[derive(Clone, Copy)]
struct Tank { cap: i16, drain: i16 }

spec fn tank_ok(level: int, t: Tank) -> bool {
    &&& 0 <= level <= t.cap <= 0x2000
    &&& 0 <= t.drain <= 0x2000
}

// Free space after one tick of draining.
spec fn room(level: int, t: Tank) -> int {
    t.cap - level + t.drain
}

// Tank k runs dry within this tick.
spec fn dry(level: Seq<i16>, tanks: Seq<Tank>, k: int) -> bool {
    level[k] < tanks[k].drain
}

spec fn odd(s: Seq<u32>, k: int) -> bool {
    s[k] % 2 == 1
}

// ==== Part R ==================================================================================

// R1 · a `forall` with trigger `tanks[k]` in `requires` changes the CONTEXT only at the indices
// where that term has appeared. Reading tanks[i] makes tank_ok known at i, so every sum below
// stays in range. Reading level[i] alone does not.
fn r1_fire(level: &Vec<i16>, tanks: &Vec<Tank>, i: usize) -> (r: i16)
    requires
        i < level.len() == tanks.len(),
        forall|k: int| 0 <= k < tanks.len() ==> tank_ok(level[k] as int, #[trigger] tanks[k]),
    ensures
        r == level[i as int] + 0x1000,
{
    let x = level[i];
    // ? let bad = x + 0x1000;
    let _t = tanks[i];  // ◀ R1
    // ? assert(0 <= x <= 0x2000);
    x + 0x1000
}

// R2 · the methods `a.max(b)` and `a.min(b)` on machine integers change the CONTEXT: the result is
// the larger (smaller) of the two. Calls chain, with no overflow goal. Here: the largest of a, b
// and c, cut off at `top`.
fn r2_max_min(a: i16, b: i16, c: i16, top: i16) -> (r: i16)
    ensures
        r <= top,
        r == top || (r >= a && r >= b && r >= c),
{
    let mut r = a.max(b);
    // ? assert(r == a || r == b);
    r = r.max(c);  // ◀ R2
    r = r.min(top);  // ◀ R2
    // ? assert(r >= c);
    r
}

// R3 · inside a loop the function's `requires` are NOT known (loop isolation). A model `forall`
// and the equal lengths are restated in the invariant; the loop changes neither, so keeping them
// costs nothing.
fn r3_restate(level: &Vec<i16>, tanks: &Vec<Tank>)
    requires
        level.len() == tanks.len(),
        forall|k: int| 0 <= k < tanks.len() ==> tank_ok(level[k] as int, #[trigger] tanks[k]),
{
    for i in 0..tanks.len()
        invariant
            level.len() == tanks.len(),  // ◀ R3
            forall|k: int| 0 <= k < tanks.len() ==> tank_ok(level[k] as int, #[trigger] tanks[k]),  // ◀ R3
    {
        let t = tanks[i];
        let left = level[i] - t.drain;
    }
}

// R4 · a loop that builds a Vec with push keeps two invariants: the length (where the next push
// lands) and "every entry pushed so far is right". They change the GOAL LIST: push must keep both.
fn r4_build(v: &Vec<i16>) -> (w: Vec<i16>)
    ensures
        w.len() == v.len(),
        forall|k: int| 0 <= k < v.len() ==> w[k] >= v[k] && w[k] >= 0,
{
    let mut w: Vec<i16> = Vec::new();
    for i in 0..v.len()
        invariant
            w.len() == i,  // ◀ R4
            forall|k: int| 0 <= k < i ==> w[k] >= v[k] && w[k] >= 0,  // ◀ R4
    {
        w.push(v[i].max(0));
    }
    w
}

// R5 · a goal `exists|k| … #[trigger] odd(s, k)`. The verifier does not search for k: some line must
// mention odd(s, w) at a witness w. Knowing the body of odd (v[i] % 2 == 1) is not enough.
fn r5_witness(v: &Vec<u32>, i: usize)
    requires
        i < v.len(),
        v[i as int] == 7,
    ensures
        exists|k: int| 0 <= k < v.len() && #[trigger] odd(v@, k),
{
    // ? assert(v[i as int] % 2 == 1);
    assert(odd(v@, i as int));  // ◀ R5
}

// R6 · an Option result pinned by `r is None <==> E` and `r matches Some(h) ==> P(h)` ("if r is
// Some, call its payload h; then P(h)") changes the GOAL LIST at every return. `return None` must
// prove E (here a witness, R5). `Some(h)` must prove P(h) and also NOT E: that no k at all is odd.
fn r6_option(v: &Vec<u32>) -> (r: Option<u32>)
    requires
        v.len() == 2,
    ensures
        r is None <==> exists|k: int| 0 <= k < 2 && #[trigger] odd(v@, k),
        r matches Some(h) ==> h == v[0] / 2,
{
    if v[0] % 2 == 1 { assert(odd(v@, 0)); return None; }
    // ? assert(!odd(v@, 0));
    // ? assert(forall|k: int| 0 <= k < 2 ==> !odd(v@, k));
    if v[1] % 2 == 1 { assert(odd(v@, 1)); return None; }  // ◀ R6
    Some(v[0] / 2)
}

// ==== Part W ==================================================================================

// W1 · R1 + R3 + R4: the free space of every tank after one tick.
//   invariant: lengths and model restated (R3), one correct entry per tank passed (R4);
//   body: read the tank first (R1), then compute from its fields and push.
fn w1_rooms(level: &Vec<i16>, tanks: &Vec<Tank>) -> (w: Vec<i16>)
    requires
        level.len() == tanks.len(),
        forall|k: int| 0 <= k < tanks.len() ==> tank_ok(level[k] as int, #[trigger] tanks[k]),
    ensures
        w.len() == tanks.len(),
        forall|k: int| 0 <= k < tanks.len() ==> #[trigger] w[k] == room(level[k] as int, tanks[k]),
{
    let mut w: Vec<i16> = Vec::new();
    for i in 0..tanks.len()
        invariant
            level.len() == tanks.len(),
            forall|k: int| 0 <= k < tanks.len() ==> tank_ok(level[k] as int, #[trigger] tanks[k]),  // ◀ W1
            w.len() == i,
            forall|k: int| 0 <= k < i ==> #[trigger] w[k] == room(level[k] as int, tanks[k]),  // ◀ W1
    {
        let t = tanks[i];
        w.push(t.cap - level[i] + t.drain);
    }
    w
}

// W2 · R3 + R5: a search that may leave the loop early. Its contract is one-sided: `true` promises
// a dry tank, `false` promises nothing, so the loop needs no invariant about the tanks passed.
fn w2_alarm(level: &Vec<i16>, tanks: &Vec<Tank>) -> (b: bool)
    requires
        level.len() == tanks.len(),
    ensures
        b ==> exists|k: int| 0 <= k < tanks.len() && #[trigger] dry(level@, tanks@, k),
{
    for i in 0..tanks.len()
        invariant
            level.len() == tanks.len(),
    {
        if level[i] < tanks[i].drain {
            assert(dry(level@, tanks@, i as int));  // ◀ W2
            return true;
        }
    }
    // ? assert(forall|k: int| 0 <= k < tanks.len() ==> !dry(level@, tanks@, k));
    false
}

} // verus!
