/* Guide for M200 (Grammar-constrained greedy step).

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
  - From a terminal: `tools/check-file verus/medium/16_ml_llm_systems/M200_constrained_decode_step/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M200` runs every experiment and prints what it says.
  - To try a SKELETON checkpoint, copy solution.rs outside the problem folder (for example to
    /tmp/m200.rs), delete the step in the copy and run `tools/check-file /tmp/m200.rs` (the
    verifier with the learner's settings, no spec check); or edit problem.rs in place and restore it.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a room schedule: days of w
hours stored day by day in one flat Vec, NONE for an hour with no booking; the latest booked hour
of a day, not the best-scored one).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, loop isolation, Vec and
v@, Option, spec fn, if/else, match), and from M191: `assert(F) by (nonlinear_arith) requires A;`.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A room schedule: `days` days of w hours each, stored day by day in one flat Vec<u32> cal of
// days * w entries. Entry d * w + h is the room booked at hour h of day d, or NONE when that hour
// has no booking. room(cal, w, d, h) names that entry, so a forall over h can use it as a trigger.
const NONE: u32 = 0xFFFF_FFFF;

spec fn room(cal: Seq<u32>, w: usize, d: usize, h: int) -> u32 {
    cal[d * w + h]
}

// ==== Part R ==================================================================================

// R1 · `o matches Some((a, b)) ==> P(a, b)` in a loop invariant changes the GOAL LIST: the loop
// must keep P true of the pair inside o whenever o is Some, and says nothing when o is None. The
// pattern names both parts of the pair for the rest of the clause. Outside `matches`, the pair is
// `o->0` (its parts `(o->0).0`, `(o->0).1`), an unknown value when o is None.
fn r1_some_booked(v: &Vec<u32>) -> (r: Option<(usize, u32)>)
    ensures
        r matches Some((h, x)) ==> h < v.len() && x == v[h as int] && x != NONE,
{
    let mut last: Option<(usize, u32)> = None;
    for h in 0..v.len()
        invariant
            last matches Some((g, x)) ==> g < h && x == v[g as int] && x != NONE,  // ◀ R1
    {
        let x = v[h];
        if x != NONE {
            last = Some((h, x));
        }
    }
    // ? assert(last is Some ==> (last->0).0 < v.len());
    // ? assert((last->0).1 != NONE);
    last
}

// R2 · `o is None ==> Q` in a loop invariant changes the GOAL LIST: it records what having found
// nothing yet means (every entry scanned is NONE). Without it, a None after the loop says nothing,
// so an ensures about the None case cannot be proved.
fn r2_none_booked(v: &Vec<u32>) -> (r: Option<(usize, u32)>)
    ensures
        r is None ==> forall|k: int| 0 <= k < v.len() ==> v[k] == NONE,
{
    let mut last: Option<(usize, u32)> = None;
    for h in 0..v.len()
        invariant
            last is None ==> forall|k: int| 0 <= k < h ==> v[k] == NONE,  // ◀ R2
    {
        let x = v[h];
        if x != NONE {
            last = Some((h, x));
        }
    }
    last
}

// R3 · the start of a row, d * w, is an exec product of two variables: it adds an OVERFLOW goal
// that the bounds of d and w do not prove (the verifier does not multiply bounds). One nonlinear
// assert that the row ends inside the Vec, d * w + w <= days * w, closes it: days * w is cal.len(),
// a usize, so every number below it fits in a usize. The chain may end in a Vec length instead of
// a literal. The same assert also proves the read cal[d * w + h] in range.
fn r3_room_at(cal: &Vec<u32>, days: usize, w: usize, d: usize, h: usize) -> (x: u32)
    requires
        cal.len() == days * w,
        d < days,
        h < w,
    ensures
        x == room(cal@, w, d, h as int),
{
    // ? assert(d * w + w <= days * w);
    // ? assert(d * w + w <= days * w) by (nonlinear_arith);
    assert(d * w + w <= days * w) by (nonlinear_arith) requires d < days;  // ◀ R3
    let base = d * w;
    cal[base + h]
}

// R4 · an exec `match o { None => …, Some((g, x)) => … }` changes the CONTEXT: in the Some arm,
// o == Some((g, x)) is known, so a fact `o matches Some((g, x)) ==> P(g, x)` (here a requires;
// in the exercise an invariant) becomes P(g, x) there. Here P says g indexes fee.
fn r4_cheaper(o: Option<(usize, u32)>, fee: &Vec<i32>, h: usize) -> (b: bool)
    requires
        h < fee.len(),
        o matches Some((g, _)) ==> g < fee.len(),  // ◀ R4
    ensures
        b == (o is None || fee[h as int] < fee[(o->0).0 as int]),
{
    match o {
        None => true,
        Some((g, _)) => {
            // ? assert(o == Some((g, (o->0).1)));
            // ? assert(g < fee.len());
            fee[h] < fee[g]
        },
    }
}

// ==== Part W ==================================================================================

// W1 · R3 + R1 + R2: the latest booked hour of day d and its room. The row starts at base = d * w
// (R3). Loop isolation hides the requires and the R3 assert, so the invariant restates base and
// the row bound. The result so far is an Option of a pair: its shape (R1), the selection rule
// (every later hour scanned is NONE, another R1 clause), and what None means (R2).
fn w1_last_booked(cal: &Vec<u32>, days: usize, w: usize, d: usize) -> (r: Option<(usize, u32)>)
    requires
        cal.len() == days * w,
        d < days,
    ensures
        r matches Some((h, x)) ==> h < w && x == room(cal@, w, d, h as int) && x != NONE
            && forall|k: int| h < k < w ==> #[trigger] room(cal@, w, d, k) == NONE,
        r is None ==> forall|k: int| 0 <= k < w ==> #[trigger] room(cal@, w, d, k) == NONE,
{
    assert(d * w + w <= days * w) by (nonlinear_arith) requires d < days;  // ◀ W1
    let base = d * w;
    let mut last: Option<(usize, u32)> = None;
    for h in 0..w
        invariant
            base == d * w,  // ◀ W1
            base + w <= cal.len(),  // ◀ W1
            last matches Some((g, x)) ==> g < h && x == room(cal@, w, d, g as int) && x != NONE,  // ◀ W1
            last matches Some((g, x)) ==> forall|k: int| g < k < h ==> #[trigger] room(cal@, w, d, k) == NONE,  // ◀ W1
            last is None ==> forall|k: int| 0 <= k < h ==> #[trigger] room(cal@, w, d, k) == NONE,  // ◀ W1
    {
        let x = cal[base + h];
        if x != NONE {
            last = Some((h, x));
        }
    }
    last
}

} // verus!
