/* Guide for M221 (Selective signaling: a full send queue holds a signaled request).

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
  - From a terminal: `tools/check-file verus/medium/18_rdma_and_interconnects/M221_sq_selective_signaling/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M221` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a walker who leaves pebbles on
a trail).
Assumed: Verus basics (fn, requires/ensures, u32/u64, structs, &mut parameters with old/final,
spec fn, Option, Set and its contains/insert).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A diary: day is today's number, and the ghost set starred holds the numbers of starred days.
// recent(d) says some starred day lies among the last three (j <= day < j + 3).
struct Diary {
    day: u64,
    starred: Ghost<Set<nat>>,
}

spec fn recent(d: Diary) -> bool {
    exists|j: nat| d.starred@.contains(j) && j <= d.day < j + 3
}

// A climber on a staircase, standing on step at. Step 7 is broken.
struct Climb {
    at: u64,
}

// A cookie jar with left cookies.
struct Jar {
    left: u64,
}

// ==== Part R ==================================================================================

// R1 · a Ghost field assignment `s.g = Ghost(e);` changes the CONTEXT: afterwards s.g@ == e.
// The field is spec-only state carried in an exec struct, so e may use spec operations such as
// Set::insert, and a u64 becomes a nat with `as nat` (exact, since a u64 is never negative).
fn r1_star(d: &mut Diary)
    ensures
        final(d).starred@ == old(d).starred@.insert(old(d).day as nat),
        final(d).day == old(d).day,
{
    d.starred = Ghost(d.starred@.insert(d.day as nat));  // ◀ R1
    // ? assert(d.starred@.contains(d.day as nat));
}

// R2 · a goal `exists|j| P(j)` needs a WITNESS: the verifier does not search for one. It proves
// the goal only when a term matching the trigger (here starred@.contains(j)) at some w with P(w)
// is already known. `assert(starred@.contains(w));` puts that term in the context. When the
// fact about w holds only under a condition c, assert `c ==> starred@.contains(w)` instead.
fn r2_star_today(d: &mut Diary)
    ensures
        recent(*final(d)),
{
    d.starred = Ghost(d.starred@.insert(d.day as nat));
    assert(d.starred@.contains(d.day as nat));  // ◀ R2
}

// R3 · STRENGTHENING a predicate changes the GOAL LIST. A property kept by a step must be in
// its requires and its ensures; when the property alone does not survive the step (here: from
// step 5 a climb of two lands on 7), add a conjunct that rules out the bad starting states
// (every reachable step is even). Write a predicate as one conjunct per line, each with &&&,
// so a line can be added or removed on its own.
spec fn good(c: Climb) -> bool {
    &&& c.at != 7
    &&& c.at % 2 == 0  // ◀ R3
}

fn r3_up_two(c: &mut Climb)
    requires
        good(*old(c)),
        old(c).at < 100,
    ensures
        good(*final(c)),
{
    c.at = c.at + 2;
}

// R4 · an Option result specified with `r is None <==> P` and `r matches Some(n) ==> Q(n)`
// changes the GOAL LIST: a return of None needs P (and, here, an unchanged *final(j)); a return of
// Some(n) needs !P and Q(n). So an early `return None;` exactly when P is the usual shape.
fn r4_take(j: &mut Jar) -> (r: Option<u64>)
    ensures
        r is None <==> old(j).left == 0,
        r is None ==> *final(j) == *old(j),
        r matches Some(n) ==> n == old(j).left && final(j).left == old(j).left - 1,
{
    // ? return None;
    // ? return Some(j.left);
    if j.left == 0 { return None; }  // ◀ R4
    let n = j.left;
    j.left = j.left - 1;
    Some(n)
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3: a walker at position pos leaves pebbles on a trail (the ghost set pebbles),
// and must never be 4 or more steps past the latest one: marked(t). marked alone does not survive
// a step, so steady adds where the latest pebble is: last, kept in an exec field here. Each walk
// drops a pebble when asked, or when the walker would otherwise get 4 steps past last (forced).
// After the step, the assert names last as the witness for marked's exists.
struct Trail {
    pos: u64,
    last: u64,
    pebbles: Ghost<Set<nat>>,
}

spec fn marked(t: Trail) -> bool {
    exists|j: nat| t.pebbles@.contains(j) && j <= t.pos < j + 4
}

spec fn steady(t: Trail) -> bool {
    &&& marked(t)
    &&& t.last <= t.pos < t.last + 4  // ◀ W1
    &&& t.pebbles@.contains(t.last as nat)  // ◀ W1
}

fn w1_walk(t: &mut Trail, drop: bool)
    requires
        steady(*old(t)),
        old(t).pos < 1000,
    ensures
        steady(*final(t)),
        final(t).pos == old(t).pos + 1,
{
    t.pos = t.pos + 1;
    if drop || t.pos - t.last == 4 {
        t.pebbles = Ghost(t.pebbles@.insert(t.pos as nat));  // ◀ W1
        t.last = t.pos;
    }
    assert(t.pebbles@.contains(t.last as nat));  // ◀ W1
}

} // verus!
