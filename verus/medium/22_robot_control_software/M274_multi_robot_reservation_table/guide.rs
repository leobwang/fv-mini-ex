/* Guide for M274 (Multi-robot reservation table: no vertex or swap conflicts).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). Other probes are broken alternatives that show
    an error on purpose.
  - When a check built from a spec fn fails, the ✔/✘ tree under the error (--expand-errors) shows
    which part the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/medium/22_robot_control_software/M274_multi_robot_reservation_table/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M274` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no plans, no pairs of robots).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, Vec and v@, Seq, spec fn,
proof fn, a struct with a wf predicate).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A room's temperature log s, in degrees, one reading per minute. Minute k is hot when its reading
// is above 90, or when it and the next one are both above 70. A room overheats when some minute is
// hot. Two alternatives in one named spec fn: `hot` is the trigger of the `exists`.
spec fn hot(s: Seq<u8>, k: int) -> bool {
    s[k] > 90 || (k + 1 < s.len() && s[k] > 70 && s[k + 1] > 70)
}

spec fn overheats(s: Seq<u8>) -> bool {
    exists|k: int| 0 <= k < s.len() && #[trigger] hot(s, k)
}

// Tag numbers in strictly increasing order: a condition on every pair, earlier one first.
spec fn rising(v: Seq<u32>) -> bool {
    forall|i: int, j: int| 0 <= i < j < v.len() ==> #[trigger] v[i] < #[trigger] v[j]
}

// The rooms of one wing of a building: room i has the log rooms[i].
struct Wing {
    rooms: Vec<Vec<u8>>,
}

impl Wing {
    // Every room has at least one reading.
    spec fn ready(&self) -> bool {
        forall|i: int| 0 <= i < self.rooms.len() ==> (#[trigger] self.rooms[i]).len() >= 1
    }
}

// ==== Part R ==================================================================================

// R1 · a GOAL `exists|k| P(k)`: the verifier does not search for the k. It uses a k only when the
// trigger term is written down for it. The trigger of `overheats` is `hot(s, k)`, so a fact about
// s[k] alone does not help: name the minute with `assert(hot(s, k));`.
proof fn r1_witness(s: Seq<u8>, k: int)
    requires
        0 <= k,
        k + 1 < s.len(),
        s[k] == 80,
        s[k + 1] == 75,
    ensures
        overheats(s),
{
    // ? assert(overheats(s));
    assert(hot(s, k));  // ◀ R1
}

// R2 · a search loop that returns a bool, `r == exists …`. Two returns, two goals. `true` needs a
// witness (R1). `false` needs "no k at all": the invariant collects "none so far", and at the end
// of the loop "so far" is everything.
fn r2_search(v: &Vec<u8>) -> (r: bool)
    ensures
        r == overheats(v@),
{
    for i in 0..v.len()
        invariant
            forall|k: int| 0 <= k < i ==> !hot(v@, k),  // ◀ R2
    {
        if v[i] > 90 || (i + 1 < v.len() && v[i] > 70 && v[i + 1] > 70) {
            assert(hot(v@, i as int));
            return true;
        }
        // ? assert(!hot(v@, i as int));
    }
    false
}

// R3 · `let k = choose|k| P(k);` changes the CONTEXT: when `exists|k| P(k)` is known, k is one value
// with P(k). Nothing else is known about it. It turns a known `exists` into a value to work with,
// for instance as the witness of another `exists`. Here: one more reading does not undo overheating.
proof fn r3_choose(s: Seq<u8>, x: u8)
    ensures
        overheats(s) ==> overheats(s.push(x)),
{
    if overheats(s) {
        let k = choose|k: int| 0 <= k < s.len() && hot(s, k);
        // ? assert(0 <= k < s.len() && hot(s, k));
        // ? assert(hot(s, 0));
        assert(hot(s.push(x), k));  // ◀ R3
    }
}

// R4 · loop isolation changes the CONTEXT: inside a loop the function's `requires`, and what an
// earlier `if … return` has established, are NOT known. Restate them as invariants. `&w.rooms[i]`
// borrows one inner Vec.
fn r4_restate(w: &Wing, from: usize) -> (n: usize)
    requires
        w.ready(),
    ensures
        n <= w.rooms.len(),
{
    if from >= 60 {
        return 0;
    }
    let mut n: usize = 0;
    for i in 0..w.rooms.len()
        invariant
            w.ready(),  // ◀ R4
            from < 60,  // ◀ R4
            n <= i,
    {
        let room = &w.rooms[i];
        let first = room[0];
        let minute = from as u8 + 1;
        if first > minute {
            n = n + 1;
        }
    }
    n
}

// R5 · `assert forall|i| R(i) implies Q(i) by { … }` changes the CONTEXT: a lemma call is about one
// value, and here the block makes the call for an arbitrary i. Afterwards Q is known for all i.
// r3_choose is used backwards: rooms[i] cannot overheat, or rooms[i].push(x) would too.
proof fn r5_all(rooms: Seq<Seq<u8>>, x: u8)
    requires
        forall|i: int| 0 <= i < rooms.len() ==> !#[trigger] overheats(rooms[i].push(x)),
    ensures
        forall|i: int| 0 <= i < rooms.len() ==> !#[trigger] overheats(rooms[i]),
{
    assert forall|i: int| 0 <= i < rooms.len() implies !#[trigger] overheats(rooms[i]) by {
        r3_choose(rooms[i], x);  // ◀ R5
    }
}

// R6 · a condition on every pair i < j, after `push(x)`, changes the GOAL LIST: it must be shown for
// the NEW pairs. These are (k, last) for every old k: the new entry is always the later one. The old
// pairs need nothing.
fn r6_push(v: &mut Vec<u32>, x: u32) -> (ok: bool)
    requires
        rising(old(v)@),
    ensures
        rising(final(v)@),
{
    let n = v.len();
    if n > 0 && v[n - 1] >= x { return false; }  // ◀ R6
    v.push(x);
    // ? assert forall|i: int, j: int| 0 <= i < j < n implies v[i] < v[j] by {}
    // ? assert(forall|k: int| 0 <= k < n ==> v[k] < v[n as int]);
    true
}

// R7 · mentioning a trigger changes the CONTEXT: a known `forall` is used only where its trigger, here
// a spec fn call, is written down.
// `!overheats(s)` is such a fact: "for every minute k, not hot(s, k)". A goal about s[k] does not
// mention `hot`, so nothing happens until a line says `hot(s, k)`.
proof fn r7_mention(s: Seq<u8>, k: int)
    requires
        !overheats(s),
        0 <= k < s.len(),
    ensures
        s[k] <= 90,
{
    // ? assert(s[k] <= 90);
    assert(!hot(s, k));  // ◀ R7
}

// ==== Part W ==================================================================================

// W1 · R2 + R4: a search over the rooms, with r2_search as the test for one room. The invariant is
// about whole rooms, "no room before i overheats", and the early return needs no step: r2_search's
// ensures already mentions `overheats` for the room that was found.
fn w1_all_cool(w: &Wing) -> (ok: bool)
    ensures
        ok <==> forall|i: int| 0 <= i < w.rooms.len() ==> !#[trigger] overheats(w.rooms[i]@),
{
    for i in 0..w.rooms.len()
        invariant
            forall|k: int| 0 <= k < i ==> !#[trigger] overheats(w.rooms[k]@),  // ◀ W1
    {
        if r2_search(&w.rooms[i]) {
            return false;
        }
        // ? assert(!overheats(w.rooms[i as int]@));
    }
    true
}

} // verus!
