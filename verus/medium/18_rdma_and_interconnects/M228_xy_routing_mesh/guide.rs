/* Guide for M228 (XY routing on a 4x4 mesh).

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
  - From a terminal: `tools/check-file verus/medium/18_rdma_and_interconnects/M228_xy_routing_mesh/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M228` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (lift rides between floors of
two towers, and the tickets they get; nothing about the network).
Assumed: Verus basics (fn, requires/ensures, while loops with invariants and decreases, loop
isolation, u8, Vec and v@, Vec::push of a struct, spec fn, match on an enum).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A lift moves one floor per ride, Up or Down, in tower 0 or tower 1 (floors 0..9).
enum Way {
    Up,
    Down,
}

struct Ride {
    tower: u8,
    from: u8,
    way: Way,
}

// The floor a ride stops at.
spec fn stop(c: Ride) -> int {
    match c.way {
        Way::Up => c.from + 1,
        Way::Down => c.from - 1,
    }
}

// How many floors lie between lo and hi (in either order).
spec fn gap(lo: int, hi: int) -> int {
    if lo < hi { hi - lo } else { lo - hi }
}

// The ticket a ride gets: tower 0 gives 0..9, tower 1 gives 20..29; within a tower, Up rides
// count up from the floor and Down rides count up as the floor goes down.
spec fn ticket(c: Ride) -> int {
    match c.way {
        Way::Up => 20 * c.tower + c.from,
        Way::Down => 20 * c.tower + 9 - c.from,
    }
}

// ==== Part R ==================================================================================

// R1 · a cursor p that walks from s toward t, up or down, keeps the two-sided invariant
// `s <= p <= t || t <= p <= s`. It changes the CONTEXT: with it, a step toward t moves p one
// floor further from s, so a count tied to p by `gap(s, p)` grows by exactly one.
fn r1_count(s: u8, t: u8) -> (n: u8)
    requires
        s < 10 && t < 10,
    ensures
        n == gap(s as int, t as int),
{
    let mut p: u8 = s;
    let mut n: u8 = 0;
    while p != t
        invariant
            s < 10 && t < 10,
            s <= p <= t || t <= p <= s,  // ◀ R1
            n == gap(s as int, p as int),
        decreases gap(p as int, t as int),
    {
        // ? assert(s <= p);
        if p < t {
            p = p + 1;
        } else {
            p = p - 1;
        }
        n = n + 1;
    }
    n
}

// R2 · a fact about the FIRST entry, `v.len() > 0 ==> v[0].from == s`, is an invariant of its
// own. It changes the GOAL LIST: the push into an empty v must put s first, and the length
// invariant says what p is then (v.len() == 0 gives gap(s, p) == 0, so p == s).
fn r2_first(s: u8, t: u8) -> (v: Vec<Ride>)
    ensures
        v.len() > 0 ==> v[0].from == s,
{
    let mut v: Vec<Ride> = Vec::new();
    let mut p: u8 = s;
    while p != t
        invariant
            s <= p <= t || t <= p <= s,
            v.len() == gap(s as int, p as int),
            v.len() > 0 ==> v[0].from == s,  // ◀ R2
        decreases gap(p as int, t as int),
    {
        // ? assert(v.len() == 0 ==> p == s);
        if p < t {
            v.push(Ride { tower: 0, from: p, way: Way::Up });
            p = p + 1;
        } else {
            v.push(Ride { tower: 0, from: p, way: Way::Down });
            p = p - 1;
        }
    }
    v
}

// R3 · "the last ride stops at the cursor", `v.len() > 0 ==> stop(v[v.len() - 1]) == p`,
// changes the CONTEXT: it carries contiguity. The pairwise clause speaks only of pairs already
// in v; the new ride starts at p, so the new pair (last, new) joins up only if the verifier
// knows where the last ride stopped.
fn r3_chain(s: u8, t: u8) -> (v: Vec<Ride>)
    ensures
        forall|k: int| 0 <= k < v.len() - 1 ==> v[k + 1].from == stop(v[k]),
{
    let mut v: Vec<Ride> = Vec::new();
    let mut p: u8 = s;
    while p != t
        invariant
            v.len() > 0 ==> stop(v[v.len() - 1]) == p,  // ◀ R3
            forall|k: int| 0 <= k < v.len() - 1 ==> v[k + 1].from == stop(v[k]),
        decreases gap(p as int, t as int),
    {
        if p < t {
            v.push(Ride { tower: 0, from: p, way: Way::Up });
            p = p + 1;
        } else {
            v.push(Ride { tower: 0, from: p, way: Way::Down });
            p = p - 1;
        }
    }
    v
}

// R4 · a strictly increasing property over ALL pairs, `forall|i, j| i < j ==> f(v[i]) < f(v[j])`,
// needs a bound "everything so far is below the next one": forall|k| f(v[k]) < N, where N is
// f of the entry the loop pushes next, written from the cursor. It changes the CONTEXT at the
// push: each new pair (k, new) is one instance of the bound, so the pairs survive the push, and
// the bound survives because the new entry's f is below the next N.
fn r4_tickets(s: u8, t: u8) -> (v: Vec<Ride>)
    ensures
        forall|i: int, j: int| 0 <= i < j < v.len() ==> ticket(v[i]) < ticket(v[j]),
{
    let mut v: Vec<Ride> = Vec::new();
    let mut p: u8 = s;
    while p != t
        invariant
            s <= p <= t || t <= p <= s,
            forall|i: int, j: int| 0 <= i < j < v.len() ==> ticket(v[i]) < ticket(v[j]),
            forall|k: int| 0 <= k < v.len() ==> ticket(v[k]) < (if s < t { p as int } else { 9 - p }),  // ◀ R4
            // ? forall|k: int| 0 <= k < v.len() ==> ticket(v[k]) < (if s < t { p } else { 9 - p }),
        decreases gap(p as int, t as int),
    {
        if p < t {
            v.push(Ride { tower: 0, from: p, way: Way::Up });
            p = p + 1;
        } else {
            v.push(Ride { tower: 0, from: p, way: Way::Down });
            p = p - 1;
        }
    }
    v
}

// R5 · a second loop forgets what held when the first loop ended (here p == t), exactly as it
// forgets the `requires`: loop isolation. Restating that exit fact as an invariant changes the
// CONTEXT inside the second loop. It holds on entry, and the second loop never changes p.
fn r5_then(s: u8, t: u8) -> (w: Vec<u8>)
    ensures
        forall|k: int| 0 <= k < w.len() ==> w[k] == t,
{
    let mut p: u8 = s;
    while p != t
        decreases gap(p as int, t as int),
    {
        if p < t {
            p = p + 1;
        } else {
            p = p - 1;
        }
    }
    let mut w: Vec<u8> = Vec::new();
    let mut i: u8 = 0;
    while i < 3
        invariant
            p == t,  // ◀ R5
            forall|k: int| 0 <= k < w.len() ==> w[k] == t,
        decreases 3 - i,
    {
        w.push(p);
        i = i + 1;
    }
    w
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3 + R4: one lift trip in tower 0 from floor s to floor t, one ride per floor.
// The rides join up (R3), start at s (R2), end at t, number gap(s, t) (R1), stay on floors
// 0..9, and their tickets strictly increase (R4).
fn w1_trip(s: u8, t: u8) -> (v: Vec<Ride>)
    requires
        s < 10 && t < 10,
    ensures
        v.len() == gap(s as int, t as int),
        forall|k: int| 0 <= k < v.len() ==> v[k].from < 10,
        v.len() > 0 ==> v[0].from == s,
        forall|k: int| 0 <= k < v.len() - 1 ==> v[k + 1].from == stop(v[k]),
        v.len() > 0 ==> stop(v[v.len() - 1]) == t,
        forall|i: int, j: int| 0 <= i < j < v.len() ==> ticket(v[i]) < ticket(v[j]),
{
    let mut v: Vec<Ride> = Vec::new();
    let mut p: u8 = s;
    while p != t
        invariant
            s < 10 && t < 10,
            s <= p <= t || t <= p <= s,  // ◀ W1
            v.len() == gap(s as int, p as int),
            v.len() > 0 ==> v[0].from == s,
            v.len() > 0 ==> stop(v[v.len() - 1]) == p,  // ◀ W1
            forall|k: int| 0 <= k < v.len() ==> v[k].from < 10,
            forall|k: int| 0 <= k < v.len() - 1 ==> v[k + 1].from == stop(v[k]),
            forall|i: int, j: int| 0 <= i < j < v.len() ==> ticket(v[i]) < ticket(v[j]),
            forall|k: int| 0 <= k < v.len() ==> ticket(v[k]) < (if s < t { p as int } else { 9 - p }),  // ◀ W1
        decreases gap(p as int, t as int),
    {
        if p < t {
            v.push(Ride { tower: 0, from: p, way: Way::Up });
            p = p + 1;
        } else {
            v.push(Ride { tower: 0, from: p, way: Way::Down });
            p = p - 1;
        }
    }
    v
}

// W2 · R4 across a turn: a trip in two legs, tower 0 from s to t, then tower 1 from a to b.
// The second loop restates the first loop's facts, with the length grown by gap(a, q), and its
// own next-ticket bound. That bound already holds at the turn: the first loop's bound says
// every tower-0 ticket is at most 9, below every tower-1 ticket.
fn w2_legs(s: u8, t: u8, a: u8, b: u8) -> (v: Vec<Ride>)
    requires
        s < 10 && t < 10 && a < 10 && b < 10,
    ensures
        v.len() == gap(s as int, t as int) + gap(a as int, b as int),
        forall|i: int, j: int| 0 <= i < j < v.len() ==> ticket(v[i]) < ticket(v[j]),
{
    let mut v: Vec<Ride> = Vec::new();
    let mut p: u8 = s;
    while p != t
        invariant
            s < 10 && t < 10,
            s <= p <= t || t <= p <= s,
            v.len() == gap(s as int, p as int),
            forall|i: int, j: int| 0 <= i < j < v.len() ==> ticket(v[i]) < ticket(v[j]),
            forall|k: int| 0 <= k < v.len() ==> ticket(v[k]) < (if s < t { p as int } else { 9 - p }),  // ◀ W2
        decreases gap(p as int, t as int),
    {
        if p < t {
            v.push(Ride { tower: 0, from: p, way: Way::Up });
            p = p + 1;
        } else {
            v.push(Ride { tower: 0, from: p, way: Way::Down });
            p = p - 1;
        }
    }
    // ? assert(forall|k: int| 0 <= k < v.len() ==> ticket(v[k]) <= 9);
    let mut q: u8 = a;
    while q != b
        invariant
            a < 10 && b < 10,
            a <= q <= b || b <= q <= a,
            v.len() == gap(s as int, t as int) + gap(a as int, q as int),  // ◀ W2
            forall|i: int, j: int| 0 <= i < j < v.len() ==> ticket(v[i]) < ticket(v[j]),
            forall|k: int| 0 <= k < v.len() ==> ticket(v[k]) < (if a < b { 20 + q } else { 29 - q }),  // ◀ W2
        decreases gap(q as int, b as int),
    {
        if q < b {
            v.push(Ride { tower: 1, from: q, way: Way::Up });
            q = q + 1;
        } else {
            v.push(Ride { tower: 1, from: q, way: Way::Down });
            q = q - 1;
        }
    }
    v
}

} // verus!
