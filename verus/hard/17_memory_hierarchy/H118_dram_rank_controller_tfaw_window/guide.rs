/* Guide for H118 (DRAM rank controller and the tFAW window).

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
  - From a terminal: `tools/check-file verus/hard/17_memory_hierarchy/H118_dram_rank_controller_tfaw_window/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus H118` runs every experiment
    and prints what it says. To try a step of the exercise, copy problem.rs, edit the copy and
    run `tools/check-file <copy>.rs`.
Part R: one entry per construct the exercise needs, on the guide's own objects: a toll plaza
with 3 lanes and a ghost log of the cars that passed (no DRAM, no banks, no timing table).
Part W: the window entries combined, on the plaza's lane-0 seconds.
Assumed: Verus basics (fn, requires/ensures, u64, enums, structs, Option, Vec and v@, &mut with
old/final, spec fn, proof fn, recursive spec fns with decreases), and the push/drop_last
extensionality step of a "latest event" spec fn.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A toll plaza with 3 lanes (0..2). Its ghost log lists (lane, second) for every car that
// passed, oldest first. lane_log(log, k) keeps the seconds of lane k's cars, oldest first.
pub open spec fn lane_log(log: Seq<(usize, u64)>, k: usize) -> Seq<u64>
    decreases log.len(),
{
    if log.len() == 0 {
        Seq::empty()
    } else if log.last().0 == k {
        lane_log(log.drop_last(), k).push(log.last().1)
    } else {
        lane_log(log.drop_last(), k)
    }
}

// newest(l): the latest second of l, None when l is empty.
pub open spec fn newest(l: Seq<u64>) -> Option<u64> {
    if l.len() == 0 { None } else { Some(l.last()) }
}

// A lane's booth caches its latest car and whether the lane is closed. Copy: reading v[k] copies.
#[derive(Clone, Copy)]
pub struct Lane {
    pub last: Option<u64>,
    pub closed: bool,
}

// hits(s, from, to): how many entries of s lie in [from, to). Peels the LAST entry.
pub open spec fn hits(s: Seq<u64>, from: int, to: int) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        hits(s.drop_last(), from, to) + if from <= s.last() < to { 1nat } else { 0nat }
    }
}

// ==== Part R ==================================================================================

// R1 · `#![trigger e]` right after `forall|k: usize|` changes the CONTEXT: the forall becomes a
// fact about k only where a term of e's shape is mentioned. A body with lets has no automatic
// trigger, so name one. Several `#![trigger …]` lines are alternatives: any one fires it. Here
// the first fires on the exec read lanes[k] (lanes@[k]); the second on lane_log(log, k), which
// the function below never mentions, so alone it leaves p unbounded.
pub open spec fn booths_ok(lanes: Seq<Lane>, log: Seq<(usize, u64)>) -> bool {
    forall|k: usize|
        #![trigger lanes[k as int]]  // ◀ R1
        #![trigger lane_log(log, k)]
        k < 3 ==> {
            let c = lanes[k as int];
            &&& c.last == newest(lane_log(log, k))
            &&& c.last matches Some(p) ==> p < 1_000_000
        }
}

fn r1_next_free(lanes: &Vec<Lane>, k: usize, Ghost(log): Ghost<Seq<(usize, u64)>>) -> (r: u64)
    requires
        lanes.len() == 3,
        k < 3,
        booths_ok(lanes@, log),
{
    let c = lanes[k];
    match c.last {
        Some(p) => p + 5,
        None => 0,
    }
}

// R2 · a window of the latest entries kept in a Vec changes the GOAL LIST of every append: the
// window clause (w.len() is min(3, s.len()), and w@[i] is entry s.len() - w.len() + i of s)
// must hold for s.push(t). push(t) adds the new entry; when the window was full, remove(0)
// drops the oldest, so final(w)@ is old(w)@.push(t) without its first entry.
pub open spec fn tail_ok(w: Seq<u64>, s: Seq<u64>) -> bool {
    &&& w.len() == if s.len() < 3 { s.len() } else { 3 }
    &&& forall|i: int| 0 <= i < w.len() ==> #[trigger] w[i] == s[s.len() - w.len() + i]
}

fn r2_slide(w: &mut Vec<u64>, Ghost(s): Ghost<Seq<u64>>, t: u64)
    requires
        tail_ok(old(w)@, s),
    ensures
        tail_ok(final(w)@, s.push(t)),
{
    let n = w.len();
    w.push(t);
    // ? assert(w@[w.len() - 1] == t);
    if n == 3 {
        w.remove(0);  // ◀ R2
    }
}

// R3 · a Vec of a Copy struct changes the CONTEXT in three ways: `let c = v[k];` is a copy, with
// c == v@[k]; `Lane { closed: true, ..c }` is c with one field replaced (the others are c's);
// and `v.set(k, c2)` gives final(v)@ == old(v)@.update(k, c2): slot k changes, every other slot
// keeps its value. `vec![c, c, c]` and `vec![c; 3]` each build a Vec of three copies. An Option
// field read in exec code: `c.last.is_some()` / `is_none()` return `c.last is Some` / `is None`,
// and `if let Some(p) = c.last { … }` knows `c.last == Some(p)` inside its branch.
fn r3_close(v: &mut Vec<Lane>, k: usize)
    requires
        k < old(v).len(),
    ensures
        final(v).len() == old(v).len(),
        final(v)@[k as int].closed,
        final(v)@[k as int].last == old(v)@[k as int].last,
        forall|j: int| 0 <= j < old(v).len() && j != k ==> final(v)@[j] == old(v)@[j],
{
    let c = v[k];
    let c2 = Lane { closed: true, ..c };
    // ? assert(c2.last == c.last);
    // ? let b = c.last.is_none(); assert(b == (c.last is None));
    // ? if let Some(p) = c.last { assert(c.last == Some(p)); }
    // ? let w = vec![c, c, c]; assert(w.len() == 3 && w@[2] == c);
    // ? let w = vec![c; 3]; assert(w.len() == 3 && w@[2] == c);
    v.set(k, c2);  // ◀ R3
}

// R4 · `assert(log.push(x).drop_last() =~= log);` changes the CONTEXT for a FILTERED log: with
// it, lane_log(log.push((k, t)), k2) steps back to lane_log(log, k2) for every lane k2, the
// pushing lane (which gains t at the end) and the others (unchanged). One assert serves the
// whole forall over k2.
proof fn r4_push(log: Seq<(usize, u64)>, k: usize, t: u64)
    ensures
        forall|k2: usize| #[trigger] lane_log(log.push((k, t)), k2)
            == if k2 == k { lane_log(log, k2).push(t) } else { lane_log(log, k2) },
{
    // ? assert(log.push((k, t)).last() == (k, t));
    assert(log.push((k, t)).drop_last() =~= log);  // ◀ R4
}

// R5 · induction on a log, with a two-index ensures, changes the GOAL LIST: the recursive call
// on log.drop_last() puts the induction hypothesis in the CONTEXT for every pair i <= j (not
// only neighbours), and the new entry gets its facts about the old last entries from the
// legality of the last step. Here that legality is a spec fn of the filtered Seq of
// log.drop_last() (spaced_ok on cars(…)), and the filter tests an enum variant; then the solver
// does not line cars(log) up with the push by itself. Asserting the push form names the new
// entry's place, and the foralls follow.
// Lane 0's booth also logs (event, second) pairs: Car(plate) for a car, Beep for a heartbeat.
#[derive(Clone, Copy)]
pub enum Ev {
    Car(u32),
    Beep,
}

// cars(log): the seconds of the Car events, oldest first.
pub open spec fn cars(log: Seq<(Ev, u64)>) -> Seq<u64>
    decreases log.len(),
{
    if log.len() == 0 {
        Seq::empty()
    } else if log.last().0 is Car {
        cars(log.drop_last()).push(log.last().1)
    } else {
        cars(log.drop_last())
    }
}

// A car at second t is spaced after a: 2 s after the previous car, 10 s after the one before it.
pub open spec fn spaced_ok(prev: Seq<u64>, at: u64) -> bool {
    &&& prev.len() >= 1 ==> prev.last() + 2 <= at
    &&& prev.len() >= 2 ==> prev[prev.len() - 2] + 10 <= at
}

pub open spec fn gapped(log: Seq<(Ev, u64)>) -> bool
    decreases log.len(),
{
    log.len() == 0 || (gapped(log.drop_last())
        && (log.last().0 is Car ==> spaced_ok(cars(log.drop_last()), log.last().1)))
}

proof fn r5_sorted(log: Seq<(Ev, u64)>)
    requires
        gapped(log),
    ensures
        forall|i: int, j: int| 0 <= i <= j < cars(log).len() ==> cars(log)[i] <= cars(log)[j],
        forall|i: int, j: int| 0 <= i && i + 2 <= j < cars(log).len()
            ==> cars(log)[i] + 10 <= cars(log)[j],
    decreases log.len(),
{
    if log.len() > 0 {
        r5_sorted(log.drop_last());  // ◀ R5
        if log.last().0 is Car {
            // ? assert(cars(log).last() == log.last().1);
            assert(cars(log) == cars(log.drop_last()).push(log.last().1));  // ◀ R5
        }
    }
}

// R6 · a lemma whose `requires` quantifies over an index range, called recursively on
// s.drop_last(), changes the GOAL at the call: the range must fit the shorter Seq. Here
// "the first m entries are below lo"; when m == s.len() the call moves to m - 1 (the last entry
// is then below lo, so it is not a hit). The probe is the call without that shift.
proof fn r6_after(s: Seq<u64>, lo: int, hi: int, m: int)
    requires
        0 <= m <= s.len(),
        forall|k: int| 0 <= k < m ==> s[k] < lo,
    ensures
        hits(s, lo, hi) <= s.len() - m,
    decreases s.len(),
{
    if s.len() > 0 {
        // ? r6_after(s.drop_last(), lo, hi, m);
        r6_after(s.drop_last(), lo, hi, if m == s.len() { m - 1 } else { m });  // ◀ R6
    }
}

// ==== Part W ==================================================================================

// W1 · R5 + R6: entries sorted, and any two entries two places apart at least 10 seconds apart
// (what r5_sorted gives for cars(log)), so a 10-second window [t, t + 10) holds at most 2 of
// them. The neighbour spacing 2 alone would allow 5. Induction peeling the last entry: the
// recursive call covers a last entry outside the window. Inside it, s[n - 3] + 10 <= s[n - 1]
// < t + 10 puts s[n - 3], and by sortedness every earlier entry, below t, so r6_after at
// m = n - 2 leaves at most one hit in r. With n <= 2, r6_after at m = 0.
proof fn w1_window(s: Seq<u64>, t: int)
    requires
        forall|i: int, j: int| 0 <= i <= j < s.len() ==> s[i] <= s[j],
        forall|i: int, j: int| 0 <= i && i + 2 <= j < s.len() ==> s[i] + 10 <= s[j],
    ensures
        hits(s, t, t + 10) <= 2,
    decreases s.len(),
{
    if s.len() > 0 {
        let n = s.len() as int;
        let r = s.drop_last();
        w1_window(r, t);  // ◀ W1
        if t <= s.last() < t + 10 {
            if n >= 3 {
                r6_after(r, t, t + 10, n - 2);  // ◀ W1
            } else {
                r6_after(r, t, t + 10, 0);  // ◀ W1
            }
        }
    }
}

} // verus!
