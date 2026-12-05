/* Guide for M162 (Point lookup across LSM levels).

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
  - From a terminal: `tools/check-file verus/medium/13_storage_engines/M162_lsm_point_lookup/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M162` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (routing tables, no LSM levels).
Assumed: Verus basics (fn, requires/ensures, while loops with invariants and decreases, u8/u32/
usize, Vec and v@, tuples, Option, match, spec fn, exists/forall), and M042's binary search.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A routing table t is a Vec of (dest, port) pairs: packets for dest leave through port.
// strict(t): the dests strictly increase, so each dest appears at most once.
spec fn strict(t: Seq<(u32, u8)>) -> bool {
    forall|a: int, b: int| 0 <= a < b < t.len() ==> t[a].0 < t[b].0
}

// port_of(t, d): the port listed for dest d (choose picks a position holding d), or None if
// no pair of t has dest d.
spec fn port_of(t: Seq<(u32, u8)>, d: u32) -> Option<u8> {
    if exists|m: int| 0 <= m < t.len() && t[m].0 == d {
        Some(t[choose|m: int| 0 <= m < t.len() && t[m].0 == d].1)
    } else {
        None
    }
}

// first_some(s, i): the first Some in s at or after position i; None if there is none. It is
// recursive on i + 1, indexed from the FRONT, so it needs `decreases s.len() - i`.
spec fn first_some(s: Seq<Option<u32>>, i: int) -> Option<u32>
    decreases s.len() - i,
{
    if i >= s.len() {
        None
    } else if s[i] is Some {
        s[i]
    } else {
        first_some(s, i + 1)
    }
}

// scan(t, d): a linear search for dest d. Some(j) points at d; None means d is not in t.
fn scan(t: &Vec<(u32, u8)>, d: u32) -> (r: Option<usize>)
    ensures
        r matches Some(j) ==> j < t.len() && t[j as int].0 == d,
        r is None ==> forall|m: int| 0 <= m < t.len() ==> t[m].0 != d,  // ◀ R1
{
    for j in 0..t.len()
        invariant
            forall|m: int| 0 <= m < j ==> t[m].0 != d,
    {
        if t[j].0 == d {
            return Some(j);
        }
    }
    None
}

// ==== Part R ==================================================================================

// R1 · a not-found clause in the callee's ensures, `r is None ==> forall|m| … t[m].0 != d`,
// changes the caller's CONTEXT: in the None arm it rules out every position, so the
// `exists` inside port_of is false and port_of(t@, d) is None, with no step. Without the clause
// a None from scan says nothing, and the caller cannot tell "absent" from "not looked at".
// (The step is in scan's ensures above; the failure shows here, in the caller.)
fn r1_port(t: &Vec<(u32, u8)>, d: u32) -> (p: Option<u8>)
    requires
        strict(t@),
    ensures
        p == port_of(t@, d),
{
    match scan(t, d) {
        Some(j) => Some(t[j].1),
        None => {
            // ? assert(!exists|m: int| 0 <= m < t.len() && t[m].0 == d);
            None
        },
    }
}

// R2 · the invariant `first_some(s@, i as int) == first_some(s@, 0)` changes the GOAL LIST: "the
// answer from i on is the whole answer". It holds at i = 0 trivially. A pass that goes on to
// i + 1 keeps it, because the verifier unfolds first_some(s@, i) one level by itself (the term
// is in the invariant) and, where s[i] is None, gets first_some(s@, i + 1). A `return` inside
// the loop proves the ensures from it there; after the loop i == s.len(), where it is None.
fn r2_first_some(s: &Vec<Option<u32>>) -> (r: Option<u32>)
    ensures
        r == first_some(s@, 0),
{
    let mut i: usize = 0;
    while i < s.len()
        invariant
            first_some(s@, i as int) == first_some(s@, 0),  // ◀ R2
        decreases s.len() - i,
    {
        // ? assert(first_some(s@, i as int) == first_some(s@, i + 1));
        match s[i] {
            Some(x) => {
                return Some(x);
            },
            None => {
                // ? assert(first_some(s@, i + 1) == first_some(s@, 0));
            },
        }
        i = i + 1;
    }
    None
}

// R3 · strict order changes the CONTEXT for a `choose`: `choose|m| P(m)` is SOME position with
// P, not necessarily the j the code found. The exists is known from j itself (t[j].0 == d),
// but the chosen position equals j only when two positions cannot hold the same dest: strict(t)
// gives that (the verifier uses it with no step). Without it, port_of may read another pair.
fn r3_hit(t: &Vec<(u32, u8)>, d: u32, j: usize) -> (p: u8)
    requires
        strict(t@),  // ◀ R3
        j < t.len(),
        t[j as int].0 == d,
    ensures
        port_of(t@, d) == Some(p),
{
    // ? assert(exists|m: int| 0 <= m < t.len() && t[m].0 == d);
    t[j].1
}

// head(t): the port of t's first pair, which is the port of its dest.
fn head(t: &Vec<(u32, u8)>) -> (p: u8)
    requires
        strict(t@),
        t.len() > 0,
    ensures
        port_of(t@, t[0].0) == Some(p),
{
    t[0].1
}

// R4 · a Vec of Vecs, `ts: &Vec<Vec<(u32, u8)>>`: `ts[i]` is table i (exec, a reference when
// passed as `&ts[i]`), and `ts[q]@` (spec) is that table's Seq, `ts@[q]@`. A requires about
// every table, with `#[trigger] ts[q]@`, gives strict(ts[i]@) where the code passes &ts[i].
// Inside a loop it is not known (loop isolation): restate it in the invariant, trigger included.
fn r4_count_zero_heads(ts: &Vec<Vec<(u32, u8)>>) -> (n: usize)
    requires
        forall|q: int| 0 <= q < ts.len() ==> strict(#[trigger] ts[q]@),
{
    let mut n: usize = 0;
    let mut i: usize = 0;
    while i < ts.len()
        invariant
            forall|q: int| 0 <= q < ts.len() ==> strict(#[trigger] ts[q]@),  // ◀ R4
            n <= i,
        decreases ts.len() - i,
    {
        if ts[i].len() > 0 && head(&ts[i]) == 0 {
            n = n + 1;
        }
        i = i + 1;
    }
    n
}

// ==== Part W ==================================================================================

// route(ts, d, i): the port for d in the first table at or after i that lists d; None if no
// table from i on lists d. (A router consults its tables in order: static routes first, then
// learned ones.)
spec fn route(ts: Seq<Vec<(u32, u8)>>, d: u32, i: int) -> Option<u8>
    decreases ts.len() - i,
{
    if i >= ts.len() {
        None
    } else if port_of(ts[i]@, d) is Some {
        port_of(ts[i]@, d)
    } else {
        route(ts, d, i + 1)
    }
}

// W1 · R1 + R2 + R3 + R4: look d up in the tables, first table first.
//   invariants: strict for every table, restated (R4), and "the answer from table i on is the
//   whole answer" (R2). Body: scan table i; Some(j) returns its port (R3 matches j with the
//   chosen position); None means table i does not list d (R1), so go on to i + 1.
fn w1_route(ts: &Vec<Vec<(u32, u8)>>, d: u32) -> (p: Option<u8>)
    requires
        forall|q: int| 0 <= q < ts.len() ==> strict(#[trigger] ts[q]@),
    ensures
        p == route(ts@, d, 0),
{
    let mut i: usize = 0;
    while i < ts.len()
        invariant
            forall|q: int| 0 <= q < ts.len() ==> strict(#[trigger] ts[q]@),  // ◀ W1
            route(ts@, d, i as int) == route(ts@, d, 0),  // ◀ W1
        decreases ts.len() - i,
    {
        match scan(&ts[i], d) {
            Some(j) => {
                return Some(ts[i][j].1);
            },
            None => {},
        }
        i = i + 1;
    }
    None
}

} // verus!
