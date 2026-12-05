/* Guide for E132 (FIFO's Belady anomaly).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). A failing `by (compute_only)` probe stops Verus
    with one error and no `verification results` line: that is its answer.
  - When a postcondition fails, the ✔/✘ tree under the error (--expand-errors) shows which part
    the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/easy/E132_fifo_belady_anomaly/guide.rs` verifies the
    file as it stands; `tools/guide_sync.py -v verus E132` runs every experiment and prints what
    it says.
Part R: one entry per construct the exercise needs, on the guide's own objects (an MRU cache,
not FIFO).
Assumed: Verus basics (spec fn with decreases, proof fn, requires/ensures, assert), Seq and
seq![..] literals, E035 (by (compute) evaluates a closed term) and E070 (by (compute_only)).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// has(xs, p): p occurs in xs. Written as a recursion on xs, not with xs.contains(p) (see R2).
pub open spec fn has(xs: Seq<nat>, p: nat) -> bool
    decreases xs.len(),
{
    if xs.len() == 0 { false } else { xs.last() == p || has(xs.drop_last(), p) }
}

// An MRU cache (evict the most recently loaded page) with k frames, as a Seq of resident pages,
// newest at the end. mru_step: a hit leaves the cache alone; a miss loads the page, first
// dropping the newest one when all k frames are full.
pub open spec fn mru_step(cache: Seq<nat>, k: nat, page: nat) -> Seq<nat> {
    if has(cache, page) {
        cache
    } else if cache.len() < k {
        cache.push(page)
    } else {
        cache.drop_last().push(page)
    }
}

// mru_hits(trace, k, cache): how many accesses of trace find their page resident, starting from
// cache. The cache is threaded through the recursion: each access sees the state the previous
// ones left.
pub open spec fn mru_hits(trace: Seq<nat>, k: nat, cache: Seq<nat>) -> nat
    decreases trace.len(),
{
    if trace.len() == 0 {
        0
    } else {
        (if has(cache, trace[0]) { 1nat } else { 0nat }) + mru_hits(trace.drop_first(), k, mru_step(cache, k, trace[0]))
    }
}

// ==== Part R ==================================================================================

// R1 · `assert(F) by (compute_only);` on a simulation changes the GOAL: Verus's interpreter
// evaluates F alone, and F is known afterwards. It handles Seq values as well as numbers:
// seq![..] literals, push, drop_first, drop_last, len and indexing, through every level of the
// recursion, carrying the frames from one access to the next. The SMT solver unfolds each
// recursive call one level only, so a plain assert fails. A wrong count stops Verus with
// "expression simplifies to `a == b`, which evaluates to false".
// Trace 1 2 3 1 3 with 2 frames: [1], [1 2], miss on 3 drops 2: [1 3], hit 1, hit 3.
proof fn r1_simulate()
    ensures
        mru_hits(seq![1, 2, 3, 1, 3], 2, seq![]) == 2,
{
    // ? assert(mru_hits(seq![1, 2, 3, 1, 3], 2, seq![]) == 2);
    // ? assert(mru_hits(seq![1, 2, 3, 1, 3], 2, seq![]) == 3) by (compute_only);
    assert(mru_hits(seq![1, 2, 3, 1, 3], 2, seq![]) == 2) by (compute_only);  // ◀ R1
}

// R2 · membership the interpreter can evaluate changes the GOAL: has(xs, p) is a recursion, so
// by (compute_only) unfolds it down to `true` or `false`. xs.contains(p) is defined with
// `exists|i| ...`, a quantifier the interpreter cannot decide: it stops with
// "assert_by_compute_only failed to simplify down to true. Instead got: (exists |i| ...)".
// That is why every spec fn evaluated by computation uses a recursive membership fn.
proof fn r2_membership()
    ensures
        has(seq![3, 1, 2], 3),
{
    // ? assert(seq![3nat, 1, 2].contains(3)) by (compute_only);
    assert(has(seq![3, 1, 2], 3)) by (compute_only);  // ◀ R2
}

} // verus!
