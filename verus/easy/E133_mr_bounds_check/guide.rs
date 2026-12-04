/* Guide for E133 (Access inside a memory region).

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
  - From a terminal: `tools/check-file verus/easy/E133_mr_bounds_check/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E133` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects (a run of u32
page numbers in a buffer pool, not byte addresses).
Assumed: Verus basics (fn, requires/ensures, let, u32/u64, bool, `as int`).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A buffer pool hands out runs of pages. A run is its first page number `first` and its page
// count `count`: it covers pages first, first + 1, ..., first + count - 1, and its end page
// number (one past the last page) is first + count.

// ==== Part R ==================================================================================

// R1 · `requires` changes the CONTEXT: a bound on a sum, written over int (`first as int +
// count as int <= u32::MAX`), is known in the body, so the exec `first + count` has no overflow
// to fear. In spec code `+` on u32 values is already int arithmetic and never overflows, so the
// `as int` only makes that visible. One more `+ 1` is not covered: the bound is exact.
fn r1_run_end(first: u32, count: u32) -> (e: u32)
    requires
        first as int + count as int <= u32::MAX,  // ◀ R1
    ensures
        e == first + count,
{
    // ? assert(first + count <= u32::MAX);
    // ? let bad: u32 = first + count + 1;
    first + count
}

// R2 · `A && B` in exec code changes the CONTEXT of B: B is evaluated only when A is true, so B's
// goals are checked knowing A. To test x + k <= e without computing the exec x + k (which can
// overflow), move x across: k <= e - x. That subtraction underflows when x > e, so test x <= e
// first and join the two tests with &&.
fn r2_room_before(e: u32, x: u32, k: u32) -> (r: bool)
    ensures
        r <==> x as int + k as int <= e as int,
{
    // ? let bad: bool = x + k <= e;
    // ? let bad: bool = k <= e - x && x <= e;
    x <= e &&  // ◀ R2
    k <= e - x
}

// R3 · `ensures r <==> (P && Q)` on a bool result adds TWO goals to the GOAL LIST at every
// return: r ==> P && Q (never say yes wrongly) and P && Q ==> r (never say no wrongly). So every
// conjunct needs its own test (drop one and the first goal fails), and no test may be stricter
// than its conjunct: `<` for `<=` rejects the boundary case, here the page just past the run's
// last page, which the `<=` admits.
fn r3_page_in_closed_run(first: u32, e: u32, p: u32) -> (r: bool)
    ensures
        r <==> (first <= p && p <= e),
{
    // ? return first <= p && p < e;
    first <= p &&  // ◀ R3
    p <= e
}

} // verus!
