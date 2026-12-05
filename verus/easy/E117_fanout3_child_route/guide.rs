/* Guide for E117 (Route a key in a fan-out-3 node).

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
  - From a terminal: `tools/check-file verus/easy/E117_fanout3_child_route/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E117` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects (page fill
levels, buffer-frame hit counts, a node with ONE separator; no three-way routing).
Assumed: Verus basics (exec fn, requires/ensures, u8/u32/u64/usize, assert, if/else).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// None: every entry works on plain integers. A page here has 128 bytes, so `used` bytes of it
// are in use for some 0 <= used <= 128.

// ==== Part R ==================================================================================

// R1 · an if-else chain `if c { … } else if d { … } else { … }` changes the CONTEXT of each
// branch: a branch knows its own condition and the NEGATION of every earlier one. So the
// `else if used < 128` branch knows used != 0 as well, and the final `else` knows !(used < 128),
// that is 128 <= used. (`r` starts at 9 so that the function still compiles with a step
// commented out.)
fn r1_fill_band(used: u64) -> (r: u8)
    ensures
        used == 0 ==> r == 0,
        0 < used < 128 ==> r == 1,
        128 <= used ==> r == 2,
{
    let mut r: u8 = 9;
    if used == 0 {
        r = 0;
    } else if used < 128 {
        // ? assert(used != 0);
        r = 1;  // ◀ R1
    } else {
        // ? assert(128 <= used);
        r = 2;
    }
    r
}

// R2 · `ensures r == c <==> P` changes the GOAL LIST: it is two goals at every return,
// `r == c ==> P` (c is returned only where P holds) and `P ==> r == c` (wherever P holds, c is
// returned). A function that returns c everywhere, or nowhere, fails one of the two. A frame's
// hit count `hits` makes it hot (1) from 8 hits on, and cold (0) below.
fn r2_hot_frame(hits: u32) -> (r: usize)
    ensures
        r == 1 <==> 8 <= hits,
{
    let mut r: usize = 0;
    if 8 <= hits {
        r = 1;  // ◀ R2
    }
    // ? r = 1;
    r
}

// R3 · the half-open convention changes the GOAL: in a node with ONE separator s, child 0
// holds k < s and child 1 holds s <= k. The clause `s <= k` (not `s < k`) puts a key equal to
// s in child 1, the child on the separator's RIGHT. A strict test `k < s` sends k == s to the
// else branch, which is exactly that. The probe sends equal keys left instead.
fn r3_route_one_sep(s: u64, k: u64) -> (r: usize)
    ensures
        r == 0 <==> k < s,
        r == 1 <==> s <= k,
{
    let mut r: usize = 1;
    if k < s {
        r = 0;
    }
    // ? assert(k == s ==> r == 1);
    // ? if k == s { r = 0; }
    r
}

// R4 · `requires lo < hi` changes the CONTEXT: the function may assume the bounds are in order,
// so a key below lo is also below hi with no test of hi at all. Here a page's key range is
// [lo, hi), and r is "k lies before the page": the second clause needs the order of lo and hi.
fn r4_before_page(lo: u64, hi: u64, k: u64) -> (r: bool)
    requires lo < hi,  // ◀ R4
    ensures
        r <==> k < lo,
        r ==> k < hi,
{
    // ? assert(k < lo ==> k < hi);
    k < lo
}

} // verus!
