/* Guide for M177 (Deficit round robin turn).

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
  - From a terminal: `tools/check-file verus/medium/14_packet_processing_and_networking/M177_drr_scheduler_turn/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M177` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects (jobs with u16
sizes and a budget: no packets, no queues, no deficit). There is no Part W: R4 already combines
R2 and R3 in one loop.
Assumed: Verus basics (fn, requires/ensures, while loops with invariants and decreases, loop
isolation, u16/u32/usize, Vec and v@, tuples, spec fn, proof fn).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// load(s) = the total size of the jobs in s. Like most recursive spec fns on sequences it peels
// off the LAST element: load(s) is defined from load(s.drop_last()).
pub open spec fn load(s: Seq<u16>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { load(s.drop_last()) + s.last() }
}

// ==== Part R ==================================================================================

// R1 · a ghost parameter `Ghost(m): Ghost<int>` changes the CONTEXT: m is a spec value the
// `requires` can use, here to chain two bounds a < m <= b, and the code never reads it. The chain
// a < m, m <= b <= 0x7FFF_FFFF is linear, so the verifier follows it by itself: a + b fits a u32.
// A caller passes `Ghost(e)` and must prove the `requires` with m := e.
fn r1_total(a: u32, b: u32, Ghost(m): Ghost<int>) -> (t: u32)
    requires
        a < m,  // ◀ R1
        m <= b,
        b <= 0x7FFF_FFFF,
    ensures
        t == a + b,
{
    // ? assert(a + b < 0xFFFF_FFFF);
    // ? let bad: u32 = a + b + b;
    a + b
}

fn r1_caller() -> (t: u32)
    ensures
        t == 13,
{
    // ? let u = r1_total(7, 10, Ghost(5));
    r1_total(3, 10, Ghost(5))
}

// R2 · a loop condition `i < v.len() && v[i] <= t` changes the CONTEXT twice. In the condition,
// `&&` evaluates v[i] knowing i < v.len(), so the read is in bounds. After the loop the negated
// condition is known: i == v.len(), or v[i] > t. The scan stops at the first element that
// fails the test, and the code after the loop learns why it stopped.
fn r2_run_small(v: &Vec<u16>, t: u16) -> (i: usize)
    ensures
        i <= v.len(),
        forall|k: int| 0 <= k < i ==> v[k] <= t,
        i < v.len() ==> v[i as int] > t,
{
    let mut i: usize = 0;
    while i < v.len()
        && v[i] <= t  // ◀ R2
        invariant
            i <= v.len(),
            forall|k: int| 0 <= k < i ==> v[k] <= t,
        decreases v.len() - i,
    {
        i = i + 1;
    }
    // ? assert(i < v.len() ==> v[i as int] > t);
    // ? let bad = v[i] > t;
    i
}

// R3 · `assert(s.subrange(lo, k + 1).drop_last() =~= s.subrange(lo, k));` changes the CONTEXT for a
// subrange that starts at lo, not at 0. Unfolding load one element needs "the longer range
// without its last element is the shorter range"; `=~=` makes the verifier compare the two
// element by element, and afterwards load(s.subrange(lo, k + 1)) unfolds to the shorter range
// plus s[k].
proof fn r3_unfold(s: Seq<u16>, lo: int, k: int)
    requires
        0 <= lo <= k < s.len(),
    ensures
        load(s.subrange(lo, k + 1)) == load(s.subrange(lo, k)) + s[k],
{
    // ? assert(s.subrange(lo, k + 1).last() == s[k]);
    assert(s.subrange(lo, k + 1).drop_last() =~= s.subrange(lo, k));  // ◀ R3
}

// R4 · a countdown conservation invariant `load(v@.subrange(0, i)) + d == budget` changes the
// GOAL LIST. Each pass moves v[i] from the budget d to the spent part, so the sum stays the same.
// The R2 condition makes `d - v[i]` safe, and the R3 step (here with lo = 0) unfolds load. Because
// d is a u32, d >= 0, and the invariant gives "spent <= budget" for free.
fn r4_spend(v: &Vec<u16>, budget: u32) -> (r: (usize, u32))
    ensures
        r.0 <= v.len(),
        load(v@.subrange(0, r.0 as int)) + r.1 == budget,
{
    let mut d: u32 = budget;
    let mut i: usize = 0;
    while i < v.len() && (v[i] as u32) <= d
        invariant
            i <= v.len(),
            load(v@.subrange(0, i as int)) + d == budget,  // ◀ R4
        decreases v.len() - i,
    {
        assert(v@.subrange(0, i + 1).drop_last() =~= v@.subrange(0, i as int));
        d = d - v[i] as u32;
        i = i + 1;
    }
    // ? assert(load(v@.subrange(0, i as int)) <= budget);
    (i, d)
}

} // verus!
