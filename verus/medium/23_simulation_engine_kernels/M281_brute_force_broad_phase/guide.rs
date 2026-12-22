/* Guide for M281 (All overlapping pairs, brute force).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). Other probes are broken alternatives that show
    an error on purpose.
  - When a postcondition or an assertion fails, the ✔/✘ tree under the error (--expand-errors)
    shows which part the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/medium/23_simulation_engine_kernels/M281_brute_force_broad_phase/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M281` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on an object that is not the exercise's (hot sensors, no pairs, no boxes).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, Vec and v@, spec fn,
proof fn, forall with #[trigger]).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// hot(t): the temperature t is above 30 degrees.
pub open spec fn hot(t: i32) -> bool {
    t > 30
}

// ==== Part R ==================================================================================

// R1 · `broadcast use vstd::seq_lib::group_seq_properties;` changes the CONTEXT: a group of vstd
// lemmas becomes known, among them, for all s, x and y,
//     s.push(x).contains(y)  <==>  y == x || s.contains(y)
// s.contains(y) means "some index k has s[k] == y". That is an `exists`, and the verifier does not
// search for the index: without the lemma it does not know that a push keeps the old entries.
fn r1_push_contains(w: &mut Vec<u32>, x: u32)
    ensures
        forall|y: u32| #[trigger] final(w)@.contains(y) <==> y == x || old(w)@.contains(y),
{
    broadcast use vstd::seq_lib::group_seq_properties;  // ◀ R1
    w.push(x);
    // ? assert(w@.contains(x));
}

// R2 · `s.no_duplicates()` as a GOAL after a push: any two different positions hold different
// values. The old entries are fine among themselves; the new one must differ from each of them,
// that is, x must not be in the old sequence. The verifier can use "x is not in w" only once a line
// mentions w@.contains(x): assert it BEFORE the push. Here it follows from the requires (every
// entry is below x).
fn r2_push_new(w: &mut Vec<u32>, x: u32)
    requires
        old(w)@.no_duplicates(),
        forall|y: u32| #[trigger] old(w)@.contains(y) ==> y < x,
    ensures
        final(w)@.no_duplicates(),
{
    assert(!w@.contains(x));  // ◀ R2
    w.push(x);
    // ? assert(!w@.contains(x));
}

// R3 · `forall|p: (u8, u8)| w@.contains(p) <==> P(p)` as a GOAL says that w holds EXACTLY the pairs
// with P: left to right "nothing extra", right to left "nothing missing". One bound variable p
// ranges over pairs; its parts are p.0 and p.1. A pair that should be there and was not pushed
// breaks one direction, a pair that should not be there breaks the other.
// Here P(p) is "p.0 is 1 or 2, and p.1 is 5".
fn r3_exactly() -> (w: Vec<(u8, u8)>)
    ensures
        forall|p: (u8, u8)| #[trigger] w@.contains(p) <==> 1 <= p.0 <= 2 && p.1 == 5,
{
    broadcast use vstd::seq_lib::group_seq_properties;
    let mut w: Vec<(u8, u8)> = Vec::new();
    // ? assert(forall|p: (u8, u8)| !w@.contains(p));
    w.push((1, 5));
    w.push((2, 5));  // ◀ R3
    // ? w.push((3, 5));
    w
}

// R4 · a loop inside a loop changes the GOAL LIST: the inner loop needs its own invariant, and it
// must fit the outer one at both ends. At the inner start it must follow from the outer invariant
// at i; at the inner end it must give the outer invariant at i + 1. A loop body knows only its own
// loop's range and invariant: inside the inner body neither c == 8 * i nor i < n is known. Here c
// counts ticks: 8 per row, so after the rows before i it is 8 * i, and inside row i it is 8 * i + j.
fn r4_nested(n: u32) -> (c: u64)
    ensures
        c == 8 * n,
{
    let mut c: u64 = 0;
    for i in 0..n
        invariant
            c == 8 * i,  // ◀ R4
    {
        for j in 0..8u32
            invariant
                c == 8 * i + j,  // ◀ R4
        {
            // ? assert(c == 8 * i);
            // ? assert(i < n);
            c = c + 1;
        }
        // ? assert(c == 8 * (i + 1));
    }
    c
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3 in one loop: the list of all hot sensors, by index. The exact invariant is the
// ensures plus "k has been looked at", which for one loop is k < i. Before the push it says that i
// is not in out yet (i < i is false): that is the fact R2 needs.
fn w1_hot_sensors(t: &Vec<i32>) -> (out: Vec<usize>)
    ensures
        forall|k: usize| #[trigger] out@.contains(k) <==> k < t.len() && hot(t[k as int]),
        out@.no_duplicates(),
{
    let mut out: Vec<usize> = Vec::new();
    for i in 0..t.len()
        invariant
            forall|k: usize| #[trigger] out@.contains(k) <==> k < i && hot(t[k as int]),  // ◀ W1
            out@.no_duplicates(),  // ◀ W1
    {
        if t[i] > 30 {
            broadcast use vstd::seq_lib::group_seq_properties;  // ◀ W1
            assert(!out@.contains(i));  // ◀ W1
            out.push(i);
            // ? assert(out@.contains(i));
        }
        // ? assert(out@.contains(i) <==> hot(t[i as int]));
    }
    out
}

} // verus!
