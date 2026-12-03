/* Guide for E026 (Next power of two).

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
  - From a terminal: `tools/check-file verus/easy/E026_next_power_of_two/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E026` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (multiples of 5, no powers).
Assumed: Verus basics (fn, requires/ensures, while loops with invariants, u32/u64, spec fn,
x as nat, proof blocks).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// fives(j) = 5 * j, the j-th multiple of 5. A spec fn rather than a bare `5 * j` so that
// `exists|j: nat| x == fives(j)` has something to match on (the trigger fives(j)).
pub open spec fn fives(j: nat) -> nat {
    5 * j
}

// ==== Part R ==================================================================================

// R1 · `let ghost mut k: nat = 0;` declares a GHOST LOCAL and `proof { k = k + 1; }` updates it.
// They change the CONTEXT: k is a value only the verifier tracks (it is erased from the compiled
// code, so it may be nat, int, Seq, ...), and an invariant may mention it. Exec code cannot
// assign it: ghost updates go inside `proof { … }`. Here k counts the passes, so the invariant
// `x == fives(k)` names the witness that R2 needs after the loop.
fn r1_ghost(m: u32) -> (x: u64)
    ensures
        exists|j: nat| x == fives(j),
{
    let mut x: u64 = 0;
    let mut c: u32 = m;
    let ghost mut k: nat = 0;
    while c > 0
        invariant
            x == fives(k),  // ◀ R1
            x + 5 * c == 5 * m,
        decreases c,
    {
        c = c - 1;
        x = x + 5;
        proof { k = k + 1; }  // ◀ R1
    }
    // ? assert(x == fives(k));
    x
}

// R2 · `assert(r == fives(t));` changes the CONTEXT, and it is how an `exists` gets proved. To
// prove `exists|j: nat| r == fives(j)` the verifier needs a WITNESS: a term t such that
// `r == fives(t)` is known. It does not search for t by itself. Once a fact `r == fives(t)` is in
// the context, the pattern `fives(j)` matches it and j := t. A loop invariant `x == fives(k)` with
// a ghost k (R1) puts such a fact in the context after the loop.
fn r2_witness(a: u32) -> (r: u64)
    ensures
        exists|j: nat| r == fives(j),
{
    let r: u64 = 5 * (a as u64);
    // ? assert(r % 5 == 0);
    assert(r == fives(a as nat));  // ◀ R2
    r
}

// R3 · `decreases e` on a `while` loop changes the GOAL LIST: at the end of every pass, e must be
// smaller than at the start of the pass AND still >= 0. So e must stay >= 0 after the LAST pass
// too, when the guard has just become false. Here x jumps past n by up to 2, so `n - x` can end
// at -2; `n + 2 - x` cannot go below 0.
fn r3_decreases(n: u32) -> (x: u64)
    ensures
        x >= n,
{
    let mut x: u64 = 0;
    while x < n as u64
        decreases n + 2 - x,  // ◀ R3
    {
        x = x + 3;
        // ? assert(n - x >= 0);
        // ? assert(n + 2 - x >= 0);
        // ? x = x + 1;
    }
    x
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3: the smallest multiple of 5 that is >= n, by adding 5. The ghost k counts the
// passes so that x == fives(k) is an invariant (R1), which names the witness after the loop (R2);
// x < n + 5 is kept for the upper bound, and the measure has slack 4 (R3).
fn w1_round_up(n: u32) -> (x: u64)
    ensures
        x >= n,
        x < n + 5,
        exists|j: nat| x == fives(j),
{
    let mut x: u64 = 0;
    let ghost mut k: nat = 0;
    while x < n as u64
        invariant
            x == fives(k),  // ◀ W1
            x < n + 5,  // ◀ W1
        decreases n + 4 - x,
    {
        x = x + 5;
        proof { k = k + 1; }  // ◀ W1
    }
    x
}

} // verus!
