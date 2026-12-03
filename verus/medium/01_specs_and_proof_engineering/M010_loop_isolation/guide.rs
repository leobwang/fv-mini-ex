/* Guide for M010 (Loop isolation).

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
  - From a terminal: `tools/check-file verus/medium/01_specs_and_proof_engineering/M010_loop_isolation/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M010` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no axpy, no a * x + y).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, u32/u64, Vec and v@,
overflow checks on exec arithmetic), and E015's Vec built by push in a loop.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// None: every entry works on plain integers and Vecs.

// ==== Part R ==================================================================================

// R1 · `#[verifier::loop_isolation(false)]` above a fn changes the CONTEXT inside its loops. By
// default a loop is isolated: its body and its invariant see only the invariant and the loop's own
// facts, so the fn's `requires` and the facts known before the loop are gone. With the attribute,
// the loop also sees every fact that held before it about variables the loop does not modify.
// Variables the loop modifies (here c) are still described only by the invariant.
#[verifier::loop_isolation(false)]  // ◀ R1
fn r1_see_before(n: u32) -> (c: u32)
    requires
        n <= 1000,
    ensures
        c == n * 1000,
{
    let m: u32 = 7;
    let mut c: u32 = 0;
    for i in 0..n
        invariant
            c == i * 1000,
    {
        // ? assert(n <= 1000);
        // ? assert(m == 7);
        // ? assert(c == 0);
        c = c + 1000;
    }
    c
}

// R2 · `assert(F) by (nonlinear_arith) requires A, B;` changes the GOAL: F is proved from A and B
// alone, with reasoning about products of variables (`h * w`) that Verus does not do by default.
// The `requires` list is the whole context of that proof: facts known around it are not used, so
// list every bound F needs. Afterwards F is known, and here it rules out the overflow of `h * w`.
fn r2_area(h: u32, w: u32) -> (s: u32)
    requires
        h <= 1000,
        w <= 1000,
    ensures
        s == h * w,
{
    // ? assert(h * w <= 1_000_000);
    // ? assert(h * w <= 1_000_000) by (nonlinear_arith);
    assert(h * w <= 1_000_000) by (nonlinear_arith) requires h <= 1000, w <= 1000;  // ◀ R2
    h * w
}

// R3 · a loop that builds a Vec with push keeps the invariant "every entry pushed so far is right",
// `forall|k: int| 0 <= k < i ==> w[k] == F(k)`, together with the length `w.len() == i`: the length
// says where the next push lands, and push leaves earlier entries unchanged. F may read the input
// Vec v: the loop does not modify v.
fn r3_double(v: &Vec<u32>) -> (w: Vec<u64>)
    ensures
        w.len() == v.len(),
        forall|k: int| 0 <= k < v.len() ==> w[k] == 2 * v[k],
{
    let mut w: Vec<u64> = Vec::new();
    for i in 0..v.len()
        invariant
            w.len() == i,  // ◀ R3
            forall|k: int| 0 <= k < i ==> w[k] == 2 * v[k],  // ◀ R3
    {
        w.push(2 * (v[i] as u64));
        // ? assert(w[i as int] == 2 * v[i as int]);
    }
    w
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3: a new Vec of squares, w[j] == v[j] * v[j], where `requires` bounds every
// v[j] by 10_000 (so every square fits in u32). The attribute lets the loop see that bound (R1);
// a nonlinear step turns the bound on v[i] into one on the square (R2); the invariant is "every
// square pushed so far is right" (R3).
#[verifier::loop_isolation(false)]
fn w1_squares(v: &Vec<u32>) -> (w: Vec<u32>)
    requires
        forall|j: int| 0 <= j < v.len() ==> v[j] <= 10_000,
    ensures
        w.len() == v.len(),
        forall|j: int| 0 <= j < v.len() ==> w[j] == v[j] * v[j],
{
    let mut w: Vec<u32> = Vec::new();
    for i in 0..v.len()
        invariant
            w.len() == i,
            forall|j: int| 0 <= j < i ==> w[j] == v[j] * v[j],  // ◀ W1
    {
        let vi = v[i];
        // ? assert(vi <= 10_000);
        assert(vi * vi <= 100_000_000) by (nonlinear_arith) requires vi <= 10_000;  // ◀ W1
        w.push(vi * vi);
    }
    w
}

} // verus!
