/* Guide for E128 (Accepted draft prefix).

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
  - From a terminal: `tools/check-file verus/easy/E128_accepted_draft_prefix/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E128` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (one token sequence and a stop
token, no draft, no target).
Assumed: Verus basics (fn, requires/ensures, while loops with invariant and decreases, u32, usize,
Vec and v[i], forall over an int index).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// No spec fns: the entries scan plain `&Vec<u32>` token sequences. `stop` is a stop token (such as
// end-of-sequence), and `cap` a vocabulary size: a token id t is valid when t < cap.

// ==== Part R ==================================================================================

// R1 · `while A && B` changes the CONTEXT twice. In the body both A and B are known. After the
// loop only `!(A && B)` is known, that is `!A || !B`: the loop stopped because the index ran off
// the end OR because the token there is the one it looks for. `!A` is `i >= v.len()`, not
// `i == v.len()`: the invariant `i <= v.len()` turns it into `i == v.len()`. And `&&` evaluates B
// only when A holds, so A must be the bounds test: B's index `v[i]` is checked knowing `i < v.len()`.
fn r1_find_stop(v: &Vec<u32>, stop: u32) -> (i: usize)
    ensures
        i == v.len() || v[i as int] == stop,
{
    let mut i: usize = 0;
    while i < v.len() && v[i] != stop
        invariant
            i <= v.len(),  // ◀ R1
        decreases v.len() - i,
    {
        // ? assert(v[i as int] != stop);
        i = i + 1;
    }
    // ? assert(i >= v.len() || v[i as int] == stop);
    // ? let bad: bool = v[i] != stop && i < v.len();
    i
}

// R2 · the invariant "every token passed so far is fine", `forall|j: int| 0 <= j < i ==> P(v[j])`,
// changes the GOAL LIST: it holds at i = 0 (empty range), and one pass must extend it to i + 1.
// Here the body has no `if`: the guard's second conjunct B says that v[i] is fine, and it is known
// at the top of the body (R1), which is exactly the new index the pass adds.
fn r2_valid_run(v: &Vec<u32>, cap: u32) -> (i: usize)
    ensures
        forall|j: int| 0 <= j < i ==> v[j] < cap,
{
    let mut i: usize = 0;
    while i < v.len() && v[i] < cap
        invariant
            forall|j: int| 0 <= j < i ==> v[j] < cap,  // ◀ R2
        decreases v.len() - i,
    {
        // ? assert(forall|j: int| 0 <= j < i + 1 ==> v[j] < cap);
        i = i + 1;
    }
    i
}

// R3 · loop isolation changes the CONTEXT inside a loop: the function's `requires` are not known
// there, also not in the guard. A guard that reads a second Vec `w[i]` needs `i < w.len()`; it has
// `i < v.len()` from the first conjunct, and `v.len() <= w.len()` only if the invariant restates it.
fn r3_restate(v: &Vec<u32>, w: &Vec<u32>) -> (i: usize)
    requires
        v.len() <= w.len(),
    ensures
        i <= v.len(),
{
    let mut i: usize = 0;
    while i < v.len() && v[i] <= w[i]
        invariant
            v.len() <= w.len(),  // ◀ R3
            i <= v.len(),
        decreases v.len() - i,
    {
        i = i + 1;
    }
    i
}

// ==== Part W ==================================================================================

// W1 · R1 + R2: the position of the first stop token, with both halves of its meaning. Every
// token before i is not the stop token (R2's invariant), and the scan stopped for a reason: i is
// the end, or v[i] is the stop token (R1's negated guard with the bound invariant). The second
// half is what rules out a lazy answer such as i = 0.
fn w1_first_stop(v: &Vec<u32>, stop: u32) -> (i: usize)
    ensures
        i <= v.len(),
        forall|j: int| 0 <= j < i ==> v[j] != stop,
        i == v.len() || v[i as int] == stop,
{
    let mut i: usize = 0;
    while i < v.len() && v[i] != stop
        invariant
            i <= v.len(),  // ◀ W1
            forall|j: int| 0 <= j < i ==> v[j] != stop,  // ◀ W1
        decreases v.len() - i,
    {
        i = i + 1;
    }
    i
}

} // verus!
