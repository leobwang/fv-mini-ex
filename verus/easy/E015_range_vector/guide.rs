/* Guide for E015 (Range vector).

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
  - From a terminal: `tools/check-file verus/easy/E015_range_vector/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E015` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Assumed: Verus basics (fn, requires/ensures, usize, Vec and v@, spec arithmetic on int).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// None: the entries build small Vecs of their own (two bytes, n flags, a countdown n, n-1, ..., 1).

// ==== Part R ==================================================================================

// R1 · `Vec::new()` and `w.push(x)` change the CONTEXT. After `Vec::new()`, w@ is the empty
// sequence (w.len() == 0). After `push`, w@ is the old w@ with x appended: w.len() grew by one,
// w[old length] == x, and every earlier entry is unchanged.
fn r1_push() -> (w: Vec<u8>)
    ensures
        w.len() == 2,
        w[0] == 4,
        w[1] == 2,
{
    let mut w: Vec<u8> = Vec::new();
    // ? assert(w.len() == 0);
    w.push(4);
    // ? assert(w.len() == 2);
    w.push(2);  // ◀ R1
    w
}

// R2 · `for i in lo..hi` with `invariant J` changes the GOAL LIST. In the body lo <= i < hi is
// known by itself. The verifier proves J at i = lo, J kept by one pass of the body (from i to
// i + 1), and the code after the loop from J at i = hi. Without J it forgets everything the loop
// changed, even the length of a Vec it pushes to. `w.len() == i` says how many pushes happened.
fn r2_fill(n: usize) -> (w: Vec<bool>)
    ensures
        w.len() == n,
{
    let mut w: Vec<bool> = Vec::new();
    for i in 0..n
        invariant
            w.len() == i,  // ◀ R2
    {
        // ? assert(i < n);
        w.push(true);
    }
    w
}

// R3 · a loop that builds a Vec with push keeps the invariant "every entry pushed so far is
// right", `forall|k: int| 0 <= k < i ==> w[k] == F(k)`, next to the length `w.len() == i`: the
// length says the next push lands at index i, and push leaves earlier entries unchanged (R1).
// In spec code a machine integer compared with an int is lifted to int: `w[k] == n - k` compares
// the usize w[k] with the int n - k, and nothing can overflow there.
fn r3_countdown(n: usize) -> (w: Vec<usize>)
    ensures
        w.len() == n,
        forall|k: int| 0 <= k < n ==> w[k] == n - k,
{
    let mut w: Vec<usize> = Vec::new();
    for i in 0..n
        invariant
            w.len() == i,  // ◀ R3
            forall|k: int| 0 <= k < i ==> w[k] == n - k,  // ◀ R3
    {
        w.push(n - i);
        // ? assert(w[i as int] == n - i);
    }
    w
}

} // verus!
