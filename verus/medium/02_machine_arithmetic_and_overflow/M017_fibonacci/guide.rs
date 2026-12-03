/* Guide for M017 (Fibonacci, iterative).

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
  - From a terminal: `tools/check-file verus/medium/02_machine_arithmetic_and_overflow/M017_fibonacci/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M017` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no fib, no pair of consecutive
values).
Assumed: Verus basics (fn, requires/ensures, while loops with invariants and decreases, u64,
spec fn, proof fn, recursive spec fns with decreases).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// tri(n) = 0 + 1 + ... + n, the n-th triangular number. It peels off the LAST term: tri(n) is
// defined from tri(n - 1). `(n - 1) as nat`: n - 1 is an int in spec code, the cast makes it a
// nat again (safe here, because the branch has n != 0).
pub open spec fn tri(n: nat) -> nat
    decreases n,
{
    if n == 0 { 0 } else { tri((n - 1) as nat) + n }
}

// ==== Part R ==================================================================================

// R1 · a proof fn that calls itself on a smaller argument proves a fact by INDUCTION. The call
// changes the CONTEXT: its ensures at (i, j - 1), the induction hypothesis, become known.
// `decreases j - i` adds a GOAL to each recursive call: the measure shrank and stays >= 0. The
// last step, tri(j - 1) <= tri(j), needs no help: the verifier unfolds tri(j) once by itself.
proof fn r1_mono(i: nat, j: nat)
    requires
        i <= j,
    ensures
        tri(i) <= tri(j),
    decreases j - i,
{
    if i < j {
        // ? assert(tri(i) <= tri((j - 1) as nat));
        // ? r1_mono(i, j);
        r1_mono(i, (j - 1) as nat);  // ◀ R1
        // ? assert(tri((j - 1) as nat) <= tri(j));
    }
}

// R2 · `proof { l(x, y); }` in an exec fn changes the CONTEXT: exec code cannot call a proof fn
// directly, so the call goes in a proof block. l's requires at (x, y) become a goal there, and
// its ensures at (x, y) are known after it. Here it turns "the LAST value fits" (the requires)
// into "THIS value fits", which the exec `+` needs: an overflow goal is on the GOAL LIST.
fn r2_next(t: u64, i: u64, n: u64) -> (r: u64)
    requires
        i < n,
        t == tri(i as nat),
        tri(n as nat) <= u64::MAX,
    ensures
        r == tri((i + 1) as nat),
{
    // ? assert(tri((i + 1) as nat) <= u64::MAX);
    proof { r1_mono((i + 1) as nat, n as nat); }  // ◀ R2
    // ? proof { r1_mono(n as nat, (i + 1) as nat); }
    t + (i + 1)
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 in a loop: compute tri(n) with a running total t, where only tri(n) is promised to
//   fit in u64. Invariants: t is the total so far; the requires restated (inside a loop the
//   function's requires are not known: loop isolation). In the body, before the `+`, a lemma call
//   bounds the NEXT total by the last one. The loop stops at i == n, so it never computes a value
//   past tri(n): the probe computes one step ahead and overflows on the last pass.
fn w1_tri(n: u64) -> (t: u64)
    requires
        tri(n as nat) <= u64::MAX,
    ensures
        t == tri(n as nat),
{
    let mut t: u64 = 0;
    let mut i: u64 = 0;
    while i < n
        invariant
            i <= n,
            tri(n as nat) <= u64::MAX,  // ◀ W1
            t == tri(i as nat),  // ◀ W1
        decreases n - i,
    {
        proof { r1_mono((i + 1) as nat, n as nat); }  // ◀ W1
        // ? let ahead: u64 = t + (i + 1) + (i + 2);
        t = t + (i + 1);
        i = i + 1;
    }
    t
}

} // verus!
