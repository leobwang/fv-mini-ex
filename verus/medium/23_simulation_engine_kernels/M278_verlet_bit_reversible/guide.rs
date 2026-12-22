/* Guide for M278 (Bit-reversible Verlet integration).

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
  - From a terminal: `tools/check-file verus/medium/23_simulation_engine_kernels/M278_verlet_bit_reversible/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M278` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on an object that is not the exercise's (a sum of terms, no steps in time).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, u32, spec fn, proof fn, int
and nat in spec code).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// tally(f, lo, k) = f(lo) + f(lo + 1) + ... : k terms, the first one at lo. The recursion peels off
// the FIRST term.
spec fn tally(f: spec_fn(int) -> int, lo: int, k: nat) -> int
    decreases k,
{
    if k == 0 { 0 } else { f(lo) + tally(f, lo + 1, (k - 1) as nat) }
}

// The same kind of sum, going down: f(hi) + f(hi - 1) + ..., k terms.
spec fn down(f: spec_fn(int) -> int, hi: int, k: nat) -> int
    decreases k,
{
    if k == 0 { 0 } else { f(hi) + down(f, hi - 1, (k - 1) as nat) }
}

// The last decimal digit.
spec fn digit(x: int) -> int {
    x % 10
}

// The Fibonacci numbers k and k + 1, modulo 2^32. This recursion peels off the LAST step.
spec fn fib(k: nat) -> (u32, u32)
    decreases k,
{
    if k == 0 {
        (0, 1)
    } else {
        let (a, b) = fib((k - 1) as nat);
        (b, a.wrapping_add(b))
    }
}

// The number of whole tens in x.
spec fn tens(x: u32) -> u32 {
    x / 10
}

// ==== Part R ==================================================================================

// R1 · `x.wrapping_add(d)` and `x.wrapping_sub(d)` change the GOAL LIST: unlike `+` and `-` they add no
// overflow goal. The result is the sum or difference modulo 2^32, in exec code and in spec code
// alike. The verifier knows this arithmetic: adding and subtracting the same d cancels, in any order.
fn r1_there_and_back(x: u32, d: u32) -> (r: u32)
    ensures
        r == x,
{
    // ? let bad = x + d;
    let y = x.wrapping_add(d);
    // ? assert(y >= x);
    // ? assert(y.wrapping_sub(x) == d);
    y.wrapping_sub(d)
}

// R2 · a parameter `f: spec_fn(int) -> int` is an ARBITRARY function: whatever is proved holds for every
// f. The CONTEXT contains nothing about its values except that equal arguments give equal results.
proof fn r2_same_argument(f: spec_fn(int) -> int, a: int, b: int)
    requires
        a == b,  // ◀ R2
    ensures
        f(a) - f(b) == 0,
{
    // ? assert(f(a) >= 0);
}

// R3 · a recursive spec fn is unfolded ONE level at each call that the text mentions. tally(f, lo, 1)
// becomes f(lo) + tally(f, lo + 1, 0), and there it stops. An assert that states the value of the
// inner call mentions it, so it is unfolded too, and its value joins the CONTEXT.
proof fn r3_one_term(f: spec_fn(int) -> int, lo: int)
    ensures
        tally(f, lo, 1) == f(lo),
{
    // ? assert(tally(f, lo, 1) == f(lo) + tally(f, lo + 1, 0));
    assert(tally(f, lo + 1, 0) == 0);  // ◀ R3
}

// R4 · a proof fn that calls itself is a proof by INDUCTION: the call adds its own ensures, at the
// arguments of the call, to the CONTEXT. `decreases k` adds the goal that k gets smaller, hence the
// `if`. Call it at the arguments that the unfolded spec fn has: here the sum that starts at lo + 1.
proof fn r4_bound(f: spec_fn(int) -> int, lo: int, k: nat)
    requires
        forall|x: int| #[trigger] f(x) <= 9,
    ensures
        tally(f, lo, k) <= 9 * k,
    decreases k,
{
    if k > 0 {
        // ? r4_bound(f, lo + 1, k);
        r4_bound(f, lo + 1, (k - 1) as nat);  // ◀ R4
    }
}

// R5 · a pair of variables against a pair-valued spec fn: the invariant `(a, b) == fib(i as nat)` is one
// clause for both. fib peels off its LAST step, and a pass of the loop adds a last step, so one
// unfolding proves that the pass keeps the invariant. No lemma is needed here.
fn r5_pair(n: u32) -> (r: (u32, u32))
    ensures
        r == fib(n as nat),
{
    let mut a: u32 = 0;
    let mut b: u32 = 1;
    for i in 0..n
        invariant
            (a, b) == fib(i as nat),  // ◀ R5
    {
        // ? assert({ let (x, y) = fib(i as nat); y == b });
        let c = a.wrapping_add(b);
        a = b;
        b = c;
        // ? assert((a, b) == fib((i + 1) as nat));
    }
    (a, b)
}

// R6 · `proof { l(…); }` in exec code calls a lemma: its requires is a goal, its ensures joins the
// CONTEXT. For a spec_fn parameter pass a closure, `|x: int| digit(x)`; the bare name `digit` is a type
// error. It counts as the same function as the closure with that text in the ensures.
fn r6_from_exec(k: u32)
    ensures
        tally(|x: int| digit(x), 5, k as nat) <= 9 * k,
{
    // ? proof { r4_bound(|x: int| x, 5, k as nat); }
    proof { r4_bound(|x: int| digit(x), 5, k as nat); }  // ◀ R6
}

// R7 · a GOAL `exists|a, b| P(a, b)` needs a witness, and the verifier does not search for one. Assert P
// at concrete values, with the spec fn written out: the terms tens(20), tens(29) are what it matches.
proof fn r7_witness()
    ensures
        exists|a: u32, b: u32| a < b && #[trigger] tens(a) == #[trigger] tens(b),
{
    // ? assert(20u32 < 29u32);
    // ? assert(tens(29) == tens(30));
    assert(tens(20) == tens(29));  // ◀ R7
}

// ==== Part W ==================================================================================

// W1 · R3 + R4: the other end. tally peels off its first term; this lemma splits off the LAST one.
//   k == 0: both sides are sums of one or no term, and the inner one must be unfolded (R3).
//   k > 0: both sides start with f(lo). What is left is the same statement at lo + 1, for k - 1 (R4).
proof fn w1_last_term(f: spec_fn(int) -> int, lo: int, k: nat)
    ensures
        tally(f, lo, k + 1) == tally(f, lo, k) + f(lo + k),
    decreases k,
{
    if k == 0 {
        assert(tally(f, lo + 1, 0) == 0);  // ◀ W1
    } else {
        w1_last_term(f, lo + 1, (k - 1) as nat);  // ◀ W1
        // ? assert(tally(f, lo, k + 1) == f(lo) + tally(f, lo + 1, k));
    }
}

// W2 · R4 + W1: summing up from lo equals summing down from lo + k - 1. down begins with the term at
//   the top, which is tally's last one: split it off with W1, then use the induction hypothesis for
//   the k - 1 terms below it.
proof fn w2_up_is_down(f: spec_fn(int) -> int, lo: int, k: nat)
    ensures
        tally(f, lo, k) == down(f, lo + k - 1, k),
    decreases k,
{
    if k > 0 {
        w1_last_term(f, lo, (k - 1) as nat);  // ◀ W2
        // ? assert(tally(f, lo, k) == tally(f, lo, (k - 1) as nat) + f(lo + k - 1));
        w2_up_is_down(f, lo, (k - 1) as nat);  // ◀ W2
    }
}

} // verus!
