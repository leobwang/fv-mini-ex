/* Guide for M009 (First zero with loop/break).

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
  - From a terminal: `tools/check-file verus/medium/01_specs_and_proof_engineering/M009_loop_break/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M009` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no search for a zero).
Assumed: Verus basics (fn, requires/ensures, while loops with invariants, u32/u64, Vec and v@,
spec fn, proof fn). The exercise bans while and for, so every loop here is a `loop`; it also
bans rlimit, and nothing here raises the resource limit.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// Plain u64 counters and a Vec<u8>; no spec fn is needed. Every loop below is a `loop` with an
// explicit `break`: it has no guard, so all it knows on entry to a pass comes from its invariants.

// ==== Part R ==================================================================================

// R1 · `loop { … break; … }` with `ensures E` changes the CONTEXT after the loop: about the
// variables the loop changes, the verifier knows only the loop's `invariant` clauses and its
// `ensures` clauses (the function's `requires` and facts on variables the loop does not change
// stay known). A `loop` has no guard whose negation could say why it stopped, so the `ensures`
// says it: E is proved at every `break`, from what is known at that point (here the `if`
// condition), and is known afterwards.
fn r1_break(n: u64) -> (r: u64)
    ensures
        r == n,
{
    let mut i: u64 = 0;
    loop
        invariant
            i <= n,
        ensures
            i == n,  // ◀ R1
        decreases n - i,
    {
        if i == n {
            break;
        }
        i += 1;
    }
    // ? assert(i <= n);
    i
}

// R2 · `invariant_except_break P` and `invariant Q` split the GOAL LIST. P must hold on entry and
// be kept by every pass that goes round again, but not at a `break`; it is NOT known after the
// loop. Q must hold on entry, be kept by every pass AND hold at every `break`; it is known after
// the loop. A fact the break makes false (here i < n, since the loop breaks when i reaches n) can
// only be an invariant_except_break.
fn r2_except_break(n: u64) -> (r: u64)
    requires
        1 <= n,
    ensures
        r <= n,
{
    let mut i: u64 = 0;
    loop
        invariant_except_break
            i < n,  // ◀ R2
        invariant
            i <= n,  // ◀ R2
            // ? i + 1 <= n,
        decreases n - i,
    {
        i += 1;
        if i == n {
            break;
        }
    }
    i
}

// R3 · `exists|k: int| lo <= k < i && P(k)` in the invariant (lo a lower bound, here 0; P(k) the
// property sought, here v[k] == 7) changes the CONTEXT inside the loop: "a wanted element still
// lies in the part not yet scanned". It is what keeps the index in range when the loop has no
// guard: a witness k with 0 <= k < i forces i > 0, so `i - 1` cannot underflow. A pass that does
// not break has just seen v[i] != 7, so the witness is not i and lies in the smaller unscanned
// part: the clause is kept.
fn r3_witness(v: &Vec<u8>) -> (r: usize)
    requires
        exists|k: int| 0 <= k < v.len() && v[k] == 7,
    ensures
        r < v.len(),
        v[r as int] == 7,
{
    let mut i: usize = v.len();
    loop
        invariant_except_break
            i <= v.len(),
            exists|k: int| 0 <= k < i && v[k] == 7,  // ◀ R3
        ensures
            i < v.len(),
            v[i as int] == 7,
        decreases i,
    {
        // ? assert(i > 0);
        i = i - 1;
        if v[i] == 7 {
            break;
        }
    }
    i
}

// R4 · `decreases e` on a `loop` adds a GOAL: every pass that goes round again (not the pass that
// breaks) must make e smaller, and e must stay >= 0. A `loop` without `decreases` is rejected
// before verification ("loop must have a decreases clause"). The facts the measure needs must be
// in the invariant: here i grows by k, so e = n - i shrinks only if k >= 1 (the function's
// `requires 1 <= k` is not visible inside the loop, so it is restated).
fn r4_decreases(n: u64, k: u64) -> (i: u64)
    requires
        1 <= k,
    ensures
        i <= n,
        n - i < k,
{
    let mut i: u64 = 0;
    loop
        invariant
            1 <= k,  // ◀ R4
            i <= n,
        ensures
            n - i < k,
        decreases n - i,
    {
        if n - i < k {
            break;
        }
        i = i + k;
    }
    i
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R4: the least power of two p >= n, for 2 <= n <= 2^62, so that also p < 2n.
//   The loop doubles p first and breaks once p >= n.
//   invariant_except_break: p < n at the top of every pass (false after the break; it bounds
//     p * 2 against overflow) (R2);
//   invariant: 1 <= p, so doubling makes n - p shrink (R4), and the bound on n restated from
//     `requires` (a loop does not see the function's `requires`);
//   ensures: at the break, n <= p, and p < 2n because p was doubled from a value below n (R1).
fn w1_next_pow2(n: u64) -> (p: u64)
    requires
        2 <= n <= 0x4000_0000_0000_0000,
    ensures
        n <= p,
        p < 2 * n,
{
    let mut p: u64 = 1;
    loop
        invariant_except_break
            p < n,
        invariant
            1 <= p,  // ◀ W1
            n <= 0x4000_0000_0000_0000,
        ensures
            n <= p,  // ◀ W1
            p < 2 * n,  // ◀ W1
        decreases n - p,
    {
        // ? assert(p < n);
        p = p * 2;
        if p >= n {
            break;
        }
    }
    p
}

} // verus!
