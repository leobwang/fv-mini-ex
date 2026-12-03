/* Guide for E030 (Division with remainder).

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
  - From a terminal: `tools/check-file verus/easy/E030_division_with_remainder/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E030` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects (no quotient and
remainder pair).
Assumed: Verus basics (fn, requires/ensures, u32/u64, proof fn, assert, x as int).
*/
use vstd::prelude::*;
use vstd::arithmetic::div_mod::*;

verus! {

// ==== Part R ==================================================================================

// R1 · `lemma_fundamental_div_mod(x, d);` (vstd::arithmetic::div_mod) changes the CONTEXT: its
// `requires` d != 0 becomes a goal at the call, and its `ensures` x == d * (x / d) + x % d becomes
// known after it. By a variable d the verifier does not link x / d with x % d by itself (it does
// know 0 <= x % d < d); the lemma supplies the link.
proof fn r1_lemma(x: int, d: int)
    requires
        0 <= x,
        0 < d,
    ensures
        d * (x / d) <= x,
{
    // ? assert(x == d * (x / d) + x % d);
    // ? assert(0 <= x % d && x % d < d);
    lemma_fundamental_div_mod(x, d);  // ◀ R1
    // ? lemma_fundamental_div_mod(x, 0);
}

// R2 · `proof { lemma(x as int, ...); }` inside an exec fn changes the CONTEXT of the exec code
// after it: the lemma's `ensures` become known there, so they can discharge an overflow goal or a
// postcondition. Lemma parameters are int: an exec u64 is passed as `x as int` (a bare u64 is a
// type error). Here the fact rules out overflow of `d * (x / d)` and proves `r <= x`.
fn r2_round_down(x: u64, d: u64) -> (r: u64)
    requires
        d > 0,
    ensures
        r <= x,
{
    proof { lemma_fundamental_div_mod(x as int, d as int); }  // ◀ R2
    d * (x / d)
}

// R3 · a tuple result `-> (r: (u32, u32))` names the pair; `r.0` and `r.1` are its parts in the
// `ensures` and wherever the result is used, and `(a, b)` builds one. An `ensures` about the parts
// changes the CONTEXT of every caller: after `let r = r3_order(x, y);` the caller knows r.0 <= r.1,
// which here rules out underflow of `r.1 - r.0`.
fn r3_order(x: u32, y: u32) -> (r: (u32, u32))
    ensures
        r.0 <= r.1,  // ◀ R3
        (r.0 == x && r.1 == y) || (r.0 == y && r.1 == x),
{
    if x <= y { (x, y) } else { (y, x) }
}

fn r3_gap(x: u32, y: u32) -> (g: u32)
    ensures
        g == if x <= y { y - x } else { x - y },
{
    let r = r3_order(x, y);
    // ? assert(r.0 <= r.1);
    r.1 - r.0
}

} // verus!
