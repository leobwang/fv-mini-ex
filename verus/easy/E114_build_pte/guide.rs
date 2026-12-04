/* Guide for E114 (Build a page-table entry).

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
  - From a terminal: `tools/check-file verus/easy/E114_build_pte/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E114` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a made-up 32-bit descriptor
word instead of a 64-bit page-table entry).
Assumed: Verus basics (fn, requires/ensures, let, if-expressions, u32/u64, spec fn), and E107's
`assert(F) by (bit_vector) requires A;`.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A made-up 32-bit descriptor word d: V (valid) is bit 0, flag F bit 4, flag G bit 31, and a
// 16-bit field sits in place in bits 8..23. on(d, k): bit k of d is 1 (bit 0 least significant).
// fld(d): the field, kept in place (mask 0x00FF_FF00).
pub open spec fn on(d: u32, k: u32) -> bool {
    (d >> k) & 1 == 1
}

pub open spec fn fld(d: u32) -> u32 {
    d & 0x00FF_FF00
}

// ==== Part R ==================================================================================

// R1 · a bool becomes a flag word through an if-expression, `let f: u32 = if b { 0x10 } else { 0 };`.
// It changes the CONTEXT of the ordinary solver (it knows f is 0x10 or 0, by the value of b), but
// not of the bit-vector solver, which sees only the assert's own `requires`. Restate f there as
// the same if-expression: the bit-vector solver handles bools and if-expressions.
fn r1_flag(b: bool) -> (d: u32)
    ensures
        on(d, 0),
        on(d, 4) == b,
{
    let f: u32 = if b { 0x10 } else { 0 };
    let d = 1 | f;
    // ? assert(f == 0x10 || f == 0);
    // ? assert(on(d, 4) == b);
    assert(on(d, 0) && on(d, 4) == b) by (bit_vector)
        requires
            d == 1 | f,
            f == if b { 0x10u32 } else { 0u32 },  // ◀ R1
    ;
    d
}

// R2 · alignment `a & 0xff == 0` and a bound `a < 0x0100_0000` are bit facts: bits 0..7 of a are
// 0, and bits 24..31 of a are 0. In a bit-vector `requires` they change the GOAL: with them,
// `a | 1` keeps a apart from the V bit and inside the field, so fld(d) == a is provable. The
// function's `requires` says both already, but the bit-vector solver does not see it.
fn r2_field(a: u32) -> (d: u32)
    requires
        a & 0xff == 0,
        a < 0x0100_0000,
    ensures
        on(d, 0),
        fld(d) == a,
{
    let d = a | 1;
    // ? assert(fld(d) == a);
    assert(on(d, 0) && fld(d) == a) by (bit_vector)
        requires
            d == a | 1,
            a & 0xff == 0,  // ◀ R2
            a < 0x0100_0000,  // ◀ R2
    ;
    d
}

// ==== Part W ==================================================================================

// W1 · R1 + R2: the whole descriptor. V set, F == b, G set exactly when c is false (an inverted
// flag: the if gives the mask in the else branch), the field holds a, and every bit outside
// {V, F, G, field} is 0. One bit-vector assert proves all five postconditions; it needs what d
// and both flag words are (R1) and both facts about a (R2).
fn w1_descriptor(a: u32, b: bool, c: bool) -> (d: u32)
    requires
        a & 0xff == 0,
        a < 0x0100_0000,
    ensures
        fld(d) == a,
        on(d, 0),
        on(d, 4) == b,
        on(d, 31) == !c,
        d & 0x7F00_00EE == 0,
{
    let f: u32 = if b { 0x10 } else { 0 };
    let g: u32 = if c { 0 } else { 0x8000_0000 };
    let d = a | 1 | f | g;
    assert(fld(d) == a && on(d, 0) && on(d, 4) == b && on(d, 31) == !c && d & 0x7F00_00EE == 0) by (bit_vector)
        requires
            d == a | 1 | f | g,
            f == if b { 0x10u32 } else { 0u32 },
            g == if c { 0u32 } else { 0x8000_0000u32 },  // ◀ W1
            a & 0xff == 0,
            a < 0x0100_0000,  // ◀ W1
    ;
    d
}

} // verus!
