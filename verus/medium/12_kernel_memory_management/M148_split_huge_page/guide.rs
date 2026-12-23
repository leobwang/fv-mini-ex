/* Guide for M148 (Split a 2 MiB page).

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
  - To try a SKELETON checkpoint, copy your problem.rs (or solution.rs), edit the copy and run
    `tools/check-file <copy>`.
  - From a terminal: `tools/check-file verus/medium/12_kernel_memory_management/M148_split_huge_page/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M148` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a made-up 32-bit descriptor
word instead of a 64-bit page-table entry, and no loop).
Assumed: Verus basics (fn, requires/ensures, assert, spec fn, structs), u32/u64, Vec and v@, `for`
loops with invariants (M037), and `assert(F) by (bit_vector) requires A;` (E113).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A made-up 32-bit descriptor word d: V (valid) is bit 0, flag F bit 4, flag G bit 31, and a
// 16-bit number in bits 8..23. on(d, k): bit k of d is 1 (bit 0 least significant). fld(d): the
// number in bits 8..23. flags(d): V and G as a struct.
pub open spec fn on(d: u32, k: u32) -> bool {
    (d >> k) & 1 == 1
}

pub open spec fn fld(d: u32) -> nat {
    ((d & 0x00FF_FF00u32) >> 8u32) as nat
}

pub struct Flags {
    pub v: bool,
    pub g: bool,
}

pub open spec fn flags(d: u32) -> Flags {
    Flags { v: on(d, 0), g: on(d, 31) }
}

// ==== Part R ==================================================================================

// R1 · clearing one bit, `d & !0x10`, and a bit_vector assert whose `requires` says what the new
// word is change the CONTEXT: the ordinary solver knows nothing about `&` and `!`, so not even
// "bit 4 of e is 0" is known. The bit-vector solver sees only the assert's own `requires`, not
// the `let` or the function's `requires`: name e there, and every fact about d the result
// depends on (here, that V is set). A spec fn returning nat (fld) may appear in the fact.
fn r1_clear(d: u32) -> (e: u32)
    requires
        on(d, 0),
    ensures
        on(e, 0),
        !on(e, 4),
        fld(e) == fld(d),
{
    let e = d & !0x10;
    // ? assert(!on(e, 4));
    assert(on(e, 0) && !on(e, 4) && fld(e) == fld(d)) by (bit_vector)
        requires
            e == d & !0x10u32,  // ◀ R1
            on(d, 0),  // ◀ R1
    ;
    e
}

// R2 · OR-ing a small number j into a field, `base | (j << 8)`, ADDS j to the field's number only
// when those bits of base are 0 (alignment) and j fits below them (a bound). Without the
// alignment, the OR mixes j with base's bits 8..11; without the bound, j's higher bits land on
// base's bits 12..23, above the field, or out of the word. Both are facts the bit-vector solver
// must be given in the assert's `requires`; they change its GOAL from false to provable. The
// function's `requires` says them already, but the bit-vector solver does not see it.
fn r2_field(base: u32, j: u32) -> (e: u32)
    requires
        base & 0xf00 == 0,
        j < 16,
    ensures
        fld(e) == fld(base) + j,
{
    let e = base | (j << 8);
    assert(fld(e) == fld(base) + j) by (bit_vector)
        requires
            e == base | (j << 8u32),
            base & 0xf00u32 == 0,  // ◀ R2
            j < 16u32,  // ◀ R2
    ;
    e
}

// R3 · a spec fn that returns a STRUCT (flags) cannot appear in a bit_vector fact: Verus stops with
// "unsupported for bit-vector: expression conversion Ctor(…)". State the struct's fields, one bool
// fact each, in the bit_vector assert; the ordinary solver then unfolds flags and proves the
// struct equality from them by itself. The step changes the CONTEXT.
fn r3_struct(d: u32) -> (e: u32)
    ensures
        flags(e) == flags(d),
{
    let e = d & !0x10;
    // ? assert(flags(e) == flags(d));
    assert(on(e, 0) == on(d, 0) && on(e, 31) == on(d, 31)) by (bit_vector) requires e == d & !0x10u32;  // ◀ R3
    e
}

// R4 · a push loop that builds a table keeps the invariant "every entry pushed so far is right",
// `forall|k: int| 0 <= k < i ==> P(w[k], k)`, next to the length `w.len() == i`. It changes the
// GOAL LIST (the loop's three goals, M037). P may be several facts joined with &&; `#[trigger]` on
// one `w[k]` names the term that makes the forall fire. With a u64 counter, `for i in 0..n` takes
// n: u64, and `i as int` is not needed in spec code (`7 + 3 * i` is already an int there).
fn r4_build(n: u64) -> (w: Vec<u64>)
    requires
        n <= 1000,
    ensures
        w.len() == n,
        forall|k: int| 0 <= k < n ==> #[trigger] w[k] >= 7 && w[k] == 7 + 3 * k,
{
    let mut w: Vec<u64> = Vec::new();
    for i in 0..n
        invariant
            n <= 1000,
            w.len() == i,
            forall|k: int| 0 <= k < i ==> #[trigger] w[k] >= 7 && w[k] == 7 + 3 * k,  // ◀ R4
    {
        w.push(7 + 3 * i);
        // ? assert(w[i as int] == 7 + 3 * i);
    }
    w
}

// R5 · inside a loop the function's `requires` are NOT known (loop isolation). A fact the body
// needs, in an overflow check or as a `requires` of a bit_vector assert (which is a goal at the
// assert), is restated in the invariant. The step changes the CONTEXT inside the loop.
fn r5_restate(n: u64, b: u64) -> (w: Vec<u64>)
    requires
        b <= 1000,
    ensures
        w.len() == n,
{
    let mut w: Vec<u64> = Vec::new();
    for i in 0..n
        invariant
            b <= 1000,  // ◀ R5
            w.len() == i,
    {
        w.push(b + 1);
    }
    w
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3 on one word: derive e from d by clearing F and adding j to the number. One
// bit_vector assert proves every fact the ensures needs: F clear, the number, and the struct's two
// fields. Its `requires`: what e is (R1), and d's alignment and j's bound (R2).
fn w1_derive(d: u32, j: u32) -> (e: u32)
    requires
        d & 0xf00 == 0,
        j < 16,
    ensures
        !on(e, 4),
        fld(e) == fld(d) + j,
        flags(e) == flags(d),
{
    let e = (d & !0x10) | (j << 8);
    assert(!on(e, 4) && fld(e) == fld(d) + j && on(e, 0) == on(d, 0) && on(e, 31) == on(d, 31)) by (bit_vector)
        requires
            e == (d & !0x10u32) | (j << 8u32),  // ◀ W1
            d & 0xf00u32 == 0,  // ◀ W1
            j < 16u32,  // ◀ W1
    ;
    e
}

} // verus!
