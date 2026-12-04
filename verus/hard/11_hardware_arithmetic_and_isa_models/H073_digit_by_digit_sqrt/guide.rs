/* Guide for H073 (Digit-by-digit square-root unit).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). Other probes are broken alternatives that show
    an error on purpose.
  - When a postcondition fails, the ✔/✘ tree under the error (--expand-errors) shows which part the
    verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/hard/11_hardware_arithmetic_and_isa_models/H073_digit_by_digit_sqrt/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H073` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no root, no remainder).
Assumed: Verus basics (fn, while loops with invariants and decreases, spec fn, proof fn,
structs), u16/u32/u64 and casts, `by (bit_vector)` with `requires` (E111), and M138's proof of a
clocked unit: an invariant, a one-cycle lemma, induction over run, shift amounts named as
machine integers, a product multiplied out with `by (nonlinear_arith)`.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A move log: w: u16 holds 8 moves of a robot, 2 bits each (0 = N, 1 = E, 2 = S, 3 = W), the
// first move in the top two bits. moves(w, j) is the first j moves read as one number (base 4).
// The shift is a u32 one, so that j = 0 is a legal shift by 16.
pub open spec fn moves(w: u16, j: nat) -> u32 {
    (w as u32) >> (16 - 2 * j) as u32
}

// A triangle counter, a clocked unit: c counts the cycles and s adds c + 1 each cycle, so after
// t cycles s == 1 + 2 + ... + t. tcycle is one clock cycle and trun(x, k) is k cycles from x.
pub struct Tri {
    pub c: u32,
    pub s: u32,
    pub t: nat,
}

pub open spec fn tinit() -> Tri {
    Tri { c: 0, s: 0, t: 0 }
}

pub open spec fn tcycle(x: Tri) -> Tri {
    Tri { c: (x.c + 1) as u32, s: (x.s + x.c + 1) as u32, t: x.t + 1 }
}

pub open spec fn trun(x: Tri, k: nat) -> Tri
    decreases k,
{
    if k == 0 { x } else { tcycle(trun(x, (k - 1) as nat)) }
}

// The counter after k cycles (induction over trun, as in M138): c == k and a linear bound on s.
proof fn tri_run(k: nat)
    requires
        k <= 200,
    ensures
        trun(tinit(), k).t == k,
        trun(tinit(), k).c == k,
        trun(tinit(), k).s <= 200 * k,
    decreases k,
{
    if k > 0 {
        tri_run((k - 1) as nat);
    }
}

// ==== Part R ==================================================================================

// R1 · a bit_vector fact that reads a two-bit field across two widths changes the GOAL: it is
// proved about machine-integer names for the shift amounts, then known about the shifts in the
// ensures. The field is a u16 shift of w, the prefix a u32 shift of w widened, and j is a nat,
// which bit_vector rejects. So four names: x (u32) for w widened, a (u16) for the field, b and c
// (u32) for the prefix. Their relations go in the assert's `requires`, both casts included
// (x == w as u32, c == a as u32): bit_vector sees nothing else, let values included (E111).
proof fn r1_next_move(w: u16, j: nat)
    requires
        j < 8,
    ensures
        moves(w, j + 1) == 4 * moves(w, j) + ((w >> (14 - 2 * j) as u16) & 3u16),
{
    let x = w as u32;
    let a = (14 - 2 * j) as u16;
    let b = (16 - 2 * j) as u32;
    let c = (14 - 2 * j) as u32;
    // ? assert(x >> c == 4 * (x >> b) + ((w >> a) & 3u16) as u32) by (bit_vector) requires x == w as u32, b == c + 2, a <= 14;
    assert(x >> c == 4 * (x >> b) + ((w >> a) & 3u16) as u32) by (bit_vector) requires x == w as u32, b == c + 2, c == a as u32, a <= 14;  // ◀ R1
}

// R2 · a shift-or that appends a two-bit field, (p << 2u16) | m, is the sum 4 * p + m only while
// no bit of p falls off the top. The bit_vector fact changes the GOAL, and its range bound
// p < 0x4000 goes in its `requires`, as does the definition of the field m: let names are opaque
// inside bit_vector. The same fact says the field is at most 3.
proof fn r2_append(p: u16, y: u16)
    requires
        p < 0x4000,
    ensures
        (p << 2u16) | (y & 3u16) == 4 * p + (y & 3u16),
        y & 3u16 <= 3,
{
    let m = y & 3u16;
    // ? assert((p << 2u16) | m == 4 * p + m);
    // ? assert((p << 2u16) | m == 4 * p + m && m <= 3) by (bit_vector) requires m == y & 3u16;
    assert((p << 2u16) | m == 4 * p + m && m <= 3) by (bit_vector) requires p < 0x4000, m == y & 3u16;  // ◀ R2
}

// R3 · `assert(F) by (nonlinear_arith);` multiplies out a square, and changes the GOAL. A board of
// w x w tiles grows a border one tile wide: (w + 2) * (w + 2) tiles. The ordinary arithmetic does
// not multiply out a product of two unknowns, not even a square.
proof fn r3_border(w: nat)
    ensures
        (w + 2) * (w + 2) == w * w + 4 * w + 4,
{
    // ? assert((w + 2) * (w + 2) == w * w + 4 * w + 4);
    assert((w + 2) * (w + 2) == w * w + 4 * w + 4) by (nonlinear_arith);  // ◀ R3
}

// R4 · a bound from a square: `assert(side < 0x100) by (nonlinear_arith) requires side * side <= 0xFFFF;`
// changes the GOAL. side >= 0x100 would make the square at least 0x1_0000, and only
// nonlinear_arith knows that. It sees only its own `requires`, so the square's bound goes there.
proof fn r4_side(side: nat, tiles: nat)
    requires
        side * side == tiles,
        tiles <= 0xFFFF,
    ensures
        side < 0x100,
{
    // ? assert(side < 0x100);
    // ? assert(side < 0x100) by (nonlinear_arith);
    assert(side < 0x100) by (nonlinear_arith) requires side * side <= 0xFFFF;  // ◀ R4
}

// R5 · exec registers that refine a spec state, one invariant clause per register: `c == trun(tinit(),
// t as nat).c` changes the GOAL LIST. The exec loop keeps c, s and t in separate machine
// integers, while Tri's cycle count is a nat. Each clause says one register equals that field of
// the spec state after t cycles. A clause for every register the cycle READS is needed: s's next
// value depends on c, and without c's clause nothing is known about c inside the loop, so the
// first thing to fail is the exec addition s + c.
// R6 · a lemma called in a `proof { }` block changes the CONTEXT: tri_run gives c == t and
// s <= 200 * t, which the exec additions need inside the loop, and after the loop the bound that
// makes the narrowing cast `s as u16` keep its value. Without it the cast's value is unknown.
fn r5_r6_tri(k: u32) -> (r: u16)
    requires
        k <= 200,
    ensures
        r as u32 == trun(tinit(), k as nat).s,
{
    let mut c: u32 = 0;
    let mut s: u32 = 0;
    let mut t: u32 = 0;
    while t < k
        invariant
            t <= k,
            k <= 200,
            c == trun(tinit(), t as nat).c,  // ◀ R5
            s == trun(tinit(), t as nat).s,  // ◀ R5
        decreases k - t,
    {
        proof {
            tri_run(t as nat);  // ◀ R6
        }
        s = s + c + 1;
        c = c + 1;
        t = t + 1;
    }
    // ? assert(s < 0x10000);
    proof {
        tri_run(k as nat);  // ◀ R6
    }
    s as u16
}

// ==== Part W ==================================================================================

// W1 · R3 + R4: a board that grows a border stays small. The bound on the NEW side comes from
// its square, so first multiply that square out into the old side's terms (r3_border), which the
// `requires` bounds; then take the bound from the square (r4_side at the new side).
proof fn w1_border_side(w: nat)
    requires
        w * w + 4 * w + 4 <= 0xFFFF,
    ensures
        w + 2 < 0x100,
{
    r3_border(w);  // ◀ W1
    r4_side(w + 2, (w + 2) * (w + 2));  // ◀ W1
}

// W2 · R1 + R2: a recorder register p that holds the first j moves takes in the next one with a
// shift-or, and then holds the first j + 1. R2 turns the shift-or into 4 * p plus the field, and
// R1 says the first j + 1 moves are 4 times the first j plus the same field.
proof fn w2_record(w: u16, j: nat, p: u16)
    requires
        j < 8,
        p < 0x4000,
        p as u32 == moves(w, j),
    ensures
        ((p << 2u16) | ((w >> (14 - 2 * j) as u16) & 3u16)) as u32 == moves(w, j + 1),
{
    r1_next_move(w, j);  // ◀ W2
    r2_append(p, w >> (14 - 2 * j) as u16);  // ◀ W2
}

} // verus!
