/* Guide for H064 (Popcount (Kernighan)).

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
  - From a terminal: `tools/check-file verus/hard/10_bits_bytes_encodings/H064_popcount/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H064` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no popcount, no x & (x - 1) count).
Assumed: Verus basics (fn, requires/ensures, while loops with invariants, u64, spec fn, proof fn,
recursive spec fns with decreases).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// bitlen(x) = how many binary digits x has (0 for 0): the number of halvings that reach 0. Like
// the exercise's spec it peels off the LOWEST bit: bitlen(x) is defined from bitlen(x / 2).
pub open spec fn bitlen(x: u64) -> nat
    decreases x,
{
    if x == 0 { 0 } else { 1 + bitlen(x / 2) }
}

// bitlen(z) is 0 exactly for z == 0. The verifier unfolds bitlen(z) once by itself, so the body
// is empty; what matters is that a CALL puts this fact about one particular z into the context.
proof fn lemma_bitlen_zero(z: u64)
    ensures
        bitlen(z) == 0 <==> z == 0,
{
}

// ==== Part R ==================================================================================

// R1 · `sub(y, 1)` is y - 1 computed in u64: it wraps around (sub(0, 1) is 2^64 - 1). In spec code
// `y - 1` is an int, which is not a u64 and cannot go into `&`. Exec `y - 1` adds an UNDERFLOW goal
// to the GOAL LIST; a guard such as `y != 0` discharges it, and then exec `y - 1` is sub(y, 1).
fn r1_clear_lowest(y: u64) -> (r: u64)
    ensures
        y != 0 ==> r == y & sub(y, 1),
{
    // ? assert(sub(y, 1) < y);
    if y == 0 { return 0; }  // ◀ R1
    // ? assert(sub(y, 1) == y - 1);
    // ? assert(sub(0u64, 1) == 0xFFFF_FFFF_FFFF_FFFFu64) by (bit_vector);
    y & (y - 1)
}

// R2 · `assert(F) by (bit_vector) requires A;` changes the GOAL: F is proved about 64-bit words
// (& | ^ << >> and + - by constants), from A ONLY. Nothing else in the context is visible inside:
// not the function's requires, not earlier asserts, and no spec fn calls. The ordinary solver
// knows almost nothing about & | ^, so plain `assert(F);` fails.
proof fn r2_bits(x: u64, y: u64)
    requires
        x & y == 0,
    ensures
        x | y == x ^ y,
{
    // ? assert(x | y == x ^ y);
    // ? assert(x | y == x ^ y) by (bit_vector);
    assert(x | y == x ^ y) by (bit_vector) requires x & y == 0;  // ◀ R2
}

// R3 · `/ 2` and `% 2` work inside `by (bit_vector)`: x / 2 is x >> 1 and x % 2 is x & 1. So a fact
// that links bit operations to halving, the shape a lowest-bit-first spec fn needs, is one
// bit_vector assert. It changes the GOAL; the ensures then carry it to every caller.
proof fn r3_halve(x: u64)
    ensures
        (x | 1) / 2 == x / 2,
        (x | 1) % 2 == 1,
{
    // ? assert(x / 2 == x >> 1) by (bit_vector);
    assert((x | 1) / 2 == x / 2 && (x | 1) % 2 == 1) by (bit_vector);  // ◀ R3
}

// R4 · induction on x / 2: a proof fn that calls itself on the halved value changes the CONTEXT.
// The call puts the ensures at x / 2 (the induction hypothesis) into the context; `decreases`
// adds the goal that the argument shrank (x / 2 < x when x != 0). A call on x itself fails it.
proof fn r4_mono(a: u64, b: u64)
    requires
        a <= b,
    ensures
        bitlen(a) <= bitlen(b),
    decreases b,
{
    if a != 0 {
        // ? r4_mono(a, b);
        r4_mono(a / 2, b / 2);  // ◀ R4
    }
}

// R5 · `proof { l(x); }` inside an exec fn changes the CONTEXT: exec code cannot call a proof fn
// directly, so the call goes in a proof block. l's requires at x become a goal there, and its
// ensures at x are known for the rest of the function.
fn r5_call(a: u64, b: u64) -> (c: u64)
    requires
        a <= b,
    ensures
        bitlen(c) <= bitlen(b),
{
    // ? assert(bitlen(a) <= bitlen(b));
    proof { r4_mono(a, b); }  // ◀ R5
    a
}

// R6 · the loop `while y != 0 { y = y & (y - 1); … }` clears the lowest 1 bit of y per pass. Its
// `decreases y` adds a GOAL each pass: the new y is smaller. The solver cannot see y & (y - 1) < y
// by itself (it is a bit fact, R2); one bit_vector assert before the update supplies it. The guard
// y != 0 also makes the exec `y - 1` safe (R1).
fn r6_clear_all(x: u64) -> (n: u64)
    ensures
        n <= x,
{
    let mut y = x;
    let mut n: u64 = 0;
    while y != 0
        invariant
            n + y <= x,
        decreases y,
    {
        // ? assert(y & sub(y, 1) < y);
        assert(y & sub(y, 1) < y) by (bit_vector) requires y != 0;  // ◀ R6
        y = y & (y - 1);
        n = n + 1;
    }
    n
}

// ==== Part W ==================================================================================

// W1 · R2 + R3 + R4: bitlen(x | (x / 2)) == bitlen(x), by induction on x / 2. One bit_vector
//   assert (no requires, so it also covers x == 0) says how x | (x / 2) halves and when it is 0;
//   then the induction hypothesis at x / 2 finishes, with bitlen unfolding once by itself.
proof fn w1_or_half(x: u64)
    ensures
        bitlen(x | (x / 2)) == bitlen(x),
    decreases x,
{
    assert((x | (x / 2)) / 2 == (x / 2) | ((x / 2) / 2) && ((x | (x / 2)) == 0) == (x == 0)) by (bit_vector);  // ◀ W1
    if x != 0 {
        w1_or_half(x / 2);  // ◀ W1
    }
}

// W2 · R6's loop shape on halving: count the halvings of x with a counter r.
//   invariant: what is counted plus what is left is the total, r + bitlen(y) == bitlen(x);
//   and a bound r + y <= x, so `r + 1` cannot overflow. After the loop y == 0 and bitlen(0) == 0.
fn w2_bitlen_loop(x: u64) -> (r: u64)
    ensures
        r == bitlen(x),
{
    let mut y = x;
    let mut r: u64 = 0;
    while y != 0
        invariant
            r + bitlen(y) == bitlen(x),  // ◀ W2
            r + y <= x,  // ◀ W2
        decreases y,
    {
        y = y / 2;
        r = r + 1;
    }
    r
}

// W3 · R1 + R5: an O(1) test for bitlen(x) == 1. For x != 0, bitlen(x) unfolds to
//   1 + bitlen(x / 2) by itself, but the fact "bitlen(x / 2) == 0 exactly when x / 2 == 0" needs a
//   call at that argument; the x == 0 case is answered first.
fn w3_is_one(x: u64) -> (b: bool)
    ensures
        b == (bitlen(x) == 1),
{
    if x == 0 {
        false
    } else {
        proof { lemma_bitlen_zero(x / 2); }  // ◀ W3
        x / 2 == 0
    }
}

} // verus!
