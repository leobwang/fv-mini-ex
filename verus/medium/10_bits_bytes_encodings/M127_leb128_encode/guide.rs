/* Guide for M127 (LEB128 encode).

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
  - From a terminal: `tools/check-file verus/medium/10_bits_bytes_encodings/M127_leb128_encode/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M127` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (the decimal digits of a u32,
least significant first; no 7-bit groups, no continuation bit).
Assumed: Verus basics (fn, requires/ensures, while loops with invariants and decreases, assert,
spec fn, proof fn), u32/u64, Vec::push and v@, that spec arithmetic is on int, and
`assert(F) by (bit_vector);` (E029).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// dec(x) is the decimal digits of x, least significant first, one digit value (0..9) per byte:
// dec(305) == [5, 0, 3]. pow10(k) is 10^k.
pub open spec fn dec(x: nat) -> Seq<u8>
    decreases x,
{
    if x < 10 {
        seq![x as u8]
    } else {
        seq![(x % 10) as u8] + dec(x / 10)
    }
}

pub open spec fn pow10(k: nat) -> nat
    decreases k,
{
    if k == 0 { 1 } else { 10 * pow10((k - 1) as nat) }
}

// ==== Part R ==================================================================================

// R1 · a loop that writes an encoding front to back keeps the invariant "written so far, then the
// encoding of what is left, is the whole encoding": out@ + dec(rest) == dec(x). It changes the
// GOAL LIST (it must hold before the loop and be kept by each pass), and after the loop it is the
// only thing known about out. Each pass unfolds dec(rest) one level by itself, and the Seq laws
// regroup (out@.push(d)) + t as out@ + (seq![d] + t) without help: no `=~=` needed.
fn r1_digits(x: u32) -> (r: Vec<u8>)
    ensures
        r@ == dec(x as nat),
{
    let mut out: Vec<u8> = Vec::new();
    let mut rest: u32 = x;
    while rest >= 10
        invariant
            out@ + dec(rest as nat) == dec(x as nat),  // ◀ R1
        decreases rest,
    {
        // ? assert(dec(rest as nat) == seq![(rest % 10) as u8] + dec((rest / 10) as nat));
        out.push((rest % 10) as u8);
        rest = rest / 10;
    }
    // ? assert(dec(rest as nat) == seq![rest as u8]);
    out.push(rest as u8);
    out
}

// R2 · `assert(A == B && C == D) by (bit_vector);` changes the CONTEXT: it ties exec bit
// operations to the `/` and `%` a spec is written with. To the ordinary solver `&`, `|` and `>>`
// mean nothing, so v >> 4 == v / 16 is unknown until a bit_vector assert proves it. An identity
// that holds for EVERY u32 and mentions only v needs no `requires` at all. Afterwards casting
// either side `as u8` gives the same byte: two casts of equal values are equal.
fn r2_nibble(v: u32) -> (r: (u32, u32))
    ensures
        r.0 == v % 16 + 16,
        r.1 == v / 16,
{
    // ? assert(v >> 4 == v / 16);
    assert(((v & 0xF) | 0x10) == v % 16 + 16 && v >> 4 == v / 16) by (bit_vector);  // ◀ R2
    // ? assert((((v & 0xF) | 0x10) as u8) == ((v % 16 + 16) as u8));
    (((v & 0xF) | 0x10), v >> 4)
}

// R3 · a proof fn that calls itself on a smaller argument is a proof by INDUCTION. The recursive
// call changes the CONTEXT: its `ensures` (the induction hypothesis) becomes known for the smaller
// argument. `decreases x` makes the verifier check that x / 10 < x on that branch. Unfolding
// dec(x) one level alone says dec(x).len() == 1 + dec(x / 10).len(), and nothing about the second
// term: that is what the call adds.
proof fn r3_len_le(x: nat)
    ensures
        dec(x).len() <= x + 1,
    decreases x,
{
    if x >= 10 {
        r3_len_le(x / 10);  // ◀ R3
    }
}

// R4 · a recursive spec fn unfolds ONE level at each call that appears. pow10(1) appears in the
// requires, so 10 * pow10(0) is known, but pow10(0) itself does not appear and stays a name.
// Mentioning it, `assert(pow10(0) == 1);`, makes it appear (and it unfolds to 1), which changes
// the CONTEXT: now pow10(1) == 10 is known.
proof fn r4_one_level(x: nat)
    requires
        x < pow10(1),
    ensures
        x < 10,
{
    // ? assert(pow10(1) == 10);
    assert(pow10(0) == 1);  // ◀ R4
}

// R5 · `assert(F) by (compute);` changes the GOAL: Verus's interpreter evaluates F, unfolding
// pow10 to any depth, and the solver proves only what is left (here: nothing). Without it the
// solver unfolds pow10(10) one level and knows nothing about pow10(9). It works on closed terms
// only, with no variables.
proof fn r5_ten_digits()
    ensures
        pow10(10) > 0xFFFF_FFFF,
{
    // ? assert(pow10(10) > 0xFFFF_FFFF);
    assert(pow10(10) > 0xFFFF_FFFF) by (compute);  // ◀ R5
}

// ==== Part W ==================================================================================

// W1 · R3 + R4: below 10^k, a number has at most k decimal digits. Induction on k: for x >= 10,
// x / 10 < pow10(k - 1), and the call on (x / 10, k - 1) needs 1 <= k - 1, which holds because
// x >= 10 == pow10(1): one level below what the verifier unfolds, so mention pow10(0) (R4).
proof fn w1_dec_len(x: nat, k: nat)
    requires
        1 <= k,
        x < pow10(k),
    ensures
        dec(x).len() <= k,
    decreases k,
{
    if x >= 10 {
        assert(pow10(0) == 1);  // ◀ W1
        w1_dec_len(x / 10, (k - 1) as nat);  // ◀ W1
    }
}

// W2 · R1 + R5 + W1: the decimal digits of a u32, with the length bound r.len() <= 10. The loop
// gives r@ == dec(x) (R1); then a closed fact by (compute) (R5) lets the lemma's requires hold at
// k = 10, and a lemma call inside `proof { }` adds its ensures for x.
fn w2_digits_bounded(x: u32) -> (r: Vec<u8>)
    ensures
        r@ == dec(x as nat),
        r.len() <= 10,
{
    let mut out: Vec<u8> = Vec::new();
    let mut rest: u32 = x;
    while rest >= 10
        invariant
            out@ + dec(rest as nat) == dec(x as nat),  // ◀ W2
        decreases rest,
    {
        out.push((rest % 10) as u8);
        rest = rest / 10;
    }
    out.push(rest as u8);
    assert(pow10(10) > 0xFFFF_FFFF) by (compute);  // ◀ W2
    proof {
        w1_dec_len(x as nat, 10);  // ◀ W2
    }
    out
}

} // verus!
