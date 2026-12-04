/* Guide for M135 (Carry-save accumulation).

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
  - From a terminal: `tools/check-file verus/medium/11_hardware_arithmetic_and_isa_models/M135_carry_save_accumulator/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M135` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (bytes, an OR/XOR register
pair and a register that adds each byte doubled; no compressor, no 32-bit words).
Assumed: Verus basics (fn, proof fn, requires/ensures, for loops with invariants, Vec and v@,
Seq with s.len(), s.last(), s.drop_last(), s.subrange), and E111
(`assert(F) by (bit_vector) requires A;`, wrap for a fixed-width result).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// wrap8(x) is the low 8 bits of the integer x, as a u8: the meaning of an 8-bit result.
pub open spec fn wrap8(x: int) -> u8 {
    (x % 256) as u8
}

// ox(s) = (OR of all bytes of s, XOR of all bytes of s): two registers updated by every byte.
// Like the exercise's spec fns it peels off the LAST element, and it returns a pair.
pub open spec fn ox(s: Seq<u8>) -> (u8, u8)
    decreases s.len(),
{
    if s.len() == 0 {
        (0, 0)
    } else {
        let (o, p) = ox(s.drop_last());
        (o | s.last(), p ^ s.last())
    }
}

// twice(s) = 2 * s[0] + 2 * s[1] + ... : every byte counted twice. An integer, no wrap.
pub open spec fn twice(s: Seq<u8>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { twice(s.drop_last()) + 2 * s.last() }
}

// treg(s): the same computation in an 8-bit register. Each byte is doubled by a shift left one
// place (`x << 1u8`, whose top bit falls off) and added; the register keeps the low 8 bits.
pub open spec fn treg(s: Seq<u8>) -> u8
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { wrap8(treg(s.drop_last()) + (s.last() << 1u8)) }
}

// ==== Part R ==================================================================================

// R1 · a proof fn that calls itself on `s.drop_last()` is a proof by INDUCTION on a spec fn that
// peels the last element. The call changes the CONTEXT: the lemma's own ensures for the prefix
// (the induction hypothesis) is known after it. `decreases s.len()` adds the goal that the
// prefix is shorter, which `s.len() > 0` gives.
proof fn r1_twice_even(s: Seq<u8>)
    ensures
        twice(s) % 2 == 0,
    decreases s.len(),
{
    if s.len() > 0 {
        // ? assert(twice(s.drop_last()) % 2 == 0);
        r1_twice_even(s.drop_last());  // ◀ R1
    }
}

// R2 · `assert(F) by (bit_vector);` with NO requires, about words named by `let`, changes the
// CONTEXT: F is proved for every value the names could have, then known. That is enough when F
// holds for all words (here: the bits of x are among the bits of o | x). The bit-vector solver
// never sees what a name was bound to; it needs a `requires` only when F depends on that.
proof fn r2_last_in_or(s: Seq<u8>)
    requires
        s.len() > 0,
    ensures
        ox(s).0 & s.last() == s.last(),
{
    let (o, p) = ox(s.drop_last());
    let x = s.last();
    // ? assert((o | x) & x == x);
    assert((o | x) & x == x) by (bit_vector);  // ◀ R2
}

// R3 · a fact about a truncated shift is stated with wrap8, and changes the GOAL. `y << 1u8`
// drops bit 7 of y, so `x + (y << 1u8) == x + 2 * y` (spec + is int, even inside bit_vector) is
// false for y >= 128. Modulo 2^8 the dropped bit is worth 256 ≡ 0, so the wrap8 form is true.
proof fn r3_shift_add(x: u8, y: u8)
    ensures
        wrap8(x + (y << 1u8)) == wrap8(x + 2 * y),
{
    // ? assert(x + (y << 1u8) == x + 2 * y) by (bit_vector);
    assert(wrap8(x + (y << 1u8)) == wrap8(x + 2 * y)) by (bit_vector);  // ◀ R3
}

// R4 · congruence modulo a literal needs no step: from wrap8(a) == wrap8(b) the verifier knows
// wrap8(a + k) == wrap8(b + k) by itself (a % 256 with the literal 256 is a linear fact to it):
// two values with the same low 8 bits keep them equal when the same k is added to both. The
// values themselves are not known to be equal.
proof fn r4_congruence(a: int, b: int, k: int)
    requires
        wrap8(a) == wrap8(b),
{
    // ? assert(wrap8(a + k) == wrap8(b + k));
    // ? assert(wrap8(a + k + 256) == wrap8(b + k));
    // ? assert(a == b);
}

// R5 · a loop that computes a spec fold keeps the invariant `(p, q) == f(v@.subrange(0, i))`:
// the registers hold the fold of the prefix read so far. In the body, the fold of the longer
// prefix unfolds one element only after `=~=` says that dropping its last element gives the
// shorter prefix; after the loop, one more `=~=` turns the prefix v@.subrange(0, v.len()) into
// v@. Exec `|`, `^`, `<<` compute exactly what the same operators mean in spec code.
fn r5_ox(v: &Vec<u8>) -> (r: (u8, u8))
    ensures
        r == ox(v@),
{
    let mut o: u8 = 0;
    let mut p: u8 = 0;
    for i in 0..v.len()
        invariant
            (o, p) == ox(v@.subrange(0, i as int)),  // ◀ R5
    {
        assert(v@.subrange(0, i + 1).drop_last() =~= v@.subrange(0, i as int));  // ◀ R5
        let x = v[i];
        // ? assert((o | x, p ^ x) == ox(v@.subrange(0, i + 1)));
        o = o | x;
        p = p ^ x;
    }
    assert(v@.subrange(0, v.len() as int) =~= v@);  // ◀ R5
    (o, p)
}

// R6 · `proof { lemma(x); }` inside an exec fn changes the CONTEXT: the lemma's ensures at x are
// known for the rest of the function, here for its postcondition. A proof fn called outside a
// proof block is rejected ("cannot call function ... with mode proof").
fn r6_check(v: &Vec<u8>)
    ensures
        twice(v@) % 2 == 0,
{
    proof {
        r1_twice_even(v@);  // ◀ R6
    }
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3 + R4: the 8-bit register treg holds the low 8 bits of the integer twice.
//   step: name the prefix's register value and the last byte; the hypothesis for the prefix
//   (R1); one bit_vector fact about those names with no requires, stated with wrap8 (R2, R3);
//   joining it to the hypothesis is congruence (R4), with nothing to write.
proof fn w1_treg(s: Seq<u8>)
    ensures
        treg(s) == wrap8(twice(s)),
    decreases s.len(),
{
    if s.len() == 0 {
        // base: both sides are 0
    } else {
        let h = treg(s.drop_last());
        let x = s.last();
        w1_treg(s.drop_last());  // ◀ W1
        assert(wrap8(h + (x << 1u8)) == wrap8(h + 2 * x)) by (bit_vector);  // ◀ W1
    }
}

// W2 · R5 + R6: compute ox with a loop, and promise what R2 proved: when v is not empty, the
// last byte's bits are in the OR register.
fn w2_ox_checked(v: &Vec<u8>) -> (r: (u8, u8))
    ensures
        r == ox(v@),
        v.len() > 0 ==> r.0 & v@.last() == v@.last(),
{
    let mut o: u8 = 0;
    let mut p: u8 = 0;
    for i in 0..v.len()
        invariant
            (o, p) == ox(v@.subrange(0, i as int)),  // ◀ W2
    {
        assert(v@.subrange(0, i + 1).drop_last() =~= v@.subrange(0, i as int));  // ◀ W2
        o = o | v[i];
        p = p ^ v[i];
    }
    assert(v@.subrange(0, v.len() as int) =~= v@);  // ◀ W2
    proof {
        if v.len() > 0 {
            r2_last_in_or(v@);  // ◀ W2
        }
    }
    (o, p)
}

} // verus!
