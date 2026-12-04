/* Guide for M179 (Constant-time conditional swap).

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
  - From a terminal: `tools/check-file verus/medium/15_security_sandboxing_crypto_arithmetic/M179_ct_cswap_field_elements/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M179` runs every experiment and prints what it says.
  - To try a SKELETON checkpoint, edit problem.rs in place and restore it (tools/check-file runs
    only the problem, solution, guide and cheatsheet paths, not a scratch copy).
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a select, not a swap).
Assumed: Verus basics (fn, requires/ensures, u64, proof fn, proof blocks, fixed-size arrays and
a@, a struct with a closed view in a module).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// mod toy: a secret word, like the exercise's mod ct but with other operations. toy::Word keeps
// its u64 in a private field: outside mod toy, exec code cannot read it, and w@ (the u64 it
// holds) exists only in specs and proofs. The pub fns are the only exec operations on secrets.
// 0xFFFF_FFFF_FFFF_FFFF is the 64-bit word with every bit set (u64::MAX), the "all ones" mask.
mod toy {
    use vstd::prelude::*;

    pub struct Word { v: u64 }

    impl View for Word {
        type V = u64;
        closed spec fn view(&self) -> Self::V { self.v }
    }

    pub fn zero() -> (r: Word) ensures r@ == 0 { Word { v: 0 } }

    pub fn sub(x: &Word, y: &Word) -> (r: Word) ensures r@ == x@.wrapping_sub(y@) {
        Word { v: x.v.wrapping_sub(y.v) }
    }

    pub fn and(x: &Word, y: &Word) -> (r: Word) ensures r@ == x@ & y@ { Word { v: x.v & y.v } }

    pub fn or(x: &Word, y: &Word) -> (r: Word) ensures r@ == x@ | y@ { Word { v: x.v | y.v } }

    pub fn not(x: &Word) -> (r: Word) ensures r@ == !x@ { Word { v: !x.v } }
}

// The views of a 3-entry array of secrets, as a sequence of u64.
spec fn words3(a: [toy::Word; 3]) -> Seq<u64> {
    a@.map_values(|w: toy::Word| w@)
}

// ==== Part R ==================================================================================

// R1 · a secret mask from a secret bit, `sub(zero, s)`, changes the CONTEXT: its ensures says
// m@ == 0u64.wrapping_sub(s@), the difference wrapped into 0 .. 2^64 - 1. So 0 - 1 wraps to
// 2^64 - 1, the all-ones mask, and 0 - 0 is 0; the verifier knows both cases by itself. Only for
// a bit: `requires s@ <= 1` is what makes m@ one of the two masks (s@ == 2 gives ...FFFE).
fn r1_mask_from_bit(s: &toy::Word) -> (m: toy::Word)
    requires s@ <= 1,  // ◀ R1
    ensures
        m@ == 0 || m@ == 0xFFFF_FFFF_FFFF_FFFF,
        s@ == 1 ==> m@ == 0xFFFF_FFFF_FFFF_FFFF,
{
    let z = toy::zero();
    let m = toy::sub(&z, s);
    // ? let m = toy::sub(s, &z);
    // ? assert(m@ == (0 - s@) % 0x1_0000_0000_0000_0000);
    m
}

// R2 · `assert(F) by (bit_vector);` changes the GOAL: ^, &, | and ! on machine words mean nothing
// to the default solver, so a plain assert of a bit fact fails even when it is true. by
// (bit_vector) proves F on the 64-bit words themselves; afterwards F is known.
proof fn r2_xor_twice(x: u64, y: u64)
    ensures
        (x ^ y) ^ y == x,
{
    // ? assert((x ^ y) ^ y == x);
    assert((x ^ y) ^ y == x) by (bit_vector);  // ◀ R2
}

// R3 · a case split inside the bit_vector formula, `c ==> F`, changes the GOAL: bit_vector proves
// F from F alone and does not see the function's requires or earlier facts. So the case goes on
// the left of ==> (or in a `requires` attached to the assert), and the ordinary solver then
// combines it with what it knows.
proof fn r3_case_in_formula(m: u64, x: u64, y: u64)
    requires
        m == 0,
    ensures
        x | (m & y) == x,
{
    // ? assert(x | (m & y) == x) by (bit_vector);
    assert(m == 0 ==> x | (m & y) == x) by (bit_vector);  // ◀ R3
}

// R4 · `proof { lemma(m@, a[0]@); }` in an exec fn changes the CONTEXT: the lemma's ensures, with
// its parameters replaced by those views at that point, become known. bit_vector accepts plain
// u64 variables, not views of secrets nor array entries, so the lemma takes u64 words and the
// caller passes the views. Called on a[0]@ before a[0] is overwritten, it speaks about the old
// entry: no old() and no ghost copy are needed.
proof fn r4_and_mask(m: u64, x: u64)
    ensures
        m == 0xFFFF_FFFF_FFFF_FFFF ==> m & x == x,
        m == 0 ==> m & x == 0,
{
    assert(m == 0xFFFF_FFFF_FFFF_FFFF ==> m & x == x) by (bit_vector);
    assert(m == 0 ==> m & x == 0) by (bit_vector);
}

fn r4_keep_or_clear(m: &toy::Word, a: &mut [toy::Word; 3])
    ensures
        m@ == 0xFFFF_FFFF_FFFF_FFFF ==> words3(*final(a)) == words3(*old(a)),
        m@ == 0 ==> words3(*final(a)) == seq![0u64, 0u64, 0u64],
{
    proof { r4_and_mask(m@, a[0]@); }  // ◀ R4
    a[0] = toy::and(m, &a[0]);
    proof { r4_and_mask(m@, a[1]@); }
    a[1] = toy::and(m, &a[1]);
    proof { r4_and_mask(m@, a[2]@); }  // ◀ R4
    a[2] = toy::and(m, &a[2]);
}

// R5 · `a[i] = e` on a `&mut [T; N]` changes the CONTEXT: a@ becomes the old a@ with entry i
// replaced, the same length N, and the other entries keep their old values. An ensures between
// two sequences is proved entry by entry, so every entry of the final array must be known; one
// missing write leaves that entry at its old value.
fn r5_clear3(a: &mut [toy::Word; 3])
    ensures
        words3(*final(a)) == seq![0u64, 0u64, 0u64],
{
    a[0] = toy::zero();
    a[1] = toy::zero();
    // ? assert(a[2]@ == old(a)[2]@);
    a[2] = toy::zero();  // ◀ R5
    // ? assert(words3(*a) == words3(*old(a)).update(0, 0).update(1, 0).update(2, 0));
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3 + R4 + R5: dalek-style conditional assign, a = b when c@ == 1, a unchanged
// when c@ == 0, with the select idiom (x & !m) | (y & m). One output and a select, not two outputs
// and an XOR: the exercise needs a different identity, but the same plan.
proof fn w1_select(m: u64, x: u64, y: u64)
    ensures
        m == 0xFFFF_FFFF_FFFF_FFFF ==> (x & !m) | (y & m) == y,
        m == 0 ==> (x & !m) | (y & m) == x,
{
    assert(m == 0xFFFF_FFFF_FFFF_FFFF ==> (x & !m) | (y & m) == y) by (bit_vector);  // ◀ W1
    assert(m == 0 ==> (x & !m) | (y & m) == x) by (bit_vector);  // ◀ W1
}

fn w1_ct_assign(c: &toy::Word, a: &mut [toy::Word; 3], b: &[toy::Word; 3])
    requires
        c@ <= 1,
    ensures
        c@ == 1 ==> words3(*final(a)) == words3(*b),
        c@ == 0 ==> words3(*final(a)) == words3(*old(a)),
{
    let m = toy::sub(&toy::zero(), c);
    let nm = toy::not(&m);
    proof { w1_select(m@, a[0]@, b[0]@); }
    a[0] = toy::or(&toy::and(&a[0], &nm), &toy::and(&b[0], &m));
    proof { w1_select(m@, a[1]@, b[1]@); }  // ◀ W1
    a[1] = toy::or(&toy::and(&a[1], &nm), &toy::and(&b[1], &m));
    proof { w1_select(m@, a[2]@, b[2]@); }
    a[2] = toy::or(&toy::and(&a[2], &nm), &toy::and(&b[2], &m));
}

} // verus!
