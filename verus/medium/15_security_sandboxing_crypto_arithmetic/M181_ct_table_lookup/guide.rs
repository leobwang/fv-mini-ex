/* Guide for M181 (Oblivious table lookup).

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
  - From a terminal: `tools/check-file verus/medium/15_security_sandboxing_crypto_arithmetic/M181_ct_table_lookup/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M181` runs every experiment and prints what it says.
  - To try a SKELETON checkpoint, edit problem.rs in place and restore it (tools/check-file runs
    only the problem, solution, guide and cheatsheet paths, not a scratch copy).
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a bound check, not a lookup).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, u64, proof fn, proof
blocks, a struct with a closed view in a module).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// mod toy: a secret word, like the exercise's mod ct but with other operations. toy::Word keeps
// its u64 in a private field: outside mod toy, exec code cannot read it, and w@ (the u64 it
// holds) exists only in specs and proofs. The pub fns are the only exec operations on secrets.
// 0xFFFF_FFFF_FFFF_FFFF is the 64-bit word with every bit set (u64::MAX), the "all ones" mask.
// lt_mask(i, s) compares a public i with a secret s: all ones when i < s@, else 0. Its body has
// no branch: `(i < x.v) as u64` is a flag (0 or 1), and 0 - flag is the mask.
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

    pub fn lt_mask(i: u64, x: &Word) -> (r: Word)
        ensures r@ == if i < x@ { 0xFFFF_FFFF_FFFF_FFFFu64 } else { 0u64 }
    {
        Word { v: 0u64.wrapping_sub((i < x.v) as u64) }
    }
}

// ==== Part R ==================================================================================

// R1 · `assert(F) by (bit_vector);` changes the GOAL: &, |, ^ and ! on machine words mean
// nothing to the default solver, not even on constants: it does not know that !0 has every bit
// set. by (bit_vector) proves F on the 64-bit words themselves; afterwards F is known.
proof fn r1_all_ones()
    ensures
        !0u64 == 0xFFFF_FFFF_FFFF_FFFF,
{
    // ? assert(!0u64 == 0xFFFF_FFFF_FFFF_FFFF);
    assert(!0u64 == 0xFFFF_FFFF_FFFF_FFFF) by (bit_vector);  // ◀ R1
}

// R2 · a case split inside the bit_vector formula, `c ==> F`, changes the GOAL: bit_vector proves
// F from F alone and does not see the function's requires or earlier facts. So the case goes on
// the left of ==> (or in a `requires` attached to the assert), and the ordinary solver then
// combines it with what it knows.
proof fn r2_case_in_formula(m: u64, x: u64)
    requires
        m == 0,
    ensures
        x & !m == x,
{
    // ? assert(x & !m == x) by (bit_vector);
    assert(m == 0 ==> x & !m == x) by (bit_vector);  // ◀ R2
}

// R3 · `proof { lemma(m@, acc@); }` before `*acc = …` changes the CONTEXT: the lemma's ensures,
// with its parameters replaced by those views at that point, become known. bit_vector accepts
// plain u64 variables, not views of secrets, so the lemma takes u64 words and the caller passes
// the views. Called before acc is overwritten, it speaks about the old value, which is the one
// the new value is computed from.
proof fn r3_and_word(m: u64, a: u64)
    ensures
        m == 0xFFFF_FFFF_FFFF_FFFF ==> a & m == a,
        m == 0 ==> a & m == 0,
{
    assert(m == 0xFFFF_FFFF_FFFF_FFFF ==> a & m == a) by (bit_vector);
    assert(m == 0 ==> a & m == 0) by (bit_vector);
}

fn r3_keep_or_clear(acc: &mut toy::Word, m: &toy::Word)
    ensures
        m@ == 0xFFFF_FFFF_FFFF_FFFF ==> final(acc)@ == old(acc)@,
        m@ == 0 ==> final(acc)@ == 0,
{
    proof { r3_and_word(m@, acc@); }  // ◀ R3
    *acc = toy::and(acc, m);
}

// R4 · a loop invariant split on a SECRET against the public counter, `s@ < i ==> …` and
// `i <= s@ ==> …`, changes the GOAL LIST. Exec code cannot test s@, but specs can: what acc
// holds depends on which side of s@ the loop is, so one formula per side. Each pass proves both
// implications for i + 1, from both for i and the mask's ensures (an `if` on i < s@, which
// gives one fact per case). Here: min(s@, n) in constant time; subtracting the all-ones mask
// adds 1 (it wraps), subtracting 0 adds nothing.
fn r4_ct_min(s: &toy::Word, n: usize) -> (r: toy::Word)
    ensures
        s@ < n ==> r@ == s@,
        n <= s@ ==> r@ == n,
{
    let mut acc = toy::zero();
    for i in 0..n
        invariant
            s@ < i ==> acc@ == s@,  // ◀ R4
            i <= s@ ==> acc@ == i,  // ◀ R4
    {
        let m = toy::lt_mask(i as u64, s);
        // ? assert(i < s@ ==> m@ == 0xFFFF_FFFF_FFFF_FFFF);
        // ? assert(acc@ == i);
        acc = toy::sub(&acc, &m);
    }
    acc
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3 + R4: is s@ >= n, as a mask, in constant time. acc starts all ones and is
// ANDed with lt_mask(i, s) for every i < n: it stays all ones while i < s@ and becomes 0 at the
// first i >= s@. A bound check, not a lookup, and AND from all ones, not OR from zero: the
// exercise needs a different identity and other start values, but the same plan.
fn w1_ct_ge(s: &toy::Word, n: usize) -> (r: toy::Word)
    ensures
        n <= s@ ==> r@ == 0xFFFF_FFFF_FFFF_FFFF,
        s@ < n ==> r@ == 0,
{
    proof { r1_all_ones(); }  // ◀ W1
    let mut acc = toy::not(&toy::zero());
    for i in 0..n
        invariant
            i <= s@ ==> acc@ == 0xFFFF_FFFF_FFFF_FFFF,  // ◀ W1
            s@ < i ==> acc@ == 0,  // ◀ W1
    {
        let m = toy::lt_mask(i as u64, s);
        proof { r3_and_word(m@, acc@); }  // ◀ W1
        acc = toy::and(&acc, &m);
    }
    acc
}

} // verus!
