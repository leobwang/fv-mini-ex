/* Guide for M183 (X25519 scalar clamping).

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
  - From a terminal: `tools/check-file verus/medium/15_security_sandboxing_crypto_arithmetic/M183_x25519_scalar_clamp/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M183` runs every experiment and prints what it says.
  - To try a SKELETON checkpoint, edit problem.rs in place and restore it (tools/check-file runs
    only the problem, solution, guide and cheatsheet paths, not a scratch copy).
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a plain byte sum, not a
weighted value), with a given split lemma like the exercise's le_last.
Assumed: Verus basics (fn, requires/ensures, u8, Seq and s.len(), spec fn, proof fn and calling
one, if/else in proofs, fixed-size arrays and a@, old(a)/final(a) on a &mut parameter).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// tot(s) = s[0] + s[1] + … + s[len-1], the plain sum of the bytes. Like the exercise's spec fn it
// peels off the FIRST element: tot(s) is defined from tot(s.drop_first()).
spec fn tot(s: Seq<u8>) -> nat
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { s[0] as nat + tot(s.drop_first()) }
}

// pow3(n) = 3^n.
spec fn pow3(n: nat) -> nat
    decreases n,
{
    if n == 0 { 1 } else { 3 * pow3((n - 1) as nat) }
}

// Given, proved (like the exercise's le_last): tot split at the LAST element.
proof fn tot_last(s: Seq<u8>)
    requires
        s.len() > 0,
    ensures
        tot(s) == tot(s.drop_last()) + s.last(),
    decreases s.len(),
{
    if s.len() == 1 {
        assert(tot(s.drop_first()) == 0);
    } else {
        tot_last(s.drop_first());
        assert(s.drop_first().drop_last() =~= s.drop_last().drop_first());
    }
}

// ==== Part R ==================================================================================

// R1 · a proof fn that calls itself on s.drop_first() is a proof by induction on s.len(). The
// call changes the CONTEXT: its ensures for the shorter sequence becomes known (the induction
// hypothesis). `decreases s.len()` adds the GOAL that the call's argument is shorter.
proof fn r1_bound(s: Seq<u8>)
    ensures
        tot(s) <= 255 * s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        // ? r1_bound(s);
        r1_bound(s.drop_first());  // ◀ R1
    }
}

// R2 · `assert(F) by (compute);` changes the GOAL: Verus evaluates F itself, unfolding pow3 to
// any depth, so a value 20 levels down needs no fuel and no lemma. Afterwards F is known.
proof fn r2_compute()
    ensures
        pow3(20) == 3486784401,
{
    // ? assert(pow3(20) == 3486784401);
    assert(pow3(20) == 3486784401) by (compute);  // ◀ R2
}

// R3 · `assert(F) by (bit_vector);` on u8 words changes the GOAL: &, | and % of a masked byte
// mean nothing to the default solver. bit_vector proves F on the 8-bit words themselves.
proof fn r3_bytes(x: u8)
    ensures
        (x & 0xF0) % 16 == 0,
        0x80 <= (x | 0x80),
{
    // ? assert((x & 0xF0) % 16 == 0);
    assert((x & 0xF0) % 16 == 0) by (bit_vector);  // ◀ R3
    assert(0x80 <= (x | 0x80)) by (bit_vector);  // ◀ R3
}

// R4 · `proof { lemma(w[0]); }` before `w[0] = …` changes the CONTEXT: the lemma's ensures about
// the current byte become known. bit_vector does not take array entries or old(), so the lemma
// takes a plain u8 and is called before the write, while w[0] is still the old byte. The write
// itself makes final(w)@ the old w@ with entry 0 replaced.
fn r4_mask(w: &mut [u8; 4])
    ensures
        final(w)@[0] == old(w)@[0] & 0xF0,
        final(w)@[0] % 16 == 0,
        forall|i: int| 1 <= i < 4 ==> final(w)@[i] == old(w)@[i],
{
    proof { r3_bytes(w[0]); }  // ◀ R4
    w[0] = w[0] & 0xF0;
}

// R5 · restating a product with the factors you know changes the CONTEXT. The solver treats
// pow3((s.len() - 1) as nat) * s.last() as a term of its own: knowing the first factor is 81 does
// not turn the product into 81 * s[4]. An assert that writes the product as pow3(4) * s[4]
// links the two, and the bound is then linear.
proof fn r5_instance(s: Seq<u8>)
    requires
        s.len() == 5,
        s.last() <= 2,
    ensures
        pow3((s.len() - 1) as nat) * s.last() <= 162,
{
    assert(pow3(4) == 81) by (compute);
    // ? assert(pow3((s.len() - 1) as nat) == 81);
    assert(pow3((s.len() - 1) as nat) * s.last() == pow3(4) * s[4]);  // ◀ R5
}

// ==== Part W ==================================================================================

// W1 · R1 + R3 + R4 with the given split: set the top bit of the last byte of a 4-byte array,
// then bound the sum of the bytes from both sides: the given split at the last byte gives the
// lower bound, the induction bound (R1) the upper one, and the bit lemma (R3) is called before
// the write (R4).
fn w1_flag(w: &mut [u8; 4])
    ensures
        final(w)@[3] == old(w)@[3] | 0x80,
        0x80 <= tot(final(w)@) <= 4 * 255,
{
    proof { r3_bytes(w[3]); }  // ◀ W1
    w[3] = w[3] | 0x80;
    proof {
        tot_last(w@);  // ◀ W1
        r1_bound(w@);  // ◀ W1
    }
}

} // verus!
