/* Guide for M154 (Buddy and parent of a block).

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
  - From a terminal: `tools/check-file verus/medium/12_kernel_memory_management/M154_buddy_block_arithmetic/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M154` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (byte offsets inside chunks of
2^s bytes: no blocks, no buddies, no XOR).
Assumed: Verus basics (fn, requires/ensures, u64, spec fn, proof fn, proof { } blocks in exec
code), `assert(F) by (bit_vector) requires A;` (E107), and pow2 from vstd (E051).
*/
use vstd::prelude::*;
use vstd::arithmetic::power2::{pow2, lemma_pow2_unfold};
use vstd::bits::{lemma_u64_shl_is_mul, lemma_u64_pow2_no_overflow, lemma_u64_low_bits_mask_is_mod};

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// Memory is cut into chunks of 2^s bytes. off(x, s) is the offset of byte x inside its chunk:
// x % 2^s, with vstd's pow2(s) == 2^s (on nat). x starts a chunk exactly when off(x, s) == 0.
pub open spec fn off(x: nat, s: nat) -> nat {
    x % pow2(s)
}

// ==== Part R ==================================================================================

// R1 · `lemma_u64_pow2_no_overflow(s as nat);` then `lemma_u64_shl_is_mul(1u64, s);` change the
// CONTEXT: afterwards `1u64 << s == pow2(s)` is known. Outside `by (bit_vector)` a shift means
// nothing to the verifier. The shift lemma (x << s == x * pow2(s)) requires that the product fits
// in a u64, and pow2 has no known values by itself: the no-overflow lemma supplies
// 0 < pow2(s) < u64::MAX.
fn r1_unit(s: u64) -> (u: u64)
    requires
        s < 20,
    ensures
        u == pow2(s as nat),
{
    let u: u64 = 1u64 << s;
    proof {
        // ? assert(u > 0);
        lemma_u64_pow2_no_overflow(s as nat);  // ◀ R1
        lemma_u64_shl_is_mul(1u64, s);  // ◀ R1
    }
    u
}

// R2 · `lemma_pow2_unfold(n);` changes the CONTEXT: pow2(n) == 2 * pow2(n - 1), for n > 0.
// pow2 is defined through vstd's opaque `pow`, so the verifier does not unfold it by itself: not
// even pow2(s + 1) > pow2(s) is known.
proof fn r2_double(s: nat)
    ensures
        pow2(s + 1) == 2 * pow2(s),
{
    // ? assert(pow2(s + 1) > pow2(s));
    lemma_pow2_unfold(s + 1);  // ◀ R2
}

// R3 · `lemma_u64_low_bits_mask_is_mod(x, n);` changes the CONTEXT: afterwards
// x & (low_bits_mask(n) as u64) == x % (pow2(n) as u64) is known, where low_bits_mask(n) is
// pow2(n) - 1, the word whose n low bits are 1. It translates both ways: a `%` fact in the spec
// becomes a mask fact that `by (bit_vector)` can use, and a mask fact proved there becomes a `%`
// fact again. Here: the offset computed with a mask is the spec's `%`.
fn r3_offset(x: u64, s: u64) -> (o: u64)
    requires
        s < 20,
    ensures
        o == off(x as nat, s as nat),
{
    let u: u64 = 1u64 << s;
    proof {
        lemma_u64_pow2_no_overflow(s as nat);
        lemma_u64_shl_is_mul(1u64, s);
    }
    let o: u64 = x & (u - 1);
    proof {
        // ? assert(o < u);
        lemma_u64_low_bits_mask_is_mod(x, s as nat);  // ◀ R3
    }
    o
}

// R4 · `assert(F) by (bit_vector) requires A;` with a VARIABLE shift changes the CONTEXT: the
// bit-vector solver proves F about u64 words from A alone, then F is known. Inside, write the
// u64 operations: add(a, b), sub(a, b) (wrapping, like the machine); `a - b` in spec code is an
// int, and `int & u64` does not type-check. The fn's requires are NOT visible inside: restate
// them in A. Here: setting a clear bit with | adds 2^s.
proof fn r4_set_is_add(x: u64, s: u64, m: u64)
    requires
        s < 20,
        m == 1u64 << s,
        x & m == 0,
    ensures
        x | m == add(x, m),
{
    // ? assert(x | m == add(x, m)) by (bit_vector);
    assert(x | m == add(x, m)) by (bit_vector) requires m == 1u64 << s, x & m == 0u64;  // ◀ R4
}

// R5 · a BOUND on a shifted word, `assert(m <= 0x8_0000u64) by (bit_vector) requires m == 1u64 << s,
// s < 20u64;`, changes the CONTEXT. Outside bit_vector, add(x, m) is x + m only when the verifier
// knows the sum fits in a u64: an add(..) fact from R4 says nothing about x + m until then. (It
// is the same bound that rules out overflow on an exec `x + m`.)
proof fn r5_no_wrap(x: u64, s: u64, m: u64)
    requires
        s < 20,
        m == 1u64 << s,
        x < 0x1_0000_0000,
        x | m == add(x, m),
    ensures
        x | m == x + m,
{
    assert(m <= 0x8_0000u64) by (bit_vector) requires m == 1u64 << s, s < 20u64;  // ◀ R5
}

// ==== Part W ==================================================================================

// W1 · R1 + R3 + R4 + R5: if x starts a chunk of 2^s bytes, so does x + 2^s, the next one.
//   The round trip: the spec fact off(x, s) == 0 becomes a mask fact (R3), the bit-vector solver
//   proves the mask fact for the sum (R4), and R3 again turns it back into off(.., s) == 0.
//   R1 ties m to pow2(s); R5's bound makes the exec `x + m` safe and add(x, m) equal to x + m.
//   The mask lemma at x has no step mark: without it the bit_vector assert's requires
//   `x & sub(m, 1u64) == 0u64` is not known, and Verus says "requires not satisfied" there.
fn w1_next_chunk(x: u64, s: u64) -> (y: u64)
    requires
        s < 20,
        x < 0x1_0000_0000,
        off(x as nat, s as nat) == 0,
    ensures
        y == x + pow2(s as nat),
        off(y as nat, s as nat) == 0,
{
    let m: u64 = 1u64 << s;
    proof {
        lemma_u64_pow2_no_overflow(s as nat);
        lemma_u64_shl_is_mul(1u64, s);
        assert(m <= 0x8_0000u64) by (bit_vector) requires m == 1u64 << s, s < 20u64;  // ◀ W1
        lemma_u64_low_bits_mask_is_mod(x, s as nat);
    }
    let y: u64 = x + m;
    proof {
        // ? assert(off(y as nat, s as nat) == 0);
        assert(y & sub(m, 1u64) == 0u64) by (bit_vector) requires m == 1u64 << s, s < 20u64, x & sub(m, 1u64) == 0u64, y == add(x, m);  // ◀ W1
        lemma_u64_low_bits_mask_is_mod(y, s as nat);  // ◀ W1
    }
    y
}

} // verus!
