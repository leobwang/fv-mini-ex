/* Guide for M171 (QUIC variable-length integer).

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
  - From a terminal: `tools/check-file verus/medium/14_packet_processing_and_networking/M171_quic_varint_decode/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M171` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (hex digits, 4 bits each, in a
u64: no length prefix, no 8-bit bytes, no Option).
Assumed: Verus basics (fn, requires/ensures, while loops with invariants and decreases,
u8/u32/u64/usize, slices and b@, spec fn, proof fn, proof { } blocks, Option).
*/
use vstd::prelude::*;
use vstd::arithmetic::power2::{pow2, lemma2_to64, lemma_pow2_adds, lemma_pow2_strictly_increases};

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// hexval(s, j) = the value of the first j hex digits of s, most significant first. Each byte
// carries one digit in its low 4 bits (s[t] % 16). It recurses on the digit COUNT j.
pub open spec fn hexval(s: Seq<u8>, j: int) -> int
    decreases j,
{
    if j <= 0 { 0 } else { hexval(s, j - 1) * 16 + s[j - 1] % 16 }
}

// ==== Part R ==================================================================================

// R1 · `lemma2_to64();` changes the CONTEXT. vstd's pow2(e) is defined through an opaque `pow`, so
// the verifier knows no value of it, not even pow2(0) == 1. The lemma's ensures state the values
// pow2(0) .. pow2(32) and pow2(64) as numbers; after the call they are known. A spec that says
// "2 to the power of a small field" then matches an exec `if` chain over the field's values.
fn r1_sector_bytes(c: u8) -> (s: u32)
    requires
        c < 4,
    ensures
        s == pow2(c as nat + 9),
{
    // ? assert(pow2(9) == 512);
    proof {
        lemma2_to64();  // ◀ R1
    }
    if c == 0 {
        512
    } else if c == 1 {
        1024
    } else if c == 2 {
        2048
    } else {
        4096
    }
}

// R2 · `ensures r is Some <==> C, r matches Some((x, y)) ==> P(x, y)` changes the GOAL LIST at
// every return. `return None;` must prove !C. `Some((a, b))` must prove C and P(a, b), with x, y
// bound to a, b by the `matches` pattern. After `if !C { return None; }` the code below knows C,
// which is what makes the reads in bounds.
fn r2_type_length(b: &[u8]) -> (r: Option<(u8, u8)>)
    ensures
        r is Some <==> b.len() >= 2,
        r matches Some((t, l)) ==> t == b[0] && l == b[1],
{
    if b.len() < 2 { return None; }  // ◀ R2
    // ? return None;
    // ? return Some((b[1], b[0]));
    Some((b[0], b[1]))
}

// R3 · `lemma_pow2_adds(e1, e2);` changes the CONTEXT: afterwards
// pow2(e1 + e2) == pow2(e1) * pow2(e2) is known. With pow2(4) == 16 (R1) this says
// pow2(e + 4) == 16 * pow2(e): the bound grows by the same factor as a value that takes one more
// digit, so v < pow2(e) and d < 16 give v * 16 + d < pow2(e + 4).
proof fn r3_one_more_digit(v: int, d: int, e: nat)
    requires
        0 <= v < pow2(e),
        0 <= d < 16,
    ensures
        v * 16 + d < pow2(e + 4),
{
    lemma2_to64();
    // ? assert(pow2(e + 4) == pow2(e) * 16);
    lemma_pow2_adds(e, 4);  // ◀ R3
}

// R4 · `lemma_pow2_strictly_increases(e1, e2);` (requires e1 < e2) changes the CONTEXT:
// afterwards pow2(e1) < pow2(e2). R1 gives numbers only for pow2(0) .. pow2(32) and pow2(64), so
// for a variable exponent that may lie past 32 the verifier knows nothing about pow2(e). Comparing
// with pow2(64) == 0x1_0000_0000_0000_0000 turns x < pow2(e) into the bound an overflow check
// needs.
fn r4_successor(x: u64, e: u32) -> (y: u64)
    requires
        e < 64,
        x < pow2(e as nat),
    ensures
        y == x + 1,
{
    proof {
        lemma2_to64();
        // ? assert(x + 1 < 0x1_0000_0000_0000_0000);
        lemma_pow2_strictly_increases(e as nat, 64);  // ◀ R4
    }
    x + 1
}

// ==== Part W ==================================================================================

// W1 · R1 + R3 + R4: the value of up to 15 hex digits, accumulated v = v * 16 + digit in a u64.
//   invariants: n <= 15 restated (loop isolation), v is the value of the digits before i, and
//   v < pow2(4 * i) bounds it. In the body: the lemma facts again (a lemma called before the loop
//   is not known inside it), R3 to keep the bound, R4 to compare pow2(4 * i + 4) with pow2(64) for
//   the overflow check.
fn w1_hex_value(s: &[u8]) -> (v: u64)
    requires
        s.len() <= 15,
    ensures
        v == hexval(s@, s.len() as int),
        v < pow2(4 * s.len() as nat),
{
    let n = s.len();
    let mut v: u64 = 0;
    let mut i: usize = 0;
    proof { lemma2_to64(); }  // ◀ W1
    while i < n
        invariant
            n == s.len(),
            n <= 15,  // ◀ W1
            i <= n,
            v == hexval(s@, i as int),
            v < pow2(4 * i as nat),  // ◀ W1
        decreases n - i,
    {
        proof {
            lemma2_to64();  // ◀ W1
            lemma_pow2_adds(4 * i as nat, 4);  // ◀ W1
            lemma_pow2_strictly_increases(4 * i as nat + 4, 64);  // ◀ W1
        }
        v = v * 16 + (s[i] % 16) as u64;
        i = i + 1;
    }
    v
}

} // verus!
