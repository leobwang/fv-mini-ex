/* Guide for M167 (Internet checksum of a buffer).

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
  - From a terminal: `tools/check-file verus/medium/14_packet_processing_and_networking/M167_rfc1071_checksum/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M167` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a byte-at-a-time sum mod 1000:
no byte pairs, no words, no end-around carry).
Assumed: Verus basics (fn, requires/ensures, while loops with invariants, u8/u32/usize, slices
and b@, spec fn, proof fn).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// pair_at(s, j) = the two bytes of pair j added: s[2j] + s[2j + 1]. When s has odd length, the last
// pair has no second byte, and it counts as 0.
pub open spec fn pair_at(s: Seq<u8>, j: int) -> int {
    s[2 * j] + if 2 * j + 1 < s.len() { s[2 * j + 1] as int } else { 0 }
}

// mod_add(a, x) = (a + x) mod 1000 for 0 <= a, x < 1000: one subtraction is enough.
pub open spec fn mod_add(a: int, x: int) -> int {
    if a + x >= 1000 { a + x - 1000 } else { a + x }
}

// msum(s, j) = mod_add folded over pairs 0 .. j-1, starting from 0. It recurses on the PAIR COUNT j
// (pair j - 1 is the last one added), not on a byte position.
pub open spec fn msum(s: Seq<u8>, j: int) -> int
    decreases j,
{
    if j <= 0 { 0 } else { mod_add(msum(s, j - 1), pair_at(s, j - 1)) }
}

// bsum(s, i) = mod_add folded over the single BYTES 0 .. i-1, starting from 0 (used in Part W).
pub open spec fn bsum(s: Seq<u8>, i: int) -> int
    decreases i,
{
    if i <= 0 { 0 } else { mod_add(bsum(s, i - 1), s[i - 1] as int) }
}

// ==== Part R ==================================================================================

// R1 · a `while` loop that steps i by 2 over n bytes changes the GOAL LIST: when n is odd the last
// pass starts at i == n - 1 and ends at i == n + 1, past the end. The invariants `i % 2 == 0` and
// `i <= n + 1` make "after the loop" precise: i == n when n is even, i == n + 1 when n is odd, so
// i / 2 == (n + 1) / 2 either way. The measure is `n + 1 - i`: `n - i` would be -1 after that pass.
fn r1_pair_count(n: usize) -> (k: usize)
    requires
        n <= 1000,
    ensures
        k == (n + 1) / 2,
{
    let mut i: usize = 0;
    let mut k: usize = 0;
    while i < n
        invariant
            n <= 1000,
            k == i / 2,
            i % 2 == 0,  // ◀ R1
            i <= n + 1,  // ◀ R1
        decreases n + 1 - i,
    {
        i = i + 2;
        k = k + 1;
    }
    // ? assert(i == n);
    // ? assert(i == n || i == n + 1);
    k
}

// R2 · reading the pair b[i], b[i + 1] adds two GOALS, i < b.len() and i + 1 < b.len(). The loop
// guard i < n gives the first only if the loop knows n == b.len(): facts from before the loop are
// not known inside it (loop isolation), so restate it in the invariant. The second does not hold
// for an odd last byte, so guard that read: `if i + 1 < n { b[i + 1] } else { 0 }`.
fn r2_pair_max(b: &[u8]) -> (m: u8)
    requires
        b.len() <= 1000,
{
    let n = b.len();
    let mut m: u8 = 0;
    let mut i: usize = 0;
    while i < n
        invariant
            n == b.len(),  // ◀ R2
            n <= 1000,
        decreases n + 1 - i,
    {
        let hi = b[i];
        // ? let bad = b[i + 1];
        let lo = if i + 1 < n { b[i + 1] } else { 0 };
        if hi > m {
            m = hi;
        }
        if lo > m {
            m = lo;
        }
        i = i + 2;
    }
    m
}

// R3 · one pass of a fold over pairs, written as a function: its `requires` are the loop invariant
// at i and its `ensures` the invariant at i + 2. Two facts beyond `acc == msum(b@, i / 2)` change
// the CONTEXT here. `i % 2 == 0`: pair i / 2 starts at byte 2 * (i / 2), which is b[i] only when i
// is even. `acc < 1000`: the verifier unfolds msum one level only, so it never learns msum's range
// (that takes an induction); without the bound, `acc + pair` may overflow and the one subtraction
// is not known to land below 1000.
fn r3_one_pair(b: &[u8], i: usize, acc: u32) -> (r: u32)
    requires
        i < b.len(),
        i % 2 == 0,  // ◀ R3
        acc < 1000,  // ◀ R3
        acc == msum(b@, i as int / 2),
    ensures
        r == msum(b@, i as int / 2 + 1),
{
    let lo: u32 = if i + 1 < b.len() { b[i + 1] as u32 } else { 0 };
    let s = acc + (b[i] as u32 + lo);
    if s >= 1000 {
        s - 1000
    } else {
        s
    }
}

// R4 · exec `!a` (bitwise not) has no arithmetic meaning outside `by (bit_vector)`. The assert
// `assert(!a == 0xFFu8 - a) by (bit_vector);` adds that meaning to the CONTEXT (for u16 write
// 0xFFFFu16). The narrowing cast `x as u8` is exact here, because x <= 0xFF is known.
fn r4_complement(x: u32) -> (r: u8)
    requires
        x <= 0xFF,
    ensures
        r == 0xFF - x,
{
    let a = x as u8;
    // ? assert(a == x);
    // ? assert(!a == 0xFFu8 - a);
    assert(!a == 0xFFu8 - a) by (bit_vector);  // ◀ R4
    !a
}

// ==== Part W ==================================================================================

// W1 · R2 + R3: bsum over all the bytes of b, ONE byte per pass (no pairs, so no odd tail).
//   invariants: n == b.len() restated (R2); i <= n, so the loop exits at i == n; acc is the fold of
//   the bytes before i, with its range on its own line (R3).
fn w1_bsum(b: &[u8]) -> (r: u32)
    ensures
        r == bsum(b@, b.len() as int),
{
    let n = b.len();
    let mut acc: u32 = 0;
    let mut i: usize = 0;
    while i < n
        invariant
            n == b.len(),  // ◀ W1
            i <= n,  // ◀ W1
            acc < 1000,  // ◀ W1
            acc == bsum(b@, i as int),  // ◀ W1
        decreases n - i,
    {
        let s = acc + b[i] as u32;
        acc = if s >= 1000 { s - 1000 } else { s };
        i = i + 1;
    }
    acc
}

} // verus!
