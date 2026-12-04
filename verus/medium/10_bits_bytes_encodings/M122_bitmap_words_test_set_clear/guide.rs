/* Guide for M122 (Bitmap over words).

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
  - From a terminal: `tools/check-file verus/medium/10_bits_bytes_encodings/M122_bitmap_words_test_set_clear/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M122` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (32-bit words; a flag read with
a mask test, and a flag toggled instead of set or cleared).
Assumed: Verus basics (fn, requires/ensures, assert, spec fn, Vec and v@, &mut with old/final),
u32/u64, that spec arithmetic is on int, and `assert(F) by (bit_vector) requires A;` with a
forall over the bit index (E107, M121).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// bit32(x, i) is bit i of the 32-bit word x, where bit 0 is the least significant bit. The
// exercise's `bit` is the same definition on u64.
pub open spec fn bit32(x: u32, i: u32) -> bool {
    (x >> i) & 1 == 1
}

// flags(v) is a flag table packed into 32-bit words: flag n is bit n % 32 of word v[n / 32].
pub open spec fn flags(v: Seq<u32>) -> Seq<bool> {
    Seq::new((v.len() * 32) as nat, |n: int| bit32(v[n / 32], (n % 32) as u32))
}

// ==== Part R ==================================================================================

// R1 · `n / 32` and `n % 32` (by a literal) change the CONTEXT: the verifier knows
// n == 32 * (n / 32) + n % 32 and 0 <= n % 32 < 32. So n < v.len() * 32 gives n / 32 < v.len(),
// the GOAL that the read v[n / 32] adds, with no proof.
fn r1_word_of(v: &Vec<u32>, n: usize) -> u32
    requires
        n < v.len() * 32,  // ◀ R1
{
    // ? assert(n == 32 * (n / 32) + n % 32);
    // ? assert(n / 32 < v.len());
    v[n / 32]
}

// R2 · the offset `(n % 32) as u32` changes the GOAL LIST: an exec shift by it has the goal
// k < 32, and `% 32` by a literal gives exactly that. A narrowing cast keeps a value that fits,
// so k == n % 32 is known too. A shift by `n as u32` has no such bound.
fn r2_offset(x: u32, n: usize) -> (r: u32)
    ensures
        r == x >> ((n % 32) as u32),
{
    let mut k: u32 = n as u32;
    // ? assert(k < 32);
    k = (n % 32) as u32;  // ◀ R2
    // ? assert(k == n % 32);
    x >> k
}

// R3 · the spelling of a bit test changes the GOAL. Spelled exactly as bit32's body,
// (x >> k) & 1 == 1, the goal `r == bit32(x, k)` unfolds to the very term the code computed and
// holds with no proof. Any other spelling, such as the mask test x & (1 << k) != 0 (in Rust `&`
// binds tighter than `!=`), is a different term to the ordinary solver: it needs a bit_vector
// assert whose requires restate the `let`. k < 32 is not needed there: for k >= 32 both sides
// are false in the bit-vector solver.
fn r3_mask_test(x: u32, k: u32) -> (r: bool)
    requires
        k < 32,
    ensures
        r == bit32(x, k),
{
    // ? let same = (x >> k) & 1 == 1; assert(same == bit32(x, k));
    let r = x & (1u32 << k) != 0;
    // ? assert(r == bit32(x, k));
    // ? assert(r == bit32(x, k)) by (bit_vector);
    assert(r == bit32(x, k)) by (bit_vector) requires r == (x & (1u32 << k) != 0);  // ◀ R3
    r
}

// R4 · one bit_vector assert about a changed word changes the CONTEXT: it states the changed
// bit and, under a forall, every other bit. Afterwards the ordinary solver knows both. Here the
// change is a toggle, x ^ (1 << k). The requires must restate the `let` and k < 32: for k >= 32
// the bit-vector value of 1u32 << k is 0, and then bit k does not change.
fn r4_toggle_word(x: u32, k: u32) -> (y: u32)
    requires
        k < 32,
    ensures
        bit32(y, k) != bit32(x, k),
        forall|j: u32| j < 32 && j != k ==> bit32(y, j) == bit32(x, j),
{
    let y = x ^ (1u32 << k);
    // ? assert(bit32(y, k) != bit32(x, k));
    assert(bit32(y, k) != bit32(x, k) && forall|j: u32| j < 32 && j != k ==> bit32(y, j) == bit32(x, j)) by (bit_vector)
        requires
            y == x ^ (1u32 << k),  // ◀ R4
            k < 32,  // ◀ R4
            ;
    y
}

// R5 · `v.set(k, x)` changes the CONTEXT: afterwards v@ is the old v@ with entry k replaced by x,
// the same length, every other entry unchanged. A view built with Seq::new then has the same
// entries as before in every other word, with no proof. An `==` between two views in an ensures
// is proved entry by entry, like `=~=`.
fn r5_put_word(v: &mut Vec<u32>, k: usize, x: u32)
    requires
        k < old(v).len(),
    ensures
        final(v).len() == old(v).len(),
        forall|n: int| 0 <= n < old(v).len() * 32 && n / 32 != k ==> flags(final(v)@)[n] == flags(old(v)@)[n],
        forall|n: int| 0 <= n < old(v).len() * 32 && n / 32 == k ==> flags(final(v)@)[n] == bit32(x, (n % 32) as u32),
{
    v.set(k, x);  // ◀ R5
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3: read flag n of a packed flag table with a mask test. The bit_vector assert
// ties the mask test to bit32 (R3); the ensures, about the view, then follows from the
// definition of flags with n split into word and offset (R1, R2).
fn w1_read_flag(v: &Vec<u32>, n: usize) -> (r: bool)
    requires
        n < v.len() * 32,
    ensures
        r == flags(v@)[n as int],
{
    let k = (n % 32) as u32;
    let x = v[n / 32];
    let r = x & (1u32 << k) != 0;
    assert(r == bit32(x, k)) by (bit_vector) requires r == (x & (1u32 << k) != 0);  // ◀ W1
    r
}

// W2 · R1 + R2 + R4 + R5: toggle flag n of a packed flag table. Change one word (R4), write it
// back (R5); the view equality in the ensures follows entry by entry.
fn w2_toggle_flag(v: &mut Vec<u32>, n: usize)
    requires
        n < old(v).len() * 32,
    ensures
        final(v).len() == old(v).len(),
        flags(final(v)@) == flags(old(v)@).update(n as int, !flags(old(v)@)[n as int]),
{
    let wi = n / 32;
    let k = (n % 32) as u32;
    let x = v[wi];
    let y = x ^ (1u32 << k);
    // ? assert(bit32(y, k) != bit32(x, k)) by (bit_vector) requires y == x ^ (1u32 << k), k < 32;
    assert(bit32(y, k) != bit32(x, k) && forall|j: u32| j < 32 && j != k ==> bit32(y, j) == bit32(x, j)) by (bit_vector) requires y == x ^ (1u32 << k), k < 32;  // ◀ W2
    v.set(wi, y);
}

} // verus!
