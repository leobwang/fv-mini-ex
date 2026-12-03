/* Guide for E058 (Fixed-size arrays).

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
  - From a terminal: `tools/check-file verus/easy/E058_fixed_size_arrays/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E058` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no 4-byte numbers).
Assumed: Verus basics (fn, requires/ensures, u8/u16/u64, Vec and v@, widening with `as`), and
E055 (writing s[i] = x through a &mut slice).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// No spec fns: the entries read and write plain arrays `[u64; 4]`, `[u8; 2]` and `[u8; 4]`.

// ==== Part R ==================================================================================

// R1 · reading a fixed-size array `a: [u64; 4]`. Its view `a@` is a `Seq<u64>`, and its length 4
// is part of the type, so `a@.len() == 4` (and `a.len() == 4`) is in the CONTEXT everywhere,
// with no `requires`. `a[i]` reads entry i, whose value is `a@[i]`, and adds a GOAL: `i < 4`
// (index in bounds). A constant index below 4 meets it at once; a variable index needs a fact.
fn r1_read(a: [u64; 4], i: usize) -> (r: u64)
    requires
        i < 4,  // ◀ R1
    ensures
        r == a@[i as int],
{
    // ? assert(a@.len() == 4);
    // ? assert(a.len() == 4);
    // ? let c = a[3];
    // ? let c = a[i + 1];
    a[i]
}

// R2 · `a[i] = x` on a `&mut [u64; 4]` parameter changes the CONTEXT: afterwards a@ is the a@
// from before the line, with entry i replaced by x (`.update(i, x)`). Every other entry is
// unchanged, and the length is still 4 (it is in the type). As with slices (E055), it adds the
// GOAL `i < 4`. In the body `a` is the current value and `old(a)` the value at entry; in
// `ensures`, `final(a)` is the value at exit.
fn r2_write(a: &mut [u64; 4])
    ensures
        final(a)@ == old(a)@.update(1, 7),
{
    // ? assert(a@ == old(a)@);
    a[1] = 7;  // ◀ R2
    // ? assert(a@[1] == 7);
    // ? assert(a@[0] == old(a)@[0]);
}

// ==== Part W ==================================================================================

// W1 · R1 + widening: a weighted sum of the entries of `a: [u8; 2]`. Arithmetic on u8 overflows
// at 256, so widen each entry with `as u16` first. A variable times a literal (`10 * x`) is
// linear: the verifier bounds it by itself (10 * 255 + 255 fits in u16). A shift is not the same:
// `x << 3` has no arithmetic meaning for the verifier, so it cannot bound the sum.
fn w1_weighted(a: [u8; 2]) -> (r: u16)
    ensures
        r == a@[0] + 10 * a@[1],
{
    // ? let bad: u8 = a[0] + a[1];
    let mut r: u16 = a[0] as u16;
    r = r + 10 * (a[1] as u16);  // ◀ W1
    // ? r = a[0] as u16 + ((a[1] as u16) << 3) + ((a[1] as u16) << 1);
    r
}

// W2 · an array literal + R2: `[0u8; 4]` is four zeros, and its view is known entry by entry
// (`[1u8, 2, 3]` lists the entries). A local array declared `let mut` is written like a `&mut`
// one, and returned by value.
fn w2_literal() -> (r: [u8; 4])
    ensures
        r@ == seq![0u8, 0, 0, 9],
{
    let mut r = [0u8; 4];
    // ? assert(r@ == seq![0u8, 0, 0, 0]);
    r[3] = 9;  // ◀ W2
    r
}

} // verus!
