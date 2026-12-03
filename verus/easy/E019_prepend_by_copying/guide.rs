/* Guide for E019 (Prepend by copying).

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
  - From a terminal: `tools/check-file verus/easy/E019_prepend_by_copying/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E019` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entries combined, on an object that is not the exercise's (a framed tail of a buffer).
Assumed: Verus basics (fn, requires/ensures, Vec and v@, Vec::new and push, for loops with
invariants).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// Byte buffers: Vec<u8> values and their views, Seq<u8>. No spec fns are needed: Seq has
// literals seq![…], concatenation + and slices subrange(lo, hi) built in.

// ==== Part R ==================================================================================

// R1 · `seq![a, b]`, `s + t` and `w.push(x)` change the CONTEXT. seq![a, b] is a Seq value (spec
// only) with the listed elements; s + t is s followed by t; s.push(x) is s with x appended. After
// the exec call `w.push(x);` the verifier knows w@ == old(w)@.push(x). Two Seqs are equal when
// they have the same length and the same elements, and `==` on Seqs in an ensures, invariant or
// assert is checked that way (element by element) automatically.
fn r1_build() -> (w: Vec<u8>)
    ensures
        w@ == seq![7u8] + seq![1u8, 2u8],
{
    let mut w: Vec<u8> = Vec::new();
    w.push(7);
    w.push(1);
    // ? assert(w@ == seq![7u8, 1u8]);
    // ? assert(w@ == seq![1u8] + seq![7u8]);
    w.push(2);  // ◀ R1
    // ? assert(w@ == seq![7u8].push(1u8).push(2u8));
    w
}

// R2 · `s.subrange(lo, hi)` in a loop invariant changes the GOAL LIST. subrange(lo, hi) is the part
// s[lo], …, s[hi - 1] (hi excluded, length hi - lo); its bounds are int, so a usize i is written
// `i as int`. A loop that copies elements one by one keeps the invariant "w holds the part copied
// so far", w@ == v@.subrange(start, i): it holds at i = start (an empty part), push keeps it, and at
// the end i is the last index + 1, so the part is the whole range asked for.
fn r2_copy_tail(v: &Vec<u8>, k: usize) -> (w: Vec<u8>)
    requires
        k <= v.len(),
    ensures
        w@ == v@.subrange(k as int, v.len() as int),
{
    let mut w: Vec<u8> = Vec::new();
    for i in k..v.len()
        invariant
            w@ == v@.subrange(k as int, i as int),  // ◀ R2
            // ? w@ == v@.subrange(0, i as int),
    {
        // ? assert(w.len() == i - k);
        w.push(v[i]);
    }
    w
}

// ==== Part W ==================================================================================

// W1 · R1 then R2: a fixed two-byte header, then a copy of the tail v[k..]. The header is pushed
// before the loop, so at i = k the Vec already holds two bytes: the invariant must put them in
// front of the partial copy, header + v@.subrange(k, i). At the end i == v.len() and the
// invariant is the postcondition.
fn w1_framed_tail(v: &Vec<u8>, k: usize) -> (w: Vec<u8>)
    requires
        k <= v.len(),
    ensures
        w@ == seq![0xAAu8, 0x55u8] + v@.subrange(k as int, v.len() as int),
{
    let mut w: Vec<u8> = Vec::new();
    w.push(0xAA);
    w.push(0x55);
    for i in k..v.len()
        invariant
            w@ == seq![0xAAu8, 0x55u8] + v@.subrange(k as int, i as int),  // ◀ W1
            // ? w@ == v@.subrange(k as int, i as int),
    {
        w.push(v[i]);
    }
    // ? assert(w.len() == v.len() - k + 2);
    w
}

} // verus!
