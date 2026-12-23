/* Guide for M163 (Bloom filter has no false negatives).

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
  - From a terminal: `tools/check-file verus/medium/13_storage_engines/M163_bloom_filter_no_false_negatives/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M163` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a page-usage map of 32-bit
words, no Bloom filter).
Assumed: Verus basics (fn, requires/ensures, u32/u64/usize, Vec and v@, v.set, spec fn, proof fn,
forall, &mut parameters with old/final), and Ghost struct fields as in E114.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A file of 96 pages keeps a page-usage map m: 3 words of 32 bits each. Page p is bit p % 32 of
// word p / 32, and the bit is 1 when the page is in use. Bit 0 is the least significant bit.
spec fn used(m: Seq<u32>, p: u32) -> bool {
    (m[(p / 32) as int] >> (p % 32)) & 1 == 1
}

// A volume: the usage map, and the ghost set of file ids registered so far (proof-only state).
struct Volume {
    map: Vec<u32>,
    files: Ghost<Set<u32>>,
}

// Page p holds the header of some file in files: file f keeps its header on page f % 96.
spec fn on_page(files: Set<u32>, p: u32) -> bool {
    exists|f: u32| #[trigger] files.contains(f) && p == f % 96
}

// ==== Part R ==================================================================================

// R1 · `assert(F) by (bit_vector) requires A;` changes the CONTEXT: the ordinary solver knows
// nothing about `<<`, `>>`, `&`, `|` (they are uninterpreted there), so F is unknown. The
// bit-vector solver proves F at the fixed width, from A alone: it sees neither the function's
// `requires` nor earlier facts. A shift by 32 or more gives 0 there, so F may need a bound in A.
proof fn r1_mask_bit(b: u32)
    requires
        b < 32,
    ensures
        ((1u32 << b) >> b) & 1 == 1,
{
    // ? assert(((1u32 << b) >> b) & 1 == 1);
    // ? assert(((1u32 << b) >> b) & 1 == 1) by (bit_vector);
    assert(((1u32 << b) >> b) & 1 == 1) by (bit_vector) requires b < 32;  // ◀ R1
}

// R2 · a bit-vector assert of a `forall` changes the CONTEXT: afterwards the forall is known, and
// like any forall it is used at the terms that match its trigger, here `0u32 >> j`. Unfolding
// used(m@, p) on a zero word writes exactly such a term, `0 >> (p % 32)`, so "no page is in use"
// follows with no further step. `vec![0u32; 3]` gives 3 words, each known to be 0.
fn r2_blank() -> (m: Vec<u32>)
    ensures
        m.len() == 3,
        forall|p: u32| p < 96 ==> !used(m@, p),
{
    let m = vec![0u32; 3];
    // ? assert(!used(m@, 40));
    assert(forall|j: u32| (0u32 >> j) & 1 != 1) by (bit_vector);  // ◀ R2
    m
}

// R3 · the word/bit split changes the CONTEXT: p / 32 picks the word and p % 32 the bit inside
// it. The verifier does division and remainder by a literal as linear arithmetic, so from the
// bound p < 96 (the step: it must be known, here in `requires`) it gets p / 32 < 3 (the read is in
// bounds) with no proof step, and two positions with the same word and the same bit are equal. Code that reads a bit with the spec fn's own formula
// returns exactly the spec value; a different formula (a mask test) needs a bit-vector step.
fn r3_is_used(m: &Vec<u32>, p: u32, q: u32) -> (b: bool)
    requires
        m.len() == 3,
        p < 96,  // ◀ R3
    ensures
        b == used(m@, p),
{
    // ? assert(q / 32 == p / 32 && q % 32 == p % 32 ==> q == p);
    // ? return m[(p / 32) as usize] & (1u32 << (p % 32)) != 0;
    (m[(p / 32) as usize] >> (p % 32)) & 1 == 1
}

// R4 · a call `f(&mut v.map, …)` changes the CONTEXT: afterwards the caller knows about v.map only
// what f's `ensures` say about final(m), not even its length. A helper called twice must ensure
// what its own `requires` needs (here the length), or the second call fails.
fn claim_word(m: &mut Vec<u32>, w: usize)
    requires
        old(m).len() == 3,
        w < 3,
    ensures
        final(m).len() == 3,  // ◀ R4
        final(m)[w as int] == 0xFFFF_FFFF,
{
    m.set(w, 0xFFFF_FFFF);
}

fn r4_two_words(v: &mut Volume)
    requires
        old(v).map.len() == 3,
{
    claim_word(&mut v.map, 0);
    claim_word(&mut v.map, 1);
}

// R5 · `proof { v.files@ = v.files@.insert(f); }` changes the CONTEXT: afterwards v.files@ is the
// new set, and the exec fields are untouched. Writing through `@` (the spec value inside the
// Ghost) needs a proof block; exec code may instead store a whole new wrapper,
// `v.files = Ghost(v.files@.insert(f));`, with the same effect (the second probe; its `return`
// skips the R5 line).
fn r5_register(v: &mut Volume, f: u32)
    ensures
        final(v).files@ == old(v).files@.insert(f),
        final(v).map@ == old(v).map@,
{
    // ? v.files@ = v.files@.insert(f);
    // ? v.files = Ghost(v.files@.insert(f)); return;
    proof { v.files@ = v.files@.insert(f); }  // ◀ R5
}

// R6 · `assert forall|p| R(p) implies Q(p) by { … }` changes the CONTEXT: inside the block p is a
// fixed, named value with R(p) known, so a step can mention p, for example a bit-vector fact at
// the shift c = p % 32. After the block, forall p. R(p) ==> Q(p) is known. The bit-vector solver
// never sees used( ) itself (it cannot read a Seq): the block's ordinary solver unfolds used and
// links it to the bit fact.
proof fn r6_full(m: Seq<u32>)
    requires
        m.len() == 3,
        forall|w: int| 0 <= w < 3 ==> m[w] == 0xFFFF_FFFF,
    ensures
        forall|p: u32| p < 96 ==> used(m, p),
{
    assert forall|p: u32| p < 96 implies used(m, p) by {
        let c = p % 32;
        // ? assert(used(m, p));
        assert((0xFFFF_FFFFu32 >> c) & 1 == 1) by (bit_vector) requires c < 32;  // ◀ R6
    }
}

// R7 · writing a trigger term, `assert(on_page(files, h));`, changes the CONTEXT: a `forall` marked
// `#[trigger] on_page(files, q)` is used only at terms of that form. Knowing used(m, h), the
// forall's hypothesis, is not enough: the term must appear. The assert writes it, so the forall
// fires at h and proves it. Then on_page unfolds to its `exists`.
proof fn r7_header(m: Seq<u32>, files: Set<u32>, h: u32)
    requires
        h < 96,
        used(m, h),
        forall|q: u32| q < 96 && used(m, q) ==> #[trigger] on_page(files, q),
    ensures
        exists|f: u32| #[trigger] files.contains(f) && h == f % 96,
{
    // ? assert(used(m, h));
    assert(on_page(files, h));  // ◀ R7
}

// R8 · `let g = choose|g| P(g);` and a witness change the CONTEXT: when `exists|g| P(g)` is known,
// g is a named value with P(g). An `exists` about another set is proved by a witness: write its
// trigger term for g, `files.insert(f).contains(g)`. The verifier does not try g by itself,
// because so far only `files.contains(g)` was written.
proof fn r8_still_on_page(files: Set<u32>, f: u32, p: u32)
    requires
        on_page(files, p),
    ensures
        on_page(files.insert(f), p),
{
    // ? assert(on_page(files.insert(f), p));
    let g = choose|g: u32| #[trigger] files.contains(g) && p == g % 96;
    // ? assert(p == g % 96);
    assert(files.insert(f).contains(g));  // ◀ R8
}

// ==== Part W ==================================================================================

// W1 · R3 + R4 + R6 + R1: free page p, and say exactly what changed (a frame clause: every other
// page keeps its state).
//   body: word w = p / 32 and bit b = p % 32 (R3); clear the bit with `x & !(1u32 << b)`;
//   ensures: the length (R4) and the exact effect on every page q;
//   proof: assert forall over q (R6), one bit-vector fact about the new word at c = q % 32 (R1).
//   Clearing needs no bound in `requires`: a mask shifted out of range is 0 and clears nothing.
fn w1_free(m: &mut Vec<u32>, p: u32)
    requires
        old(m).len() == 3,
        p < 96,
    ensures
        final(m).len() == 3,
        forall|q: u32| q < 96 ==> used(final(m)@, q) == (used(old(m)@, q) && q != p),
{
    let w = (p / 32) as usize;
    let b = p % 32;
    let x = m[w];
    m.set(w, x & !(1u32 << b));
    assert forall|q: u32| q < 96 implies used(m@, q) == (used(old(m)@, q) && q != p) by {
        let c = q % 32;
        // ? assert(used(m@, q) == (used(old(m)@, q) && q != p)) by (bit_vector);
        assert(((x & !(1u32 << b)) >> c) & 1 == 1 <==> ((x >> c) & 1 == 1 && c != b)) by (bit_vector);  // ◀ W1
    }
}

} // verus!
