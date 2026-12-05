/* Guide for M205 (HBM address map with XOR channel hashing).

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
    Two probes in r4 are rejected before verification ("unsupported for bit-vector"): the whole
    run stops there, so comment them out again before trying anything else.
  - From a terminal: `tools/check-file verus/medium/17_memory_hierarchy/M205_hbm_xor_channel_map/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M205` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects (an RGB565 pixel,
not a DRAM address).
Assumed: Verus basics (fn, proof fn, requires/ensures, assert, proof { } blocks in exec code),
u32/u64, structs with pub fields, `>>`, `<<`, `&`, `|`, `^`. E129 (Same cache line by XOR) met
by (bit_vector) and its blindness to `let`.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// An RGB565 pixel packs a colour into the low 16 bits of a u32: blue in bits [0,5), green in
// bits [5,11), red in bits [11,16). unpack cuts a pixel into its three fields, pack puts them
// back, and fits says each field is below 2^width.
pub struct Rgb {
    pub r: u32,
    pub g: u32,
    pub b: u32,
}

pub open spec fn unpack(p: u32) -> Rgb {
    Rgb { r: (p >> 11u32) & 31, g: (p >> 5u32) & 63, b: p & 31 }
}

pub open spec fn pack(c: Rgb) -> u32 {
    (c.r << 11u32) | (c.g << 5u32) | c.b
}

pub open spec fn fits(c: Rgb) -> bool {
    c.r < 32 && c.g < 64 && c.b < 32
}

// ==== Part R ==================================================================================

// R1 · `assert(F) by (bit_vector);` in a proof block changes the CONTEXT, and `ensures c == S` on
// a struct result is a GOAL checked field by field. The ordinary solver knows nothing about `>>`
// and `&`, so a field computed differently from S (here r, through q) needs a bit-vector fact.
// The bit-vector solver sees only its own formula: write q out as p >> 5, never the name q.
fn r1_unpack(p: u32) -> (c: Rgb)
    ensures
        c == unpack(p),
{
    let q = p >> 5;
    proof {
        // ? assert((q >> 6) & 31 == (p >> 11) & 31) by (bit_vector);
        assert(((p >> 5) >> 6) & 31 == (p >> 11) & 31) by (bit_vector);  // ◀ R1
    }
    Rgb { r: (q >> 6) & 31, g: q & 63, b: p & 31 }
}

// R2 · inside `by (bit_vector)`, a struct-valued spec fn is unfolded: unpack(p) builds an Rgb and
// fits takes its fields apart again, all inside one formula, and the solver follows that through.
// The ordinary solver unfolds the same fns but cannot do the bit arithmetic.
proof fn r2_fits(p: u32)
    ensures
        fits(unpack(p)),
{
    // ? assert(fits(unpack(p)));
    assert(fits(unpack(p))) by (bit_vector);  // ◀ R2
}

// R3 · `by (bit_vector) requires A` changes the GOAL: F is proved from A alone, never from the
// fn's requires. A fact that is false for some u32 (here: pack drops bits 16 and up) needs its
// bound restated in A.
proof fn r3_restate(p: u32)
    requires
        p < 0x1_0000,
    ensures
        pack(unpack(p)) == p,
{
    // ? assert(pack(unpack(p)) == p) by (bit_vector);
    assert(pack(unpack(p)) == p) by (bit_vector) requires p < 0x1_0000;  // ◀ R3
}

// R4 · unpacking a struct variable into locals. The bit-vector solver rejects c.r (a field of a
// struct variable) and == between two structs; both are errors before verification. Copy the
// fields into u32 locals, build the struct from them INSIDE the formula, and compare field by
// field. The ordinary solver then knows r == c.r, …, and compares the structs field by field.
proof fn r4_unpack_fields(c: Rgb)
    requires
        fits(c),
    ensures
        unpack(pack(c)) == c,
{
    // ? assert(unpack(pack(c)).r == c.r) by (bit_vector);
    let (r, g, b) = (c.r, c.g, c.b);
    // ? assert(unpack(pack(Rgb { r, g, b })) == Rgb { r, g, b }) by (bit_vector) requires r < 32, g < 64, b < 32;
    assert({ let d = unpack(pack(Rgb { r, g, b })); d.r == r && d.g == g && d.b == b }) by (bit_vector) requires r < 32, g < 64, b < 32;  // ◀ R4
}

// R5 · a sum cast back to the machine type, `(p + k * 2048) as u32`, is accepted by the
// bit-vector solver, which works modulo 2^32 like the cast. Adding k * 2^11 changes only the red
// field: different k < 32 give different red values, and green stays the same for every k.
// A conclusion `x != y` needs its distinctness premise in requires like any other fact (R3).
proof fn r5_stride(p: u32, k1: u32, k2: u32)
    requires
        k1 < 32,
        k2 < 32,
        k1 != k2,
    ensures
        unpack((p + k1 * 2048) as u32).r != unpack((p + k2 * 2048) as u32).r,
{
    // ? assert(unpack((p + k1 * 2048) as u32).r != unpack((p + k2 * 2048) as u32).r) by (bit_vector) requires k1 < 32, k2 < 32;
    // ? assert(unpack((p + k1 * 2048) as u32).g != unpack((p + k2 * 2048) as u32).g) by (bit_vector) requires k1 < 32, k2 < 32, k1 != k2;
    assert(unpack((p + k1 * 2048) as u32).r != unpack((p + k2 * 2048) as u32).r) by (bit_vector) requires k1 < 32, k2 < 32, k1 != k2;  // ◀ R5
}

} // verus!
