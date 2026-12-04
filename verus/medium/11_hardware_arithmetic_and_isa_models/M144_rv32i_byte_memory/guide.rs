/* Guide for M144 (Little-endian loads and stores with traps).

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
  - From a terminal: `tools/check-file verus/medium/11_hardware_arithmetic_and_isa_models/M144_rv32i_byte_memory/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M144` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (16-bit cells split into two
8-bit parts, and a table read in pairs; no memory, no loads, no sign extension).
Assumed: Verus basics (fn, proof fn, requires/ensures, spec fn, enums, Vec and v@, `&mut`
parameters with old/final), E111's `assert(F) by (bit_vector) requires A;`, and E062's Result.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A table is read in pairs (t[i], t[i + 1]). pair_fault(i) says why i is refused: Odd if i is
// odd, else Range if the pair does not fit in 64 entries; None if i is fine.
pub enum Fault { Odd, Range }

pub open spec fn pair_fault(i: u16) -> Option<Fault> {
    if i % 2 != 0 {
        Some(Fault::Odd)
    } else if i > 62 {
        Some(Fault::Range)
    } else {
        None
    }
}

// part(x, k): the value of bits 8k..8k+7 of the 16-bit cell x, for k = 0 (low) or 1 (high).
pub open spec fn part(x: u16, k: int) -> u16 {
    (x >> (8 * k) as u16) & 0xFF
}

// parts(w): the cells of w as a sequence of part values, two per cell: index i is part i % 2
// of cell i / 2.
pub open spec fn parts(w: Seq<u16>) -> Seq<nat> {
    Seq::new(2 * w.len(), |i: int| part(w[i / 2], i % 2) as nat)
}

// ==== Part R ==================================================================================

// R1 · early returns `if c { return Err(f); }` against an `ensures match fault(i) { Some(f) =>
// r == Err(f), None => r is Ok && … }` change the GOAL LIST: each return proves only the arm for
// the value it returns, under the conditions that led there. The checks must come in the spec's
// order: when i is odd AND out of range, the spec says Odd. A check must not overflow either:
// `i + 2 > 64` is an exec `+` on u16; `i > 62` compares with a constant.
fn r1_pair(t: &Vec<u16>, i: u16) -> (r: Result<(u16, u16), Fault>)
    requires
        t.len() == 64,
    ensures
        match pair_fault(i) {
            Some(f) => r == Err::<(u16, u16), Fault>(f),
            None => r is Ok && r->Ok_0 == (t[i as int], t[i + 1]),
        },
{
    // ? if i > 62 { return Err(Fault::Range); }
    if i % 2 != 0 { return Err(Fault::Odd); }  // ◀ R1
    // ? if i + 2 > 64 { return Err(Fault::Range); }
    if i > 62 { return Err(Fault::Range); }  // ◀ R1
    Ok((t[i as usize], t[(i + 1) as usize]))
}

// R2 · `assert((x >> s) & 0xF < 0x10) by (bit_vector);` changes the CONTEXT: outside bit_vector
// the solver knows nothing about what `&` computes, not even that a masked value is small. The
// bound is a bit-vector fact; afterwards the ordinary solver uses it, here for the overflow goal
// of `n * 0x1000`, and in the same way for a narrowing cast `as u8`, which keeps the value only
// when the value is known to fit (W2).
fn r2_scale(x: u16, s: u16) -> (r: u16)
    requires
        s < 16,
    ensures
        r == ((x >> s) & 0xF) * 0x1000,
{
    let n = (x >> s) & 0xF;
    // ? assert(n < 0x10);
    assert((x >> s) & 0xF < 0x10) by (bit_vector);  // ◀ R2
    n * 0x1000
}

// R3 · `assert(x == part(x, 0) + 0x100 * part(x, 1)) by (bit_vector);` changes the CONTEXT: a
// bit-vector fact may name a spec fn, and the bit-vector solver unfolds its body (shifts and
// masks) by itself. Spec `+` and `*` are int inside bit_vector too, so the sum cannot
// wrap and the fact means what it says outside. Here the view parts(w)[2c + k] unfolds to
// part(x, k) by itself (the second probe), so the one fact about the cell x is all that is left.
proof fn r3_cell(w: Seq<u16>, c: int)
    requires
        0 <= c < w.len(),
    ensures
        w[c] == parts(w)[2 * c] + 0x100 * parts(w)[2 * c + 1],
{
    let x = w[c];
    // ? assert(x == part(x, 0) + 0x100 * part(x, 1));
    // ? assert(parts(w)[2 * c + 1] == part(x, 1));
    assert(x == part(x, 0) + 0x100 * part(x, 1)) by (bit_vector);  // ◀ R3
}

// R4 · a bit-vector fact with shift amounts that are variables changes the CONTEXT once its
// `requires` say which values they take: here s and t pick a part, so each is 0 or 8. The fact
// says what clearing part s does to part t. The function's own `requires` do not reach the
// bit-vector solver (E111): they are restated in the assert's `requires`. Without them the fact
// is false (t = 4 reads half of each part). The literal under `<<` carries its type, 0xFFu16:
// inside bit_vector an untyped 0xFF << s does not compile ("type annotations needed").
proof fn r4_clear(x: u16, s: u16, t: u16)
    requires
        s == 0 || s == 8,
        t == 0 || t == 8,
    ensures
        ((x & !(0xFFu16 << s)) >> t) & 0xFF == if t == s { 0 } else { (x >> t) & 0xFF },
{
    assert(((x & !(0xFFu16 << s)) >> t) & 0xFF == if t == s { 0 } else { (x >> t) & 0xFF }) by (bit_vector)
        requires
            s == 0 || s == 8,  // ◀ R4
            t == 0 || t == 8,  // ◀ R4
    ;
}

// R5 · `assert forall|j: int| 0 <= j < n implies #[trigger] parts(w@)[j] == parts(o).update(p, e)[j]
// by { if j / 2 == p / 2 { … } }` changes the CONTEXT: it proves a view equality index by index.
// After `w.set(i, y)` the view parts(w@) changes in cell i only. For an index j in another cell,
// set's own facts are enough (the probe in the else branch); for j in cell i, a fact about the new
// cell's part j is needed, here r4_clear. Afterwards the `==` of the two views in the ensures
// follows by itself.
fn r5_clear_part(w: &mut Vec<u16>, p: u16)
    requires
        old(w).len() == 32,
        p < 64,
    ensures
        parts(final(w)@) == parts(old(w)@).update(p as int, 0nat),
{
    let i = (p / 2) as usize;
    let s = 8 * (p % 2);
    let x = w[i];
    w.set(i, x & !(0xFFu16 << s));
    proof {
        let ghost o = old(w)@;
        // ? assert(parts(w@) =~= parts(o).update(p as int, 0nat));
        assert forall|j: int| 0 <= j < 64 implies #[trigger] parts(w@)[j] == parts(o).update(p as int, 0nat)[j] by {
            if j / 2 == p / 2 {
                r4_clear(x, s, (8 * (j % 2)) as u16);  // ◀ R5
            } else {
                // ? assert(w@[j / 2] == o[j / 2]);
            }
        }
    }
}

// ==== Part W ==================================================================================

// W1 · R1 with a `&mut` table: the checks come before the write, so on every Err return the
// table is still the old one and `final(t)@ == old(t)@` holds with nothing more. The probe
// writes first: then all three returns fail, the two Err returns and `Ok(())` alike.
fn w1_put(t: &mut Vec<u16>, i: u16, v: u16) -> (r: Result<(), Fault>)
    requires
        old(t).len() == 64,
    ensures
        match pair_fault(i) {
            Some(f) => r == Err::<(), Fault>(f) && final(t)@ == old(t)@,
            None => r is Ok && final(t)@ == old(t)@.update(i as int, v),
        },
{
    // ? t.set(0, v);
    if i % 2 != 0 { return Err(Fault::Odd); }  // ◀ W1
    if i > 62 { return Err(Fault::Range); }  // ◀ W1
    t.set(i as usize, v);
    Ok(())
}

// W2 · R2 for a narrowing cast: read part p of the cells as a u8, by its cell p / 2 and its
// shift 8 * (p % 2). The view's part is a u16 value; the cast `as u8` keeps that value only
// when it is known to fit, and that is the masked value's bound (R2).
fn w2_get(w: &Vec<u16>, p: u16) -> (b: u8)
    requires
        w.len() == 32,
        p < 64,
    ensures
        b == parts(w@)[p as int],
{
    let x = w[(p / 2) as usize];
    let s = 8 * (p % 2);
    assert((x >> s) & 0xFF < 0x100) by (bit_vector);  // ◀ W2
    ((x >> s) & 0xFF) as u8
}

} // verus!
