/* Guide for M145 (Translate a virtual address).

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
  - From a terminal: `tools/check-file verus/medium/12_kernel_memory_management/M145_translate_walk/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M145` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a toy two-level table of
16-entry tables for 16-bit addresses, with one permission bit).
Assumed: Verus basics (fn, requires/ensures, assert, spec fn), u64, Vec and v@, Option, `match`
and `o is None`, that spec arithmetic is on int, and `assert(F) by (bit_vector);` (E029).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A toy two-level table. Physical memory is a flat Seq<u64>; table f holds the 16 words
// f*16 .. f*16+15, and slot(mem, f, i) is its entry i. An entry e is valid when bit 0 is set,
// writable when bit 1 is set, and names the frame in bits 8..23: frame16(e).
pub open spec fn valid(e: u64) -> bool {
    e & 1u64 != 0
}

pub open spec fn writable(e: u64) -> bool {
    e & 2u64 != 0
}

pub open spec fn frame16(e: u64) -> nat {
    ((e & 0xff_ff00u64) >> 8u64) as nat
}

pub open spec fn slot(mem: Seq<u64>, f: nat, i: nat) -> u64 {
    mem[(f * 16 + i) as int]
}

// The lookup of a 16-bit address a: top index a / 4096 % 16, leaf index a / 256 % 16, offset
// a % 256. The writable bit of the result is the AND over both levels.
pub open spec fn look(mem: Seq<u64>, root: nat, a: nat) -> Option<(nat, bool)> {
    let t = slot(mem, root, (a / 4096) % 16);
    if !valid(t) {
        None
    } else {
        let l = slot(mem, frame16(t), (a / 256) % 16);
        if !valid(l) {
            None
        } else {
            Some((frame16(l) * 256 + a % 256, writable(t) && writable(l)))
        }
    }
}

// The root table and every table a valid root entry names lie inside mem, which has at most 2^40
// words (more than a 32-bit usize can count: see R3).
pub open spec fn tables_ok(mem: Seq<u64>, root: nat) -> bool {
    &&& mem.len() <= 0x100_0000_0000
    &&& (root + 1) * 16 <= mem.len()
    &&& forall|i: nat| i < 16 && valid(#[trigger] slot(mem, root, i)) ==> (frame16(slot(mem, root, i)) + 1) * 16 <= mem.len()
}

// ==== Part R ==================================================================================

// R1 · `assert(<shift-and-mask> == <divide-and-mod>) by (bit_vector);` changes the CONTEXT. Exec
// `>>` and `&` mean nothing to the ordinary solver, so it does not know that bits 12..15 of a,
// (a >> 12) & 0xf, are the number (a / 4096) % 16 the spec talks about. The bit-vector solver
// proves the equation on u64; afterwards it is known as an ordinary fact about numbers.
fn r1_index(a: u64) -> (k: u64)
    ensures
        k == (a / 4096) % 16,
{
    // ? assert((a >> 12u64) & 0xfu64 < 16);
    assert((a >> 12u64) & 0xfu64 == (a / 0x1000u64) % 16u64) by (bit_vector);  // ◀ R1
    (a >> 12) & 0xf
}

// R2 · a bit_vector assert of a BOUND on a masked field changes the CONTEXT, and with it the
// overflow GOAL: (e & 0xff_ff00) >> 8 keeps 16 bits, so it is below 2^16 and f * 256 fits in a
// u64. The ordinary solver does not know that bound (R1: `&` and `>>` mean nothing to it).
fn r2_bound(e: u64) -> (pa: u64)
    ensures
        pa == frame16(e) * 256,
{
    let f = (e & 0xff_ff00) >> 8;
    // ? assert(f <= 0xffff_ffff);
    assert(((e & 0xff_ff00u64) >> 8u64) < 0x1_0000u64) by (bit_vector);  // ◀ R2
    f * 256
}

// R3 · `v[k as usize]` with k: u64 changes the CONTEXT only when k is known to fit a usize: then
// the value read is v@[k]. Otherwise `k as usize` is some unknown usize (Verus only notes
// "recommendation not met: value may be out of range"). Verus allows a 32-bit usize, so "fits"
// means k < 2^32, or k below some usize value. A bound on the Seq length v@.len() is a nat and
// does not count; `assert(k < v.len());` compares with the Vec's length, a usize, and does.
// Once v.len() has appeared, later casts of values below it are exact too.
fn r3_read(v: &Vec<u64>, k: u64) -> (e: u64)
    requires
        k < v@.len(),
    ensures
        e == v@[k as int],
{
    // ? assert(k < 0x1_0000_0000);
    assert(k < v.len());  // ◀ R3
    v[k as usize]
}

// R4 · `ensures match r { Some(p) => A, None => B }` with an early `return None;` changes the GOAL
// LIST: each return proves only the arm of the value it returns, knowing the branch it came from.
// Without the early return, an invalid entry would reach `Some(..)` and its arm would fail.
fn r4_lookup(e: u64) -> (r: Option<u64>)
    ensures
        match r {
            Some(f) => valid(e) && f == frame16(e),
            None => !valid(e),
        },
{
    if e & 1 == 0 {
        return None;  // ◀ R4
    }
    Some((e & 0xff_ff00) >> 8)
}

// R5 · a permission bit is the AND over every level visited: a parent entry with the bit clear
// takes it away from everything below. Reading it from the last entry alone is wrong whenever
// the parent's bit is 0. The step ANDs the parent in; it changes the value, so the GOAL holds.
fn r5_and(top: u64, leaf: u64) -> (w: bool)
    ensures
        w == (writable(top) && writable(leaf)),
{
    let mut w = leaf & 2 != 0;
    w = w && top & 2 != 0;  // ◀ R5
    w
}

// ==== Part W ==================================================================================

// W1 · R1 + R3 + R4 + R2 + R5: the toy two-level lookup. For each level: index by shift and mask
// (R1), read with an exact usize cast (R3), return None on an invalid entry (R4). At the leaf:
// bound the frame for the multiplication (R2), bridge the offset (R1), AND the bits (R5). The
// quantified fact in tables_ok fires by itself: its trigger slot(mem@, root, i) appears when the
// verifier unfolds `look` in the ensures, so the second table's bound needs no step.
fn w1_look(mem: &Vec<u64>, root: u64, a: u64) -> (r: Option<(u64, bool)>)
    requires
        tables_ok(mem@, root as nat),
        a < 0x1_0000,
    ensures
        match r {
            Some(p) => look(mem@, root as nat, a as nat) == Some((p.0 as nat, p.1)),
            None => look(mem@, root as nat, a as nat) is None,
        },
{
    let i = (a >> 12) & 0xf;
    assert((a >> 12u64) & 0xfu64 == (a / 0x1000u64) % 16u64) by (bit_vector);  // ◀ W1
    let k = root * 16 + i;
    assert(k < mem.len());  // ◀ W1
    let t = mem[k as usize];
    if t & 1 == 0 {
        return None;
    }
    let f = (t & 0xff_ff00) >> 8;
    // ? assert((f + 1) * 16 <= mem.len());
    let j = (a >> 8) & 0xf;
    assert((a >> 8u64) & 0xfu64 == (a / 0x100u64) % 16u64) by (bit_vector);  // ◀ W1
    let l = mem[(f * 16 + j) as usize];
    if l & 1 == 0 {
        return None;
    }
    let g = (l & 0xff_ff00) >> 8;
    assert(((l & 0xff_ff00u64) >> 8u64) < 0x1_0000u64) by (bit_vector);  // ◀ W1
    assert(a & 0xffu64 == a % 0x100u64) by (bit_vector);  // ◀ W1
    Some((g * 256 + (a & 0xff), t & 2 != 0 && l & 2 != 0))
}

} // verus!
