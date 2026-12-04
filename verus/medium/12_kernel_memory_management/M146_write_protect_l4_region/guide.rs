/* Guide for M146 (Write-protect 512 GiB with one bit).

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
  - From a terminal: `tools/check-file verus/medium/12_kernel_memory_management/M146_write_protect_l4_region/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M146` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (M145's toy two-level table of
16-entry tables for 16-bit addresses, with one permission bit).
Assumed: M145 (bit_vector bridges, exact `u64 as usize` reads, the AND of permissions over the
levels), `&mut Vec` parameters with old(v) and final(v), and `assert forall … implies … by { }`.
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
// words.
pub open spec fn tables_ok(mem: Seq<u64>, root: nat) -> bool {
    &&& mem.len() <= 0x100_0000_0000
    &&& (root + 1) * 16 <= mem.len()
    &&& forall|i: nat| i < 16 && valid(#[trigger] slot(mem, root, i)) ==> (frame16(slot(mem, root, i)) + 1) * 16 <= mem.len()
}

// ==== Part R ==================================================================================

// R1 · `e & !2` clears bit 1 and keeps every other bit, and a bit_vector assert that lists the
// fields changes the CONTEXT: afterwards the ordinary solver knows, for each mask m, that
// (e & !2) & m is e & m (or 0 for the cleared bit), so every spec fn built from `e & m` gives
// the same answer on the new word. Without it `&` means nothing to the solver (M145 R1), and not
// even "bit 0 is unchanged" is known.
fn r1_clear(e: u64) -> (d: u64)
    ensures
        valid(d) == valid(e),
        frame16(d) == frame16(e),
        !writable(d),
{
    // ? assert(e & !2u64 & 1u64 == e & 1u64);
    assert(e & !2u64 & 1u64 == e & 1u64 && e & !2u64 & 2u64 == 0u64 && e & !2u64 & 0xff_ff00u64 == e & 0xff_ff00u64) by (bit_vector);  // ◀ R1
    e & !2
}

// R2 · after a one-word write `mem.set(k, x)`, the frame step
// `assert forall|g: nat, i: nat| i < 16 && !(g == f && i == j) implies #[trigger] slot(mem@, g, i) == slot(old(mem)@, g, i) by {}`
// changes the CONTEXT. A quantified goal such as tables_ok(final(mem)@, root) talks about the
// terms slot(new mem, g, i), while the quantified fact tables_ok(old(mem)@, root) fires only on
// slot(old mem, g, i), a term that nothing mentions. The frame step links the two: for every
// slot it names (its trigger is the new term), it says the slot still holds its old word. The
// bound i < 16 matters: without it g*16 + i can hit the written word from another table.
fn r2_frame(mem: &mut Vec<u64>, root: u64, f: u64, j: u64, x: u64)
    requires
        tables_ok(old(mem)@, root as nat),
        (f + 1) * 16 <= old(mem)@.len(),
        f != root,
        j < 16,
    ensures
        tables_ok(final(mem)@, root as nat),
{
    mem.set((f * 16 + j) as usize, x);
    // ? assert(slot(mem@, f as nat, j as nat) == x);
    // ? assert forall|g: nat, i: nat| !(g == f && i == j) implies #[trigger] slot(mem@, g, i) == slot(old(mem)@, g, i) by {}
    assert forall|g: nat, i: nat| i < 16 && !(g == f && i == j) implies #[trigger] slot(mem@, g, i) == slot(old(mem)@, g, i) by {}  // ◀ R2
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 (+ M145's index bridge and exact read): unmap one toy page by clearing the valid bit of
// its leaf entry, keeping the frame bits (as Linux keeps swap information in a non-present
// entry). The leaf table f is not the root, so the write lies outside the table tables_ok
// quantifies over, and R2's frame step is enough as it stands. The bit fact says only what the
// lookup reads: bit 0 is now 0.
fn w1_unmap(mem: &mut Vec<u64>, root: u64, f: u64, a: u64)
    requires
        tables_ok(old(mem)@, root as nat),
        a < 0x1_0000,
        valid(slot(old(mem)@, root as nat, (a as nat / 4096) % 16)),
        frame16(slot(old(mem)@, root as nat, (a as nat / 4096) % 16)) == f,
        f != root,
    ensures
        tables_ok(final(mem)@, root as nat),
        look(final(mem)@, root as nat, a as nat) is None,
{
    let j = (a >> 8) & 0xf;
    assert((a >> 8u64) & 0xfu64 == (a / 0x100u64) % 16u64) by (bit_vector);  // ◀ W1
    let k = f * 16 + j;
    assert(k < mem.len());  // M145 R3 (a plain line, not a step: see the cheatsheet)
    let l = mem[k as usize];
    mem.set(k as usize, l & !1);
    assert(l & !1u64 & 1u64 == 0u64) by (bit_vector);  // ◀ W1
    assert forall|g: nat, i: nat| i < 16 && !(g == f && i == j) implies #[trigger] slot(mem@, g, i) == slot(old(mem)@, g, i) by {}  // ◀ W1
    // ? assert(slot(mem@, root as nat, (a as nat / 4096) % 16) == slot(old(mem)@, root as nat, (a as nat / 4096) % 16));
}

} // verus!
