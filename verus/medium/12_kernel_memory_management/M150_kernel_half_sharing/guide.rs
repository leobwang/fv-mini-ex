/* Guide for M150 (Share the kernel half).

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
  - From a terminal: `tools/check-file verus/medium/12_kernel_memory_management/M150_kernel_half_sharing/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M150` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a toy two-level table of
16-entry tables for 16-bit addresses, with one permission bit).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, loop isolation, u64, Vec and
v@, v.set, spec fn, proof fn, assert forall), `&mut` parameters with old/final, and
`assert(F) by (bit_vector);` (E029).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A toy two-level table (M145's guide). Physical memory is a flat Seq<u64>; table f holds the 16
// words f*16 .. f*16+15, and slot(mem, f, i) is its entry i. An entry e is valid when bit 0 is
// set, writable when bit 1 is set, and names the frame in bits 8..23: frame16(e).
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

// linked(mem, tabs): every table in the set tabs lies inside mem, and every valid entry of a table
// in tabs names a table in tabs. Its second fact is a forall triggered by slot(mem, f, i).
pub open spec fn linked(mem: Seq<u64>, tabs: Set<nat>) -> bool {
    &&& forall|f: nat| #[trigger] tabs.contains(f) ==> (f + 1) * 16 <= mem.len()
    &&& forall|f: nat, i: nat|
        tabs.contains(f) && i < 16 && valid(#[trigger] slot(mem, f, i)) ==> tabs.contains(frame16(slot(mem, f, i)))
}

// ==== Part R ==================================================================================

// R1 · a loop that writes the words b, b+1, ... with `v.set` keeps the invariant "the part written
// so far is right", stated over the WORD index k: forall|k: int| b <= k < b + i ==> v@[k] == F(k).
// It changes the GOAL LIST (kept by each pass, then gives the ensures at i = 16). Its trigger is
// v@[k], a plain index, which every later read of a word in the block matches.
fn r1_fill(v: &mut Vec<u64>, b: u64)
    requires
        b + 16 <= old(v).len(),
    ensures
        final(v).len() == old(v).len(),
        forall|k: int| b <= k < b + 16 ==> final(v)@[k] == 7,
{
    for i in 0..16u64
        invariant
            v.len() == old(v).len(),
            b + 16 <= v.len(),
            forall|k: int| b <= k < b + i ==> v@[k] == 7,  // ◀ R1
    {
        v.set((b + i) as usize, 7);
    }
}

// R2 · "the rest is untouched" is a second invariant, over every word outside the written part:
// forall|k: int| 0 <= k < old(v).len() && !(b <= k < b + i) ==> v@[k] == old(v)@[k]. With it, a word
// that the loop has not reached yet (inside or outside the block) still has its value at the
// start: that is what a read of such a word gets. It changes the GOAL LIST like R1. The length
// is part of it: a Vec changed by `set` keeps its length, but inside the loop only the
// invariant says so, and `set` needs it.
fn r2_rest(v: &mut Vec<u64>, b: u64)
    requires
        b + 16 <= old(v).len(),
    ensures
        final(v).len() == old(v).len(),
        forall|k: int| 0 <= k < old(v).len() && !(b <= k < b + 16) ==> final(v)@[k] == old(v)@[k],
{
    for i in 0..16u64
        invariant
            v.len() == old(v).len(),  // ◀ R2
            b + 16 <= old(v).len(),
            forall|k: int| 0 <= k < old(v).len() && !(b <= k < b + i) ==> v@[k] == old(v)@[k],  // ◀ R2
    {
        // ? assert(v@[(b + i) as int] == old(v)@[(b + i) as int]);
        v.set((b + i) as usize, 7);
    }
}

// R3 · a value computed before the loop, such as the base b = t * 16 of frame t, is forgotten
// inside the loop like the `requires` are (loop isolation): the loop knows only that b is some
// u64. Restating `b == t * 16` in the invariant changes the CONTEXT of the body: b + i is then
// known to be in range, so neither the `+` nor the `set` fails.
fn r3_base(v: &mut Vec<u64>, t: u64)
    requires
        (t + 1) * 16 <= old(v).len(),
    ensures
        final(v).len() == old(v).len(),
{
    let b = t * 16;
    for i in 0..16u64
        invariant
            v.len() == old(v).len(),
            (t + 1) * 16 <= old(v).len(),
            b == t * 16,  // ◀ R3
    {
        v.set((b + i) as usize, 0);
    }
}

// R4 · `assert(0u64 & 0x1u64 == 0u64) by (bit_vector);` changes the CONTEXT: `&` means nothing to
// the ordinary solver, even on constants, so it does not know that the word 0 is not valid. After
// the assert, valid(0u64) unfolds to a known-false test, and a lookup that reads a 0 entry is None.
proof fn r4_zero(mem: Seq<u64>, root: nat, a: nat)
    requires
        slot(mem, root, (a / 4096) % 16) == 0,
    ensures
        look(mem, root, a) is None,
{
    // ? assert(!valid(0u64));
    assert(0u64 & 0x1u64 == 0u64) by (bit_vector);  // ◀ R4
}

// R5 · the frame argument. m1 is m0 with only frame t's words changed, and t is not a table.
// linked(m0, tabs) is a forall triggered by slot(m0, f, i), but the goal linked(m1, tabs) mentions
// only slot(m1, f, i), which unfolds to a word of m1. So the old fact never fires. An `assert
// forall` that states slot(m1, f, i) == slot(m0, f, i) for every table f changes the CONTEXT: it
// mentions slot(m0, f, i), the old fact fires there, and the new one follows.
proof fn r5_frame(m0: Seq<u64>, m1: Seq<u64>, tabs: Set<nat>, t: nat)
    requires
        linked(m0, tabs),
        !tabs.contains(t),
        m1.len() == m0.len(),
        forall|k: int| 0 <= k < m0.len() && !(t * 16 <= k < t * 16 + 16) ==> m1[k] == m0[k],
    ensures
        linked(m1, tabs),
{
    assert forall|f: nat, i: nat| tabs.contains(f) && i < 16 implies #[trigger] slot(m1, f, i) == slot(m0, f, i) by {}  // ◀ R5
}

// ==== Part W ==================================================================================

// W1 · R3 + R1 + R2 + R4: a fresh table that maps nothing. Zero the 16 words of frame t, then
// every lookup from t is None, and every other word is unchanged.
fn w1_empty_table(mem: &mut Vec<u64>, t: u64)
    requires
        (t + 1) * 16 <= old(mem).len(),
    ensures
        final(mem).len() == old(mem).len(),
        forall|k: int| 0 <= k < old(mem).len() && !(t * 16 <= k < t * 16 + 16) ==> final(mem)@[k] == old(mem)@[k],
        forall|a: nat| look(final(mem)@, t as nat, a) is None,
{
    let b = t * 16;
    for i in 0..16u64
        invariant
            mem.len() == old(mem).len(),
            (t + 1) * 16 <= old(mem).len(),
            b == t * 16,  // ◀ W1
            forall|k: int| b <= k < b + i ==> mem@[k] == 0,  // ◀ W1
            forall|k: int| 0 <= k < old(mem).len() && !(b <= k < b + i) ==> mem@[k] == old(mem)@[k],  // ◀ W1
    {
        mem.set((b + i) as usize, 0);
    }
    assert(0u64 & 0x1u64 == 0u64) by (bit_vector);  // ◀ W1
}

} // verus!
