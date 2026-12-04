/* Guide for H080 (Unmap and reclaim empty tables).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). Other probes are broken alternatives that show
    an error on purpose.
  - When a postcondition or assertion fails, the ✔/✘ tree under the error (--expand-errors)
    shows which part the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/hard/12_kernel_memory_management/H080_unmap_with_table_reclaim/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus H080` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a toy two-level table of
16-entry tables for 16-bit addresses, and a pool of frame numbers).
Assumed: Verus basics (fn, proof fn, requires/ensures, assert, spec fn, while loops with
invariants), u64, Vec and v@, Seq and s.update(i, x), Map, &mut self with old/final, Ghost
fields, `assert forall … implies … by { }`, `assert(F) by (bit_vector);` (E029), and the
page-table walk of M145.
*/
use vstd::prelude::*;
use vstd::imap::IMap;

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

// The root table and every table a valid root entry names lie inside mem.
pub open spec fn tables_ok(mem: Seq<u64>, root: nat) -> bool {
    &&& mem.len() <= 0x100_0000_0000
    &&& (root + 1) * 16 <= mem.len()
    &&& forall|i: nat| i < 16 && valid(#[trigger] slot(mem, root, i)) ==> (frame16(slot(mem, root, i)) + 1) * 16 <= mem.len()
}

// tables_ok, plus: no valid root entry names the root, and no two name the same table.
pub open spec fn two_level(mem: Seq<u64>, root: nat) -> bool {
    &&& tables_ok(mem, root)
    &&& forall|i: nat| i < 16 && valid(#[trigger] slot(mem, root, i)) ==> frame16(slot(mem, root, i)) != root
    &&& forall|i: nat, j: nat| i < 16 && j < 16 && valid(#[trigger] slot(mem, root, i)) && valid(#[trigger] slot(mem, root, j))
        && frame16(slot(mem, root, i)) == frame16(slot(mem, root, j)) ==> i == j
}

// The toy address space: page p (the 256 bytes from p * 256) maps to its physical address.
pub open spec fn pages(mem: Seq<u64>, root: nat) -> IMap<nat, nat> {
    IMap::new(|p: nat| p < 256 && look(mem, root, p * 256) is Some, |p: nat| look(mem, root, p * 256)->Some_0.0)
}

// Every word of table t is 0.
pub open spec fn zero16(mem: Seq<u64>, t: nat) -> bool {
    forall|i: nat| i < 16 ==> #[trigger] slot(mem, t, i) == 0
}

// A Pool lends out frame numbers. free holds the ones it can hand out, all at least low; lent is
// ghost state: each frame handed out, with the id of its borrower. ok(): no free frame is lent.
struct Pool {
    low: u64,
    free: Vec<u64>,
    lent: Ghost<Map<nat, nat>>,
}

impl Pool {
    spec fn ok(&self) -> bool {
        forall|k: int| 0 <= k < self.free.len() ==> self.low <= #[trigger] self.free@[k] && !self.lent@.contains_key(self.free@[k] as nat)
    }
}

// ==== Part R ==================================================================================

// R1 · `assert(!valid(0u64)) by (bit_vector);` changes the CONTEXT: a word that was set to 0 is
// not valid. The ordinary solver knows the word is 0, but valid is `e & 1 != 0`, and `&` means
// nothing to it, so it cannot evaluate valid(0). The bit-vector solver can, once; afterwards
// "valid(0) is false" is an ordinary fact, and every cleared word is known to be invalid.
proof fn r1_zero_word(mem: Seq<u64>, k: int)
    requires
        0 <= k < mem.len(),
    ensures
        !valid(mem.update(k, 0u64)[k]),
{
    // ? assert(mem.update(k, 0u64)[k] == 0);
    assert(!valid(0u64)) by (bit_vector);  // ◀ R1
}

// R2 · after mem1 = mem.update(f * 16 + i, 0), the FRAME FACT changes the CONTEXT: an assert forall
// "every other slot of every table inside mem reads the same in mem1 as in mem", with trigger
// slot(mem1, g, j). The solver proves it from the update (the word index differs). Afterwards each
// slot(mem1, ..) that a goal mentions is rewritten to slot(mem, ..), where the old facts (also
// triggered on slot) apply. Without it, the facts about mem never reach mem1.
proof fn r2_frame(mem: Seq<u64>, root: nat, f: nat, i: nat)
    requires
        tables_ok(mem, root),
        (f + 1) * 16 <= mem.len(),
        f != root,
        i < 16,
    ensures
        tables_ok(mem.update((f * 16 + i) as int, 0u64), root),
{
    let mem1 = mem.update((f * 16 + i) as int, 0u64);
    // ? assert(slot(mem1, root, 3) == slot(mem, root, 3));
    assert forall|g: nat, j: nat| (g + 1) * 16 <= mem.len() && j < 16 && (g != f || j != i) implies #[trigger] slot(mem1, g, j) == slot(mem, g, j) by {}  // ◀ R2
}

// R3 · `assert(F) by (bit_vector) requires A, B;` changes the GOAL LIST: each requires is a goal
// where the assert stands, then the bit-vector solver proves F from those requires ALONE. It sees
// nothing else: not the fn's requires, not the lets. That isolation is the point when the context
// is large: the ordinary solver can prove "same indices at both levels, so same page" in a small
// lemma, but among many quantified facts it may run out of resources (rlimit). The bit-vector
// solver proves it in a clean context. Drop one requires and it fails.
proof fn r3_same_page(a: u64, b: u64)
    requires
        a < 0x1_0000,
        b < 0x1_0000,
        (a / 4096) % 16 == (b / 4096) % 16,
        (a / 256) % 16 == (b / 256) % 16,
    ensures
        a / 256 == b / 256,
{
    // ? assert(a / 0x100u64 == b / 0x100u64) by (bit_vector);
    assert(a / 0x100u64 == b / 0x100u64) by (bit_vector)
        requires
            a < 0x1_0000u64,
            b < 0x1_0000u64,
            (a / 0x1000u64) % 16u64 == (b / 0x1000u64) % 16u64,  // ◀ R3
            (a / 0x100u64) % 16u64 == (b / 0x100u64) % 16u64;
}

// R4 · a scan loop for `ensures b == (forall|i| i < n ==> P(i))` changes the GOAL LIST: the
// invariant "every word so far is 0" gives the `true` return after the loop. The early
// `return false` must prove the negation, an exists, and the solver does not search for a
// witness: assert P's negation at j in the forall's own trigger form (slot(mem@, f, j), not
// mem@[f * 16 + j]), and j is the witness.
fn r4_all_zero(mem: &Vec<u64>, f: u64) -> (b: bool)
    requires
        (f + 1) * 16 <= mem.len(),
    ensures
        b == zero16(mem@, f as nat),
{
    let mut j: u64 = 0;
    while j < 16
        invariant
            (f + 1) * 16 <= mem.len(),
            forall|i: nat| i < j ==> #[trigger] slot(mem@, f as nat, i) == 0,  // ◀ R4
        decreases 16 - j,
    {
        if mem[(f * 16 + j) as usize] != 0 {
            // ? assert(!zero16(mem@, f as nat));
            assert(slot(mem@, f as nat, j as nat) != 0);  // ◀ R4
            return false;
        }
        j = j + 1;
    }
    true
}

impl Pool {
    // R5 · a `Ghost<Map<..>>` field changes only in ghost code: `proof { self.lent@ =
    // self.lent@.remove(x as nat); }` changes the CONTEXT: afterwards self.lent@ is the old map
    // without x, and every exec field keeps its value. With `self.free.push(x)` this moves x
    // from lent back to free, and ok() holds again because x is no longer lent.
    fn r5_give_back(&mut self, x: u64)
        requires
            old(self).ok(),
            old(self).low <= x,
        ensures
            final(self).ok(),
            final(self).free@ == old(self).free@.push(x),
            final(self).lent@ == old(self).lent@.remove(x as nat),
    {
        self.free.push(x);
        // ? assert(self.ok());
        proof { self.lent@ = self.lent@.remove(x as nat); }  // ◀ R5
    }
}

// ==== Part W ==================================================================================

// W1 · R1 + R2: clear the leaf of a mapped page a in the toy table. The table stays two_level, and
// pages loses exactly a's page. R1 makes the cleared word invalid; R2 carries every other slot
// over; with both, the case split per page is the solver's (the uniqueness clause of two_level
// rules out a second root entry naming the same leaf table).
proof fn w1_unmap(mem: Seq<u64>, root: nat, a: u64)
    requires
        two_level(mem, root),
        a < 0x1_0000,
        a % 256 == 0,
        look(mem, root, a as nat) is Some,
    ensures
        two_level(mem.update((frame16(slot(mem, root, ((a / 4096) % 16) as nat)) * 16 + (a / 256) % 16) as int, 0u64), root),
        pages(mem.update((frame16(slot(mem, root, ((a / 4096) % 16) as nat)) * 16 + (a / 256) % 16) as int, 0u64), root)
            == pages(mem, root).remove((a / 256) as nat),
{
    let f = frame16(slot(mem, root, ((a / 4096) % 16) as nat));
    let j = ((a / 256) % 16) as nat;
    let mem1 = mem.update((f * 16 + j) as int, 0u64);
    assert(!valid(0u64)) by (bit_vector);  // ◀ W1
    assert forall|g: nat, i: nat| (g + 1) * 16 <= mem.len() && i < 16 && (g != f || i != j) implies #[trigger] slot(mem1, g, i) == slot(mem, g, i) by {}  // ◀ W1
    // ? assert(look(mem1, root, a as nat) is None);
    // ? assert(pages(mem1, root).contains_key((a / 256) as nat));
}

impl Pool {
    // W2 · R4 + R5: take frame x back only if its table is all zero. The scan decides; on true,
    // push and the ghost remove (R5); on false, nothing changes. The ensures' `if` condition is
    // the scan's own ensures, so neither branch needs a step for it.
    fn w2_take_back_if_zero(&mut self, mem: &Vec<u64>, x: u64) -> (b: bool)
        requires
            old(self).ok(),
            old(self).low <= x,
            (x + 1) * 16 <= mem.len(),
        ensures
            final(self).ok(),
            if zero16(mem@, x as nat) {
                b && final(self).free@ == old(self).free@.push(x) && final(self).lent@ == old(self).lent@.remove(x as nat)
            } else {
                !b && *final(self) == *old(self)
            },
    {
        if r4_all_zero(mem, x) {
            self.free.push(x);  // ◀ W2
            proof { self.lent@ = self.lent@.remove(x as nat); }  // ◀ W2
            true
        } else {
            false
        }
    }
}

} // verus!
