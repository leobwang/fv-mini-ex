/* Guide for M147 (Map a page into an existing PT).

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
  - From a terminal: `tools/check-file verus/medium/12_kernel_memory_management/M147_map_page_in_l1/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M147` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects (M145's toy
two-level table of 16-entry tables for 16-bit addresses with one permission bit, and 32-bit words
split into nibbles).
Part W: entries combined, on the toy table (no x86 entries, no walk, no view).
Assumed: Verus basics (fn, requires/ensures, assert, spec fn, proof fn), u64, Vec and v@, `&mut`
parameters with old(v) and final(v), Seq::update, `assert forall ... implies ... by { }`, and
from M145: the bit_vector index bridge and exact `u64 as usize` reads.
*/
use vstd::prelude::*;
use vstd::imap::IMap;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// M145's toy two-level table. Physical memory is a flat Seq<u64>; table f holds the 16 words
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

// The root table and every table a valid root entry names lie inside mem, which has at most 2^40
// words.
pub open spec fn tables_ok(mem: Seq<u64>, root: nat) -> bool {
    &&& mem.len() <= 0x100_0000_0000
    &&& (root + 1) * 16 <= mem.len()
    &&& forall|i: nat| i < 16 && valid(#[trigger] slot(mem, root, i)) ==> (frame16(slot(mem, root, i)) + 1) * 16 <= mem.len()
}

// Two 32-bit words whose eight nibbles (bits 28..31, 24..27, ..., 0..3) agree pairwise.
pub open spec fn same_nibbles(a: u64, b: u64) -> bool {
    &&& a < 0x1_0000_0000
    &&& b < 0x1_0000_0000
    &&& (a / 0x1000_0000) % 16 == (b / 0x1000_0000) % 16
    &&& (a / 0x100_0000) % 16 == (b / 0x100_0000) % 16
    &&& (a / 0x10_0000) % 16 == (b / 0x10_0000) % 16
    &&& (a / 0x1_0000) % 16 == (b / 0x1_0000) % 16
    &&& (a / 0x1000) % 16 == (b / 0x1000) % 16
    &&& (a / 0x100) % 16 == (b / 0x100) % 16
    &&& (a / 0x10) % 16 == (b / 0x10) % 16
    &&& a % 16 == b % 16
}

// as_map(s): the sequence s as a map from each index k < s.len() to s[k].
pub open spec fn as_map(s: Seq<u64>) -> IMap<nat, u64> {
    IMap::new(|k: nat| k < s.len(), |k: nat| s[k as int])
}

// ==== Part R ==================================================================================

// R1 · a fresh entry built with `|` and if-expressions, and ONE `assert(..) by (bit_vector)
// requires ..;` for all its fields, changes the CONTEXT. The bit-vector solver sees only the
// assert's own `requires`, not the `let` that built e, so the definition of e and the bound on f
// are restated there. Spec fns on u64 such as valid(e) may appear in it; frame16 returns a nat,
// so its field is written out on u64.
fn r1_entry(f: u64, w: bool) -> (e: u64)
    requires
        f < 0x1_0000,
    ensures
        valid(e),
        writable(e) == w,
        frame16(e) == f,
{
    let e = (f << 8) | 1 | (if w { 2 } else { 0 });
    // ? assert(valid(e)) by (bit_vector);
    assert(valid(e) && writable(e) == w && (e & 0xff_ff00u64) >> 8u64 == f) by (bit_vector) requires e == (f << 8u64) | 1u64 | (if w { 2u64 } else { 0u64 }), f < 0x1_0000u64;  // ◀ R1
    e
}

// R2 · `v.set(k as usize, x)` changes the CONTEXT: afterwards v@ == old(v)@.update(k, x), every
// other word unchanged. As for a read (M145), the cast is exact only when k is known to fit a
// usize: assert k below the Vec's length v.len() (a usize) first. A bound on v@.len() does not
// count.
fn r2_write(v: &mut Vec<u64>, k: u64, x: u64)
    requires
        k < old(v)@.len(),
    ensures
        final(v)@ == old(v)@.update(k as int, x),
{
    assert(k < v.len());  // ◀ R2
    v.set(k as usize, x);
}

// R3 · the FRAME FACT, `assert forall|f, i| <not the written slot> implies #[trigger] slot(new, f, i)
// == slot(old, f, i) by {}`, changes the CONTEXT. A quantified fact about the old memory, such as
// tables_ok's, fires only on its trigger slot(old, root, i). After the write the goal speaks about
// slot(new, root, i), and nothing produces slot(old, root, i): the old fact never fires. The frame
// fact turns every slot(new, f, i) term into slot(old, f, i).
proof fn r3_frame(old: Seq<u64>, new: Seq<u64>, root: nat, t: nat, j: nat, x: u64)
    requires
        tables_ok(old, root),
        t != root,
        j < 16,
        new == old.update((t * 16 + j) as int, x),
    ensures
        tables_ok(new, root),
{
    assert forall|f: nat, i: nat| i < 16 && (f != t || i != j) implies #[trigger] slot(new, f, i) == slot(old, f, i) by {}  // ◀ R3
}

// R4 · when the solver runs out of resources on `/` and `%` by constants, prove the fact on u64
// with ONE bit_vector assert whose `requires` restate the hypotheses. Here: a 32-bit word is
// determined by its eight nibbles. The ordinary solver searches through the divisions and gives
// up ("Resource limit (rlimit) exceeded"); the bit-vector solver decides it. same_nibbles takes
// u64 arguments, so it may appear inside the bit_vector requires (it unfolds there).
proof fn r4_same_word(a: u64, b: u64)
    requires
        same_nibbles(a, b),
    ensures
        a == b,
{
    // ? assert(a == b) by (bit_vector);
    assert(a == b) by (bit_vector) requires same_nibbles(a, b);  // ◀ R4
}

// R5 · `assert forall|k| P(k) implies #[trigger] <new value at k> == <old value at k> by { lemma(..k..); }`
// changes the CONTEXT: it states the pointwise fact for every key, proving each one with a lemma
// call. An equality of two IMaps (`==` in an ensures) then follows by itself: Verus compares them
// key by key (extensionality), and the pointwise fact answers every key.
proof fn r5_as_map(s: Seq<u64>, t: Seq<u64>)
    requires
        s.len() == t.len(),
        forall|k: int| 0 <= k < s.len() ==> same_nibbles(#[trigger] t[k], s[k]),
    ensures
        as_map(t) == as_map(s),
{
    assert forall|k: nat| k < s.len() implies #[trigger] t[k as int] == s[k as int] by { r4_same_word(t[k as int], s[k as int]); }  // ◀ R5
    // ? assert(as_map(t) =~= as_map(s));
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3: write a new leaf entry into slot j of the toy leaf table t (not the root),
// and keep tables_ok. Build the entry and prove its fields (R1), write it with an exact cast
// (R2), then state the frame fact (R3) so that tables_ok of the old memory reaches the new one.
// Here the solver happens to find the exact cast without the `mem.len()` assert, so that line is
// not a step; keep it anyway (in a larger proof, such as the exercise's, it is needed).
fn w1_set_leaf(mem: &mut Vec<u64>, root: u64, t: u64, j: u64, f: u64, w: bool)
    requires
        tables_ok(old(mem)@, root as nat),
        t != root,
        (t + 1) * 16 <= old(mem)@.len(),
        j < 16,
        f < 0x1_0000,
    ensures
        tables_ok(final(mem)@, root as nat),
        valid(slot(final(mem)@, t as nat, j as nat)),
        writable(slot(final(mem)@, t as nat, j as nat)) == w,
        frame16(slot(final(mem)@, t as nat, j as nat)) == f,
{
    let e = (f << 8) | 1 | (if w { 2 } else { 0 });
    assert(valid(e) && writable(e) == w && (e & 0xff_ff00u64) >> 8u64 == f) by (bit_vector) requires e == (f << 8u64) | 1u64 | (if w { 2u64 } else { 0u64 }), f < 0x1_0000u64;  // ◀ W1
    assert(t * 16 + j < mem.len());
    mem.set((t * 16 + j) as usize, e);
    proof {
        assert forall|g: nat, i: nat| i < 16 && (g != t || i != j) implies #[trigger] slot(mem@, g, i) == slot(old(mem)@, g, i) by {}  // ◀ W1
    }
}

} // verus!
