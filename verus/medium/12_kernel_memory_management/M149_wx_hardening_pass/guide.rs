/* Guide for M149 (W^X hardening pass).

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
  - From a terminal: `tools/check-file verus/medium/12_kernel_memory_management/M149_wx_hardening_pass/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M149` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a toy two-level table of
16-entry tables for 16-bit addresses, with one permission bit).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, assert, spec fn, proof fn),
u64, Vec and v@, `&mut` parameters with old/final, Option and `matches`, and
`assert(F) by (bit_vector);` (E029).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A toy two-level table (as in M145's guide). Physical memory is a flat Seq<u64>; table f holds
// the 16 words f*16 .. f*16+15, and slot(mem, f, i) is its entry i. An entry e is valid when bit 0
// is set, writable when bit 1 is set, and names the frame in bits 8..23: frame16(e).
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

// ==== Part R ==================================================================================

// R1 · `v.len() == n` in the invariant of a loop that changes v with `set` changes the CONTEXT.
// v is a variable the loop modifies, so inside and after the loop only the invariant describes
// it, even its length. Without the line, `v.set(i, ..)` cannot show i < v.len().
fn r1_len(v: &mut Vec<u64>)
    requires
        old(v).len() == 16,
    ensures
        final(v).len() == 16,
        forall|j: int| 0 <= j < 16 ==> final(v)[j] == 0,
{
    for i in 0..16usize
        invariant
            v.len() == 16,  // ◀ R1
            forall|j: int| 0 <= j < i ==> v[j] == 0,
    {
        v.set(i, 0);
    }
}

// R2 · `forall|j: int| i <= j < n ==> v[j] == old(v)[j]` in the invariant changes the CONTEXT:
// the entries the loop has not reached yet are still the original ones. old(v) is v at the start
// of the FUNCTION. Without it, `v[i]` read in the body is just some u64, not old(v)[i].
fn r2_untouched(v: &mut Vec<u64>)
    requires
        old(v).len() == 16,
    ensures
        final(v).len() == 16,
        forall|j: int| 0 <= j < 16 ==> final(v)[j] == old(v)[j] & 0xff_ff00u64,
{
    for i in 0..16usize
        invariant
            v.len() == 16,
            forall|j: int| 0 <= j < i ==> v[j] == old(v)[j] & 0xff_ff00u64,
            forall|j: int| i <= j < 16 ==> v[j] == old(v)[j],  // ◀ R2
    {
        let e = v[i];
        // ? assert(e == old(v)[i as int]);
        v.set(i, e & 0xff_ff00);
    }
}

// R3 · a write under a condition, `if c(e) { v.set(i, g(e)); }`, gives one invariant per case for
// the entries done so far: where the condition held the entry is g(old), elsewhere it is old.
// Each changes the GOAL LIST (one more fact kept from pass to pass) and carries one postcondition.
// The exec test `e & 2 != 0` is the text of writable(e), so it needs no bridge.
fn r3_cases(v: &mut Vec<u64>)
    requires
        old(v).len() == 16,
    ensures
        final(v).len() == 16,
        forall|j: int| 0 <= j < 16 && writable(old(v)[j]) ==> final(v)[j] == old(v)[j] & 0xff_ff03u64,
        forall|j: int| 0 <= j < 16 && !writable(old(v)[j]) ==> final(v)[j] == old(v)[j],
{
    for i in 0..16usize
        invariant
            v.len() == 16,
            forall|j: int| 0 <= j < i && writable(old(v)[j]) ==> v[j] == old(v)[j] & 0xff_ff03u64,
            forall|j: int| 0 <= j < i && !writable(old(v)[j]) ==> v[j] == old(v)[j],  // ◀ R3
            forall|j: int| i <= j < 16 ==> v[j] == old(v)[j],
    {
        let e = v[i];
        if e & 2 != 0 {
            v.set(i, e & 0xff_ff03);
        }
    }
}

// R4 · `assert((e | 2u64) & 2u64 != 0) by (bit_vector);` changes the CONTEXT: after `e | 2` bit 1
// is set. The ordinary solver gives `|` no meaning, so writable(e | 2) is unknown until the
// bit-vector solver proves it.
fn r4_or(e: u64) -> (d: u64)
    ensures
        writable(d),
{
    // ? assert(writable(e | 2));
    assert((e | 2u64) & 2u64 != 0) by (bit_vector);  // ◀ R4
    e | 2
}

// R5 · a fact about the NEW value that needs a bit-vector step goes in its own invariant, and
// that changes the GOAL LIST. The step (R4) proves it for the entry written in this pass only;
// "v[j] == old(v)[j] | 2" for the earlier entries does not give it back, because the bit fact
// was proved about one value. The invariant keeps it for every j < i.
fn r5_keep(v: &mut Vec<u64>)
    requires
        old(v).len() == 16,
    ensures
        final(v).len() == 16,
        forall|j: int| 0 <= j < 16 ==> final(v)[j] == old(v)[j] | 2u64,
        forall|j: int| 0 <= j < 16 ==> writable(#[trigger] final(v)[j]),
{
    for i in 0..16usize
        invariant
            v.len() == 16,
            forall|j: int| 0 <= j < i ==> v[j] == old(v)[j] | 2u64,
            forall|j: int| 0 <= j < i ==> writable(#[trigger] v[j]),  // ◀ R5
            forall|j: int| i <= j < 16 ==> v[j] == old(v)[j],
    {
        let e = v[i];
        assert((e | 2u64) & 2u64 != 0) by (bit_vector);
        v.set(i, e | 2);
    }
}

// R6 · a lemma about a non-recursive spec fn often needs no body: the verifier unfolds look, and
// the quantified `requires` fire on the slot(..) terms the unfolding produces. Each `requires`
// changes the CONTEXT. Here: no valid root entry names the root itself, and every valid entry of
// every other table is read-only. Then no lookup is writable: the AND over both levels takes the
// leaf's 0, whatever the root entry says.
proof fn r6_leaf_enough(mem: Seq<u64>, root: nat, a: nat)
    requires
        forall|i: nat| i < 16 && valid(#[trigger] slot(mem, root, i)) ==> frame16(slot(mem, root, i)) != root,  // ◀ R6
        forall|f: nat, j: nat| f != root && j < 16 && valid(#[trigger] slot(mem, f, j)) ==> !writable(slot(mem, f, j)),  // ◀ R6
    ensures
        look(mem, root, a) matches Some(p) ==> !p.1,
{
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3: scrub a table. Every invalid entry becomes the word 0; every valid entry is
// kept. A conditional write, so one invariant per case for the entries done (R3), the untouched
// rest (R2), and the length (R1).
fn w1_scrub(v: &mut Vec<u64>)
    requires
        old(v).len() == 16,
    ensures
        final(v).len() == 16,
        forall|j: int| 0 <= j < 16 && valid(old(v)[j]) ==> final(v)[j] == old(v)[j],
        forall|j: int| 0 <= j < 16 && !valid(old(v)[j]) ==> final(v)[j] == 0,
{
    for i in 0..16usize
        invariant
            v.len() == 16,  // ◀ W1
            forall|j: int| 0 <= j < i && valid(old(v)[j]) ==> v[j] == old(v)[j],  // ◀ W1
            forall|j: int| 0 <= j < i && !valid(old(v)[j]) ==> v[j] == 0,  // ◀ W1
            forall|j: int| i <= j < 16 ==> v[j] == old(v)[j],  // ◀ W1
    {
        if v[i] & 1 == 0 {
            v.set(i, 0);
        }
    }
}

} // verus!
