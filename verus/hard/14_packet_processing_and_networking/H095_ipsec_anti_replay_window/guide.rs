/* Guide for H095 (IPsec anti-replay window).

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
  - From a terminal: `tools/check-file verus/hard/14_packet_processing_and_networking/H095_ipsec_anti_replay_window/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H095` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a 16-spot parking lot whose
u16 mask mirrors a ghost set of taken spots: no window, no sliding, no sequence numbers).
Assumed: Verus basics (fn, requires/ensures, u16/u64, spec fn, proof fn, struct methods with
&mut self and old/final, Set and its contains/insert/remove), and `assert(F) by (bit_vector);`
on a fixed-width fact (M121).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A parking lot with 16 spots, numbered 0 .. 15. Bit k of the u16 `mask` is 1 when spot k is
// taken (bit 0 is the least significant). The ghost set `taken` holds the numbers of the taken
// spots: it exists only for the proofs. inv says the two agree on every spot.
pub struct Lot {
    pub mask: u16,
    pub taken: Ghost<Set<u16>>,
}

impl Lot {
    pub open spec fn inv(&self) -> bool {
        forall|k: u16| k < 16 ==> (((self.mask >> k) & 1 == 1) <==> self.taken@.contains(k))
    }
}

// ==== Part R ==================================================================================

// R1 · a proof fn whose body is `assert(F) by (bit_vector) requires A;` changes the GOAL LIST:
// each A is a goal where the assert stands, and the bit-vector solver proves F from the A lines
// alone (the fn's own `requires` are not visible to it). Shift amounts may be variables. Here:
// clearing bit k of x leaves bit k at 0 and every other bit as it was.
proof fn r1_clear_bit(x: u16, k: u16, i: u16)
    requires
        k < 16,
        i < 16,
    ensures
        ((x & !(1u16 << k)) >> i) & 1 == if i == k { 0 } else { (x >> i) & 1 },
{
    // ? assert(((x >> k) >> 1u16) & 1 == (x >> ((k + 1) as u16)) & 1) by (bit_vector);
    // ? assert(((x >> k) >> 1u16) & 1 == (x >> ((k + 1) as u16)) & 1) by (bit_vector) requires k < 16;
    // ? assert(x << 16u16 == 0) by (bit_vector);
    assert(((x & !(1u16 << k)) >> i) & 1 == if i == k { 0u16 } else { (x >> i) & 1 }) by (bit_vector) requires k < 16, i < 16;  // ◀ R1
}

// R2 · `assert(forall|k: u16| k < 16 ==> (0u16 >> k) & 1 == 0) by (bit_vector);` changes the
// CONTEXT. The ordinary solver gives `>>`, `<<`, `&`, `|` no arithmetic meaning, not even on
// constants, so an invariant stated with shifts is unknown for the literal a constructor writes.
// The bit-vector solver proves the fact for every position at once, and afterwards it is known.
fn r2_empty_lot() -> (l: Lot)
    ensures
        l.inv(),
        l.taken@ == Set::<u16>::empty(),
{
    // ? assert((0u16 >> 3u16) & 1 == 0);
    assert(forall|k: u16| k < 16 ==> (0u16 >> k) & 1 == 0) by (bit_vector);  // ◀ R2
    Lot { mask: 0, taken: Ghost(Set::empty()) }
}

// R3 · a shift by a constant is still a shift: the ordinary solver does not know
// `1u16 << 0u16 == 1`. So a lemma stated with `1u16 << k` does not apply, at k = 0, to code
// that writes the constant (`0xFFFE` for `!(1 << 0)`). One bit_vector assert about the constant
// links the two; afterwards the lemma's instance matches.
proof fn r3_clear_low(x: u16, i: u16)
    requires
        i < 16,
    ensures
        ((x & 0xFFFE) >> i) & 1 == if i == 0 { 0 } else { (x >> i) & 1 },
{
    // ? assert(!(1u16 << 0u16) == 0xFFFE);
    assert(!(1u16 << 0u16) == 0xFFFEu16) by (bit_vector);  // ◀ R3
    r1_clear_bit(x, 0, i);
}

// R4 · `assert forall|i| P(i) implies Q(i) by { lemma(.., i); }` changes the CONTEXT: it proves
// Q for an arbitrary i from P and the block, then the forall is known. When Q mixes bits with a
// Set (which the bit-vector solver cannot see), this is how a per-bit lemma reaches every bit.
// Here the ensures is the inv of a struct literal: the lot after spot k is freed. The forall
// restates that inv with the new values put in (the `let` only names the new mask). The block
// runs once per i, so the per-bit lemma is called at that i.
proof fn r4_leave_keeps_inv(l: Lot, k: u16)
    requires
        l.inv(),
        k < 16,
    ensures
        (Lot { mask: l.mask & !(1u16 << k), taken: Ghost(l.taken@.remove(k)) }).inv(),
{
    let m = l.mask & !(1u16 << k);
    assert forall|i: u16| i < 16 implies (((m >> i) & 1 == 1) <==> l.taken@.remove(k).contains(i)) by {
        r1_clear_bit(l.mask, k, i);  // ◀ R4
    }
}

// R5 · an exec shift `x << d` adds a GOAL: d below the width (16 for u16), reported as "possible
// bit shift underflow/overflow". (In a bit_vector assert a shift by 16 or more is just 0, see
// R1's last probe; exec code may not do it.) Handle the large amounts first.
fn r5_shift_out(x: u16, d: u16) -> (r: u16)
    ensures
        d >= 16 ==> r == 0,
{
    if d >= 16 { return 0; }  // ◀ R5
    x << d
}

// R6 · a `Ghost<Set<T>>` field changes the CONTEXT when it is assigned: after
// `self.taken = Ghost(e);` the verifier knows `self.taken@ == e`, and the other fields keep their
// values. Exec code never reads it; it is updated next to the real fields it describes.
impl Lot {
    fn r6_forget(&mut self, k: u16)
        ensures
            final(self).taken@ == old(self).taken@.remove(k),
            final(self).mask == old(self).mask,
    {
        self.taken = Ghost(self.taken@.remove(k));  // ◀ R6
        // ? assert(!self.taken@.contains(k));
    }
}

// ==== Part W ==================================================================================

// W1 · R4 + R5 + R6: free spot k of a lot, keeping inv. Spots 16 and up do not exist: return
// first (R5, the shift needs k < 16). Call the lemma on the struct value *self BEFORE the fields
// change (R4: its ensures describes the new literal), then update the mask and the ghost set
// together (R6).
impl Lot {
    fn w1_leave(&mut self, k: u16)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            k < 16 ==> final(self).taken@ == old(self).taken@.remove(k),
    {
        if k >= 16 { return; }  // ◀ W1
        proof { r4_leave_keeps_inv(*self, k); }  // ◀ W1
        self.mask = self.mask & !(1u16 << k);
        self.taken = Ghost(self.taken@.remove(k));  // ◀ W1
    }
}

} // verus!
