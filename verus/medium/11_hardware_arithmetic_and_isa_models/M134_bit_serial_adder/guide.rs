/* Guide for M134 (Bit-serial adder as a clocked circuit).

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
  - From a terminal: `tools/check-file verus/medium/11_hardware_arithmetic_and_isa_models/M134_bit_serial_adder/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M134` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no adder, no carry).
Assumed: Verus basics (fn, requires/ensures, spec fn, proof fn, structs, u16/u32/u64, the bit
operators & | ^ << >>), induction by a recursive proof fn (M132), and
`assert(F) by (bit_vector) requires A;` with every wire restated (E111).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A clocked circuit on u16 words. Fill holds a register r and a cycle counter i; each cycle sets
// bit i of r (1u16 << i is the word with only bit i set) and counts up. fills(st, k) is the state
// after k cycles, built the way the exercise's run is: k cycles = one cycle after k - 1 cycles.
pub struct Fill {
    pub r: u16,
    pub i: u16,
}

pub open spec fn fill(st: Fill) -> Fill {
    Fill { r: st.r | (1u16 << st.i), i: (st.i + 1) as u16 }
}

pub open spec fn fills(st: Fill, k: nat) -> Fill
    decreases k,
{
    if k == 0 { st } else { fill(fills(st, (k - 1) as nat)) }
}

// lowbits(k) = the word whose k low bits are 1 (2^k - 1), in u32 so that k = 16 still fits.
// Spec `-` is on int, so the difference is cast back to u32 before any bit operator meets it.
pub open spec fn lowbits(k: u32) -> u32 {
    ((1u32 << k) - 1u32) as u32
}

// ==== Part R ==================================================================================

// R1 · a spec fn `run(st, k)` with `decreases k` is a clocked circuit's k cycles, and a proof fn
// that calls itself on k - 1 is an INDUCTION OVER CYCLES. For a variable k > 0 the ordinary
// solver unfolds fills(st, k) one level by itself, to fill(fills(st, k - 1)), and no further.
// The call `r1_count(st, (k - 1) as nat);` changes the CONTEXT: the fn's own ensures for k - 1
// cycles is known after it, and one unfolding finishes the step.
proof fn r1_count(st: Fill, k: nat)
    requires
        st.i == 0,
        k <= 16,
    ensures
        fills(st, k).i == k,
    decreases k,
{
    if k > 0 {
        // ? assert(fills(st, k) == fill(fills(st, (k - 1) as nat)));
        // ? assert(fills(st, (k - 1) as nat).i == k - 1);
        r1_count(st, (k - 1) as nat);  // ◀ R1
    }
}

// R2 · a bit_vector fact with a VARIABLE shift amount (`1u16 << i`, `lowbits(i)`) changes the
// GOAL only when the amount's range is in the assert's own `requires`: the bit-vector solver
// does not see the fn's `i < 16`, and for i >= 16 the fact is false (the shift falls off the
// word). Spec fns such as lowbits are unfolded inside bit_vector. Here: setting bit i of a word
// whose i low bits are set gives i + 1 low bits.
proof fn r2_setbit(r: u16, i: u16)
    requires
        i < 16,
        r as u32 == lowbits(i as u32),
    ensures
        (r | (1u16 << i)) as u32 == lowbits((i + 1) as u32),
{
    // ? assert((r | (1u16 << i)) as u32 == lowbits((i + 1) as u32));
    assert((r | (1u16 << i)) as u32 == lowbits((i + 1) as u32)) by (bit_vector)
        requires
            i < 16,  // ◀ R2
            r as u32 == lowbits(i as u32);
}

// R3 · a recombining bridge changes the GOAL: two bit facts that cut a word into parts become
// one arithmetic equation that puts the parts back. Here a u32 word w is cut at bit 16 into its
// low half lo (w & 0xFFFF) and its high half hi (w >> 16); shifted back up, hi lands on the bits
// it came from, so lo + (hi << 16) is w again. The ordinary solver knows nothing about &, >> and
// <<: one bit_vector assert, with the two cuts as its requires, proves it. Spec `+` is an int
// even inside bit_vector, so the equation is stated with `+` as it stands.
proof fn r3_halves(w: u32, lo: u16, hi: u16)
    requires
        lo as u32 == w & 0xFFFFu32,
        hi as u32 == w >> 16u32,
    ensures
        lo + ((hi as u32) << 16u32) == w,
{
    // ? assert(lo + ((hi as u32) << 16u32) == w);
    assert(lo + ((hi as u32) << 16u32) == w) by (bit_vector) requires lo as u32 == w & 0xFFFFu32, hi as u32 == w >> 16u32;  // ◀ R3
}

// R4 · the bit-vector solver rejects a field of a struct variable (`st.r` in a bit_vector assert
// stops the whole run with "unsupported for bit-vector"). `let (r, i) = (st.r, st.i);` copies the
// fields into plain names, and changes the CONTEXT: the ordinary solver knows r == st.r and
// i == st.i from then on. To the bit-vector solver r and i are just words (it does not see where
// they came from), so its requires restate what it needs in those names. After the assert the
// ordinary solver, which also unfolds fill, has the fact about the fields.
proof fn r4_cycle(st: Fill)
    requires
        st.i < 16,
        st.r as u32 == lowbits(st.i as u32),
    ensures
        fill(st).r as u32 == lowbits(fill(st).i as u32),
{
    // ? assert(fill(st).r == st.r | (1u16 << st.i));
    let (r, i) = (st.r, st.i);
    // ? assert(r == st.r);
    assert((r | (1u16 << i)) as u32 == lowbits((i + 1) as u32)) by (bit_vector) requires i < 16, r as u32 == lowbits(i as u32);  // ◀ R4
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R4: after k cycles from the empty register, r has exactly k low bits set.
//   step: the fact after k - 1 cycles (R1), then R4's one-cycle lemma on that state (its bit
//   fact over plain names, with R2's bound); base: lowbits(0) == 0 is a bit fact too.
proof fn w1_fills(k: nat)
    requires
        k <= 16,
    ensures
        fills(Fill { r: 0, i: 0 }, k).i == k,
        fills(Fill { r: 0, i: 0 }, k).r as u32 == lowbits(k as u32),
    decreases k,
{
    if k == 0 {
        assert(0u32 == lowbits(0u32)) by (bit_vector);  // ◀ W1
    } else {
        w1_fills((k - 1) as nat);  // ◀ W1
        r4_cycle(fills(Fill { r: 0, i: 0 }, (k - 1) as nat));  // ◀ W1
    }
}

} // verus!
