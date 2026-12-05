/* Guide for M224 (Cumulative ACK with 24-bit PSNs).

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
  - From a terminal: `tools/check-file verus/medium/18_rdma_and_interconnects/M224_cumulative_ack_24bit/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M224` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a utility meter with a 12-bit
dial, no sequence numbers, no acknowledgements).
Assumed: Verus basics (fn, requires/ensures, u32, spec fn, structs, &mut self with old/final,
early return).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A utility meter whose dial shows only the low 12 bits of its reading: dial is a u32 that stays
// below 4096 (0x1000), and the ghost field reading is the true, unbounded reading. wf() ties the
// two together. ahead(start, steps) is what the dial shows steps units after reading start.
struct Meter {
    dial: u32,
    reading: Ghost<nat>,
}

spec fn ahead(start: int, steps: int) -> int {
    (start + steps) % 0x1000
}

impl Meter {
    spec fn wf(self) -> bool {
        self.dial as int == self.reading@ % 0x1000
    }
}

// ==== Part R ==================================================================================

// R1 · `x.wrapping_sub(y)` changes the CONTEXT and adds no underflow goal: afterwards the result
// is x - y when x >= y, and x - y + 2^32 otherwise (the subtraction mod 2^32). A plain exec
// `x - y` on u32 adds the goal 0 <= x - y instead.
fn r1_wrap_sub(x: u32, y: u32) -> (r: u32)
    ensures
        r as int == if x >= y { x - y } else { x - y + 0x1_0000_0000 },
{
    let mut r: u32 = 0;
    // ? r = x - y;
    r = x.wrapping_sub(y);  // ◀ R1
    r
}

// R2 · `assert(m == x % 0x1000) by (bit_vector) requires m == x & 0xFFF;` changes the CONTEXT:
// the ordinary solver gives `&` no arithmetic meaning, so `x & 0xFFF` is an unknown number to it.
// The bit-vector solver proves the fact, but it sees only the assert's own `requires`, not the
// `let` above it: the definition of m is passed in. Afterwards `m == x % 4096` is known.
fn r2_low_bits(x: u32) -> (m: u32)
    ensures
        m as int == x % 0x1000,
{
    let m = x & 0xFFF;
    // ? assert(m == x % 0x1000);
    // ? assert(m == x % 0x1000) by (bit_vector);
    assert(m == x % 0x1000) by (bit_vector) requires m == x & 0xFFF;  // ◀ R2
    m
}

impl Meter {
    // R3 · a `Ghost<nat>` field that mirrors a truncated register changes the CONTEXT only when
    // it is assigned: `self.reading = Ghost(e);` makes `self.reading@ == e` known. A spec sum
    // such as `self.reading@ + k` is an int, so it is cast `as nat`. The register is updated as
    // hardware does (add, then mask), and the mask is bridged in a LOCAL before it is stored:
    // a bit_vector assert cannot read a struct field.
    fn r3_advance(&mut self, k: u32)
        requires
            old(self).wf(),
            k < 0x1000,
        ensures
            final(self).wf(),
            final(self).reading@ == old(self).reading@ + k,
    {
        let b = self.dial + k;
        let nd = b & 0xFFF;
        assert(nd == b % 0x1000) by (bit_vector) requires nd == b & 0xFFF;  // ◀ R3
        self.dial = nd;
        // ? assert(self.dial == b % 0x1000) by (bit_vector) requires self.dial == b & 0xFFF;
        self.reading = Ghost((self.reading@ + k) as nat);  // ◀ R3
    }
}

// R4 · a WITNESS assert changes the CONTEXT: it puts the term `ahead(t, k)` for one particular
// k in front of the solver. A forall on the LEFT of an `==>` in an ensures must be shown false
// whenever the right side does not hold, and the solver tries a forall only at terms it has
// seen. So here, where found is true, the ensures holds only once some `ahead(t, k) == g` is
// asserted. (The same assert proves an `exists` goal.)
fn r4_witness(t: u32, g: u32) -> (found: bool)
    requires
        t < 0x1000,
        g < 0x1000,
    ensures
        (forall|k: int| 0 <= k < 0x1000 ==> ahead(t as int, k) != g) ==> !found,
{
    let k = if g >= t { g - t } else { g + 0x1000 - t };
    // ? assert(exists|j: int| 0 <= j < 0x1000 && ahead(t as int, j) == g);
    assert(ahead(t as int, k as int) == g);  // ◀ R4
    true
}

// ==== Part W ==================================================================================

// W1 · R1 + R2: how far the meter hi is ahead of the meter lo, from their dials alone. The two
// readings differ by less than 2048 (half the dial), so the 12-bit difference of the dials is
// exactly the difference of the readings: with the mask bridged, the solver does the modular
// arithmetic itself.
fn w1_gap(lo: &Meter, hi: &Meter) -> (g: u32)
    requires
        lo.wf(),
        hi.wf(),
        lo.reading@ <= hi.reading@ < lo.reading@ + 0x800,
    ensures
        g == hi.reading@ - lo.reading@,
{
    let x = hi.dial.wrapping_sub(lo.dial);
    let g = x & 0xFFF;
    assert(g == x % 0x1000) by (bit_vector) requires g == x & 0xFFF;  // ◀ W1
    // ? assert(g < 0x800);
    g
}

// W2 · R1 + R2 + R4: within the next n units (n <= 2048), when does the meter's dial first show
// g? Answer j + 1 when it shows g after j units, and 0 when it never does in that span. The
// distance d from the dial to g decides it; on the found path the witness refutes the second
// clause's forall. That only one j < n has ahead(reading, j) == g needs nothing: the probe shows
// the solver knows it.
fn w2_reach(m: &Meter, n: u32, g: u32) -> (k: u32)
    requires
        m.wf(),
        n <= 0x800,
        g < 0x1000,
    ensures
        forall|j: int| 0 <= j < n && ahead(m.reading@ as int, j) == g ==> k == j + 1,
        (forall|j: int| 0 <= j < n ==> ahead(m.reading@ as int, j) != g) ==> k == 0,
{
    let x = g.wrapping_sub(m.dial);
    let d = x & 0xFFF;
    assert(d == x % 0x1000) by (bit_vector) requires d == x & 0xFFF;  // ◀ W2
    if d >= n {
        return 0;
    }
    // ? assert(forall|j: int| 0 <= j < n && ahead(m.reading@ as int, j) == g ==> j == d);
    assert(ahead(m.reading@ as int, d as int) == g);  // ◀ W2
    d + 1
}

} // verus!
