/* Guide for H075 (RV32I interpreter refines the ISA spec).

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
  - From a terminal: `tools/check-file verus/hard/11_hardware_arithmetic_and_isa_models/H075_rv32i_interpreter_refinement/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H075` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a panel of 8 byte cells with a
16-bit cursor, driven by 16-bit commands; no registers, no instruction words, no ALU).
Assumed: Verus basics (fn, proof fn, requires/ensures, spec fn, enums, arrays and a@, `&mut self`
with old/final), E111's `assert(F) by (bit_vector) requires A;`, E112's casts that do not fit,
and E062's Result.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A Panel has 8 byte cells and a 16-bit cursor. Cell 7 is a sentinel: wf says it holds 0xFF.
// A command is a u16 c: kind(c) = c & 0xF says what it does, slot(c) = c[6:4] names a cell, and
// its high byte c[15:8], read as a signed byte, is an offset off(c) in -128..127.
pub enum Fault { Bad, Odd }

pub struct Pos {
    pub cells: Seq<u8>,
    pub cursor: u16,
}

pub struct Panel {
    pub cells: [u8; 8],
    pub cursor: u16,
}

impl View for Panel {
    type V = Pos;

    open spec fn view(&self) -> Pos {
        Pos { cells: self.cells@, cursor: self.cursor }
    }
}

impl Panel {
    pub open spec fn wf(&self) -> bool {
        self.cells@[7] == 0xFF
    }
}

pub open spec fn kind(c: u16) -> u16 { c & 0xF }

pub open spec fn slot(c: u16) -> u16 { (c >> 4u16) & 7 }

// s16(h): the two's-complement value of the halfword h. wrap16(x): x mod 2^16 as a u16.
pub open spec fn s16(h: u16) -> int {
    if h >= 0x8000 { h - 0x1_0000 } else { h as int }
}

pub open spec fn wrap16(x: int) -> u16 {
    (x % 0x1_0000) as u16
}

pub open spec fn off(c: u16) -> int {
    (c >> 8u16) as int - if c >= 0x8000 { 256int } else { 0int }
}

// stored(s, k, x): s after writing x into cell k; a write to the sentinel cell 7 is ignored.
pub open spec fn stored(s: Seq<u8>, k: u16, x: u8) -> Seq<u8> {
    if k == 7 { s } else { s.update(k as int, x) }
}

// bump(p, k): add 1 to the cursor, unless cell k holds 0: then Fault::Bad and nothing changes.
pub open spec fn bump(p: Pos, k: u16) -> Result<Pos, Fault> {
    if p.cells[k as int] == 0 {
        Err(Fault::Bad)
    } else {
        Ok(Pos { cells: p.cells, cursor: wrap16(p.cursor + 1) })
    }
}

// apply(p, c): kind 1 "put" writes the high byte into cell slot(c); kind 2 "hop" moves the
// cursor by off(c), keeping the old cursor's low byte in cell slot(c), and faults Odd on an
// odd target; every other kind is Bad.
pub open spec fn put_arm(p: Pos, c: u16) -> Result<Pos, Fault> {
    Ok(Pos { cells: stored(p.cells, slot(c), (c >> 8u16) as u8), cursor: p.cursor })
}

pub open spec fn hop_arm(p: Pos, c: u16) -> Result<Pos, Fault> {
    let t = wrap16(p.cursor + off(c));
    if t % 2 != 0 {
        Err(Fault::Odd)
    } else {
        Ok(Pos { cells: stored(p.cells, slot(c), (p.cursor & 0xFF) as u8), cursor: t })
    }
}

pub open spec fn apply(p: Pos, c: u16) -> Result<Pos, Fault> {
    if kind(c) == 1 {
        put_arm(p, c)
    } else if kind(c) == 2 {
        hop_arm(p, c)
    } else {
        Err(Fault::Bad)
    }
}

// ==== Part R ==================================================================================

impl Panel {

// R1 · a bit-vector range fact `assert((c >> 4u16) & 7u16 < 8u16) by (bit_vector);` changes the
// CONTEXT: afterwards the masked field is known to be below 8. An array read `a[k]` adds the GOAL
// `k < a.len()`, and outside bit_vector `&` has no arithmetic meaning, so without the fact the
// field could be anything. Write the fact on the same expression the code uses.
fn r1_read(&self, c: u16) -> (r: u8)
    ensures
        r == self.cells@[slot(c) as int],
{
    let k = (c >> 4) & 7;
    // ? assert(k < 8);
    assert((c >> 4u16) & 7u16 < 8u16) by (bit_vector);  // ◀ R1
    self.cells[k as usize]
}

// R2 · a `wf` predicate in `requires old(self).wf()` and `ensures final(self).wf()` changes
// the CONTEXT and the GOAL LIST: the method may assume the invariant of the value it is handed,
// and must give it back. A guarded element write (`if k != 7 { self.cells[k] = x; }`) keeps it;
// on the path that skips the write, the goal is just the old invariant, which only the requires
// supplies.
fn r2_store(&mut self, k: u16, x: u8)
    requires
        old(self).wf(),  // ◀ R2
        k < 8,
    ensures
        final(self).wf(),
        final(self).cells@ == stored(old(self).cells@, k, x),
{
    // ? self.cells[k as usize] = x;
    if k != 7 {
        self.cells[k as usize] = x;
    }
}

// R3 · an early `return Err(..)` before any write changes the GOAL at that return: the ensures
// `match spec { Ok(p) => r is Ok && final(self)@ == p, Err(f) => r == Err(f) && final(self)@ ==
// old(self)@ }` asks that a fault return exactly the spec's error and leave the state as it
// was (a precise fault). Checking first and writing after is what makes the Err arm hold.
fn r3_bump(&mut self, k: u16) -> (r: Result<(), Fault>)
    requires
        k < 8,
    ensures
        match bump(old(self)@, k) {
            Ok(p) => r is Ok && final(self)@ == p,
            Err(f) => r == Err::<(), Fault>(f) && final(self)@ == old(self)@,
        },
{
    // ? self.cursor = self.cursor.wrapping_add(1);
    if self.cells[k as usize] == 0 {
        return Err(Fault::Bad);  // ◀ R3
    }
    self.cursor = self.cursor.wrapping_add(1);
    Ok(())
}

// R4 · an extra `requires kind(c) == 1` on a helper changes the CONTEXT: in the helper, the
// spec fn apply reduces to the one arm that kind selects, and the others are never looked at.
// That keeps each helper's proof small. Without it, the helper must also be right for every
// other kind.
fn r4_put(&mut self, c: u16) -> (r: Result<(), Fault>)
    requires
        old(self).wf(),
        kind(c) == 1,  // ◀ R4
    ensures
        final(self).wf(),
        match apply(old(self)@, c) {
            Ok(p) => r is Ok && final(self)@ == p,
            Err(f) => r == Err::<(), Fault>(f) && final(self)@ == old(self)@,
        },
{
    let k = (c >> 4) & 7;
    assert((c >> 4u16) & 7u16 < 8u16) by (bit_vector);
    if k != 7 {
        self.cells[k as usize] = (c >> 8) as u8;
    }
    Ok(())
}

}

// R5 · a decoded offset d: u16 with `s16(d) == off(c)` changes the GOAL of a target
// computation: `p.wrapping_add(d)` is `wrap16(p + d)`, and `wrap16(p + s16(d))` is the same value
// (s16(d) and d differ by 0 or 2^16), so the int-level target `wrap16(p + off(c))` needs only
// the decoder fact, one bit-vector assert whose requires restates d (E111); s16 and off return
// int, and a bit-vector assert may equate such int-valued spec fns. Both probes below
// verify with nothing else: the verifier knows these wrapping facts by itself.
fn r5_target(p: u16, c: u16) -> (t: u16)
    ensures
        t == wrap16(p + off(c)),
{
    let d = ((c as i16) >> 8u16) as u16;
    assert(s16(d) == off(c)) by (bit_vector) requires d == ((c as i16) >> 8u16) as u16;  // ◀ R5
    // ? assert(p.wrapping_add(d) == wrap16(p + d));
    // ? assert(wrap16(p + s16(d)) == wrap16(p + d));
    p.wrapping_add(d)
}

// ==== Part W ==================================================================================

impl Panel {

// W1 · R1 + R2 + R3 + R5: kind 2, "hop", as one helper. The cell index is in range (R1); the
// target comes from the decoded offset (R5); an odd target faults before anything is written
// (R3); the old cursor's low byte is read before the cursor moves and stored with a guarded
// write that keeps wf (R2). The requires `kind(c) == 2` leaves only hop_arm (R4).
fn w1_hop(&mut self, c: u16) -> (r: Result<(), Fault>)
    requires
        old(self).wf(),
        kind(c) == 2,
    ensures
        final(self).wf(),
        match apply(old(self)@, c) {
            Ok(p) => r is Ok && final(self)@ == p,
            Err(f) => r == Err::<(), Fault>(f) && final(self)@ == old(self)@,
        },
{
    let k = (c >> 4) & 7;
    assert((c >> 4u16) & 7u16 < 8u16) by (bit_vector);  // ◀ W1
    let p = self.cursor;
    let d = ((c as i16) >> 8u16) as u16;
    assert(s16(d) == off(c)) by (bit_vector) requires d == ((c as i16) >> 8u16) as u16;  // ◀ W1
    let t = p.wrapping_add(d);
    if t % 2 != 0 {
        return Err(Fault::Odd);  // ◀ W1
    }
    if k != 7 {
        self.cells[k as usize] = (p & 0xFF) as u8;
    }
    self.cursor = t;
    Ok(())
}

// W2 · R4: the dispatcher. It tests the kind with the same mask the spec uses, returns each
// helper's result, and returns Fault::Bad for every other kind. Each call's requires
// (`kind(c) == 1`, `kind(c) == 2`) holds on its branch.
fn w2_apply(&mut self, c: u16) -> (r: Result<(), Fault>)
    requires
        old(self).wf(),
    ensures
        final(self).wf(),
        match apply(old(self)@, c) {
            Ok(p) => r is Ok && final(self)@ == p,
            Err(f) => r == Err::<(), Fault>(f) && final(self)@ == old(self)@,
        },
{
    let kd = c & 0xF;
    if kd == 1 {
        return self.r4_put(c);
    }
    if kd == 2 {
        return self.w1_hop(c);  // ◀ W2
    }
    Err(Fault::Bad)
}

}

} // verus!
