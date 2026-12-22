/* Guide for E151 (Calendar queue: tick pops exactly the due events).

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
  - From a terminal: `tools/check-file verus/easy/E151_timing_wheel_tick/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E151` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects (a rack of trays).
Assumed: Verus basics (fn, proof fn, requires/ensures, forall, u64, usize, Vec and v@), E135
(`&mut self` methods, old(self) and final(self)), E057 (std::mem::swap on two Vecs).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A rack is a Vec of trays, and a tray is a Vec<u8>: rack[k]@ is the content of tray k. The guide
// counts modulo 8 where the exercise counts modulo W.

// ==== Part R ==================================================================================

// R1 · `(x % 8) as usize` changes the CONTEXT: a remainder by 8 is below 8 and fits in usize, so
// the cast is exact and the result is a legal index into 8 entries. The remainder by a literal, or
// by a `const` with a literal value, needs no lemma.
fn r1_index(v: &Vec<u8>, x: u64) -> (b: u8)
    requires
        v.len() == 8,
    ensures
        b == v[(x % 8) as int],
{
    let mut i: usize = 0;
    // ? let bad = v[x as usize];
    i = (x % 8) as usize;  // ◀ R1
    // ? assert(i < v.len());
    v[i]
}

// R2 · `rack[k].push(b)` on a Vec of Vecs changes the GOAL LIST, then the CONTEXT: first
// `k < rack.len()` is a goal; afterwards tray k has b appended, and the verifier also knows that
// the rack has the same length and that every other tray is as before.
fn r2_push_in_tray(rack: &mut Vec<Vec<u8>>, k: usize, b: u8)
    requires
        k < old(rack).len(),  // ◀ R2
    ensures
        final(rack).len() == old(rack).len(),
        final(rack)[k as int]@ == old(rack)[k as int]@.push(b),
        forall|m: int| 0 <= m < old(rack).len() && m != k ==> final(rack)[m] == old(rack)[m],
{
    rack[k].push(b);  // ◀ R2
}

// R3 · `std::mem::swap(&mut tmp, &mut rack[k]);` changes the CONTEXT: tmp gets the whole tray k and
// tray k gets what tmp held, here an empty Vec. The other trays are untouched. This is how a Vec is
// moved out of a Vec: Rust forbids `let tmp = rack[k];`, and a clone leaves the tray full.
fn r3_take_tray(rack: &mut Vec<Vec<u8>>, k: usize) -> (tmp: Vec<u8>)
    requires
        k < old(rack).len(),
    ensures
        tmp@ == old(rack)[k as int]@,
        final(rack)[k as int].len() == 0,
        forall|m: int| 0 <= m < old(rack).len() && m != k ==> final(rack)[m] == old(rack)[m],
{
    let mut tmp: Vec<u8> = Vec::new();
    // ? tmp = rack[k].clone();
    std::mem::swap(&mut tmp, &mut rack[k]);  // ◀ R3
    // ? assert(rack.len() == old(rack).len());
    tmp
}

// R4 · a window one lap wide, `lo <= x < lo + 8`, changes the CONTEXT: 8 consecutive numbers have 8
// different remainders mod 8, so the remainder determines x. Same remainder as lo: x is lo.
// Another remainder: x is later than lo.
proof fn r4_window(x: int, lo: int)
    requires
        lo <= x < lo + 8,  // ◀ R4
    ensures
        x % 8 == lo % 8 ==> x == lo,
        x % 8 != lo % 8 ==> lo + 1 <= x,
{
    // ? assert((lo + 8) % 8 == lo % 8);
    // ? assert(x % 8 == lo % 8);
}

} // verus!
