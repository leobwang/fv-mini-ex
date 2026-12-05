/* Guide for E116 (Little-endian page header field).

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
  - From a terminal: `tools/check-file verus/easy/E116_le16_header_field/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E116` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects (a byte of a page,
the end of a slot directory, a value split into hundreds, a one-byte flag), never a 16-bit field.
Part W: entries combined, on objects that are not the exercise's (two decimal digits).
Assumed: Verus basics (fn, requires/ensures, u8/u16/usize, Vec and v@, spec fn), E025 (v.set,
old(v)/final(v)) and E044 (narrowing casts).
*/
use vstd::prelude::*;

verus! {

// ==== Part R ==================================================================================

// R1 · `v[i]` on a Vec adds a GOAL: i < v.len() ("precondition not satisfied", pointing into
// std_specs/vec.rs). Afterwards the byte read is v@[i]. An exec index such as `i + 1` is itself
// exec arithmetic, with its own overflow goal; a `requires` that bounds i + 1 by v.len() settles
// both, since v.len() is a usize.
fn r1_next_byte(v: &Vec<u8>, i: usize) -> (b: u8)
    requires
        i + 1 < v.len(),  // ◀ R1
    ensures
        b == v[i + 1],
{
    // ? let y = v[i + 2];
    v[i + 1]
}

// R2 · a widening cast `b as u16` changes the CONTEXT exactly: `b as u16 == b`, so b's range
// (at most 255) is still known, and arithmetic done in u16 has room. A slotted page with n slots
// of 4 bytes after a 4-byte header has its slot directory end at byte 4 + 4 * n. In u8 that sum
// can overflow; widened first it cannot.
fn r2_dir_end(n: u8) -> (e: u16)
    ensures
        e == 4 + 4 * n,
{
    // ? assert((n as u16) <= 255);
    // ? let bad: u8 = 4 * n;
    4 + 4 * (n as u16)
}

// R3 · `/` and `%` by a literal change the CONTEXT: x == 100 * (x / 100) + x % 100 and
// 0 <= x % 100 < 100 are known, and a bound on x gives a bound on x / 100. A narrowing cast
// `e as u8` is exact only where e is known to fit (E044), so `(x % 100) as u8` is exact, and
// `(x / 100) as u8` is exact once x / 100 < 256, which here comes from x < 25600.
fn r3_split100(x: u16) -> (r: (u8, u8))
    requires
        x < 25600,  // ◀ R3
    ensures
        100 * r.0 + r.1 == x,
{
    // ? assert(x / 100 < 256);
    // ? assert((x as u8) == x % 256);
    ((x / 100) as u8, (x % 100) as u8)
}

// R4 · `v.set(i, b)` on a `&mut Vec` adds the GOAL i < v.len(), then changes the CONTEXT:
// v@ is the previous v@ with entry i replaced by b, the same length, every other entry unchanged.
// In `ensures`, old(v) is v at the start and final(v) is v at the return.
fn r4_set_flag(v: &mut Vec<u8>, i: usize)
    requires
        i < old(v).len(),
    ensures
        final(v).len() == old(v).len(),
        final(v)[i as int] == 1,
{
    v.set(i, 1);  // ◀ R4
    // ? assert(v@ =~= old(v)@.update(i as int, 1));
}

// R5 · a FRAME clause `forall|k: int| 0 <= k < old(v).len() && k != i ==> final(v)[k] == old(v)[k]`
// adds a GOAL to the function that states it (v.set proves it with no step: R4) and changes the
// CONTEXT of every caller. After a call f(&mut v) a caller knows about v only what f's ensures
// say, so without the frame clause a second call forgets the byte the first call wrote.
fn r5_put(v: &mut Vec<u8>, i: usize, b: u8)
    requires
        i < old(v).len(),
    ensures
        final(v).len() == old(v).len(),
        final(v)[i as int] == b,
        forall|k: int| 0 <= k < old(v).len() && k != i ==> final(v)[k] == old(v)[k],  // ◀ R5
{
    v.set(i, b);
}

fn r5_caller(v: &mut Vec<u8>)
    requires
        old(v).len() == 8,
    ensures
        final(v)[0] == 7,
        final(v)[5] == 9,
{
    r5_put(v, 0, 7);
    r5_put(v, 5, 9);
    // ? assert(v[3] == old(v)[3]);
}

// ==== Part W ==================================================================================

// W1 · R3 + R4 + R5: store x < 100 as two decimal digits, tens at byte i and ones at byte i + 1
// (as a real-time clock chip stores minutes), leaving every other byte alone.
//   the tens digit x / 10 and the ones digit x % 10 both fit in u8 (R3); one set each (R4);
//   the frame clause holds because each set changes only its own byte (R5).
fn w1_put_digits(v: &mut Vec<u8>, i: usize, x: u16)
    requires
        i + 1 < old(v).len(),
        x < 100,
    ensures
        final(v).len() == old(v).len(),
        10 * final(v)[i as int] + final(v)[i + 1] == x,
        forall|k: int| 0 <= k < old(v).len() && k != i && k != i + 1 ==> final(v)[k] == old(v)[k],
{
    v.set(i, (x / 10) as u8);  // ◀ W1
    v.set(i + 1, (x % 10) as u8);  // ◀ W1
}

} // verus!
