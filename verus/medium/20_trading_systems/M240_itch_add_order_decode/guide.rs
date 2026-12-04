/* Guide for M240 (Bounds-checked ITCH Add Order decode).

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
  - From a terminal: `tools/check-file verus/medium/20_trading_systems/M240_itch_add_order_decode/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M240` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no Add Order, no big-endian
fold).
Assumed: Verus basics (fn, requires/ensures, if/else, u8/u32/usize, slices and s@, Seq,
spec fn, proof fn, Option, structs and enums).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// dec(s) = the number the digits s spell in base 10, most significant digit first (0 for no
// digits). Like most recursive spec fns on sequences it peels off the LAST element: dec(s) is
// defined from dec(s.drop_last()).
spec fn dec(s: Seq<u8>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { dec(s.drop_last()) * 10 + s.last() }
}

// A two-field record for Part W: a direction byte b'U' (up) or b'D' (down), then a size written
// as 3 base-10 digits.
struct Tick {
    up: bool,
    size: u32,
}

spec fn spec_tick(s: Seq<u8>) -> Option<Tick> {
    if s.len() >= 4 && (s[0] == b'U' || s[0] == b'D') {
        Some(Tick { up: s[0] == b'U', size: dec(s.subrange(1, 4)) as u32 })
    } else {
        None
    }
}

// ==== Part R ==================================================================================

// R1 · a bounds check that cannot overflow changes the GOAL LIST: `if at > p.len() || p.len() - at
// < 3 { return None; }`. In exec code `at + 3` is a usize addition with an overflow goal of its
// own, and `p.len() - at` has an underflow goal. The `||` evaluates its right side knowing the
// left side was false, so `p.len() - at` is computed only when at <= p.len(). After the line,
// at + 3 <= p.len() is known, which proves every index below it in bounds.
fn r1_room(p: &[u8], at: usize) -> (r: Option<u8>)
    ensures
        at + 3 > p.len() ==> r is None,
        at + 3 <= p.len() ==> r == Some(p@[at + 2]),
{
    // ? if at + 3 > p.len() { return None; }
    // ? if p.len() - at < 3 || at > p.len() { return None; }
    if at > p.len() || p.len() - at < 3 { return None; }  // ◀ R1
    Some(p[at + 2])
}

// R2 · `if c { return None; }` on a byte that must take one of a few values changes the CONTEXT:
// the code after it knows !c. A result `Some(..)` built after the check is then right only for
// the values the check let through; a byte the spec rejects must reach a `return None`.
fn r2_dir(b: u8) -> (r: Option<bool>)
    ensures
        r == (if b == b'U' { Some(true) } else if b == b'D' { Some(false) } else { None::<bool> }),
{
    if b != b'U' && b != b'D' { return None; }  // ◀ R2
    Some(b == b'U')
}

// R3 · assembling a number from bytes with `* constant` and `+` adds OVERFLOW goals to the GOAL
// LIST, one per operation. Widen each byte first (`b0 as u32`): a u8 is below 256, so
// (b0 as u32) * 65536 is below 2^24 and the whole sum fits. These are linear facts (a variable
// times a literal), so the verifier proves them alone. Multiplying before widening is a u8
// multiplication, with a u8 overflow goal.
fn r3_three_bytes(b0: u8, b1: u8, b2: u8) -> (v: u32)
    ensures
        v == b0 * 65536 + b1 * 256 + b2,
{
    // ? let bad: u32 = (b0 * 2) as u32;
    (b0 as u32) * 65536 + (b1 as u32) * 256 + b2 as u32
}

// R4 · the shift route. `(b0 as u32) << 8 | (b1 as u32)` has no arithmetic meaning for the
// verifier: `<<` and `|` are bit operations. `assert(F) by (bit_vector) requires A;` proves F from
// A alone with the bit-vector solver, and afterwards F (here: the same value as `* 256 +`) is
// known.
fn r4_shift(b0: u8, b1: u8) -> (v: u32)
    ensures
        v == b0 * 256 + b1,
{
    let v: u32 = ((b0 as u32) << 8u32) | (b1 as u32);
    assert(v == (b0 as u32) * 256 + (b1 as u32)) by (bit_vector) requires v == ((b0 as u32) << 8u32) | (b1 as u32);  // ◀ R4
    v
}

// R5 · `reveal_with_fuel(f, k);` changes the CONTEXT: from this line on, the recursive spec fn f
// unfolds up to k levels instead of 1. dec of 3 digits is 3 levels above dec of no digits, and
// that last value (0) is one more unfolding: fuel 4. With the default fuel the verifier knows
// only dec(s) == dec(s.drop_last()) * 10 + s[2].
proof fn r5_fuel(s: Seq<u8>)
    requires
        s.len() == 3,
    ensures
        dec(s) == s[0] * 100 + s[1] * 10 + s[2],
{
    // ? assert(dec(s) == dec(s.drop_last()) * 10 + s[2]);
    // ? assert(dec(s) == s[0] * 100 + s[1] * 10 + s[2]);
    reveal_with_fuel(dec, 4);  // ◀ R5
}

// R6 · `s.subrange(a, b)` is known element by element in the CONTEXT: its length is b - a and
// s.subrange(a, b)[k] == s[a + k]. So a spec about "the bytes from offset at on",
// p@.subrange(at, p.len()), is read in exec code as p[at + k]. Nothing to write.
proof fn r6_subrange(s: Seq<u8>, a: int)
    requires
        0 <= a,
        a + 3 <= s.len(),
    ensures
        s.subrange(a, s.len() as int)[2] == s[a + 2],
{
    // ? assert(s.subrange(a, s.len() as int).len() == s.len() - a);
    // ? assert(s.subrange(a, s.len() as int).subrange(1, 3) == s.subrange(a + 1, a + 3));
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3 + R5 + R6: decode the Tick that starts at byte `at` of p. The bounds check
// (R1), the direction byte (R2), the size from three digits (R3), then fuel for dec (R5) so the
// verifier connects dec(..subrange(1, 4)) with p[at + 1], p[at + 2], p[at + 3] (R6).
fn w1_tick(p: &[u8], at: usize) -> (r: Option<Tick>)
    ensures
        at <= p.len() ==> r == spec_tick(p@.subrange(at as int, p.len() as int)),
{
    if at > p.len() || p.len() - at < 4 { return None; }  // ◀ W1
    if p[at] != b'U' && p[at] != b'D' { return None; }  // ◀ W1
    let size = (p[at + 1] as u32) * 100 + (p[at + 2] as u32) * 10 + p[at + 3] as u32;
    proof { reveal_with_fuel(dec, 4); }  // ◀ W1
    Some(Tick { up: p[at] == b'U', size })
}

} // verus!
