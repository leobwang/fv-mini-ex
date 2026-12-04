/* Guide for M260 (ELF PT_LOAD header checks).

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
  - From a terminal: `tools/check-file verus/medium/21_kernel_services/M260_elf_phdr_validation/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M260` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (bookings in a day's timetable
stand in for segments in an address space, hours for pages, DAY for TASK_SIZE).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, u32/u64, Vec and v@,
spec fn, Option), loop isolation (M037 R3), the overflow-safe range check (M250 R1) and an early
return inside a loop (M250 R4).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A booking in a day's timetable: it starts at minute `start` and lasts `len` minutes, and its
// `tags` word has bit QUIET = 1 and bit LOUD = 2. A day has DAY = 1440 minutes. hour_down(x) is
// minute x rounded down to a whole hour, hour_up(x) rounded up.
pub const DAY: u32 = 1440;

pub const QUIET: u32 = 1;

pub const LOUD: u32 = 2;

#[derive(Clone, Copy)]
pub struct Booking {
    pub start: u32,
    pub len: u32,
    pub tags: u32,
}

pub open spec fn hour_down(x: int) -> int {
    x / 60 * 60
}

pub open spec fn hour_up(x: int) -> int {
    (x + 59) / 60 * 60
}

// ==== Part R ==================================================================================

// R1 · `let b = v[i];` on a `#[derive(Clone, Copy)]` struct changes the CONTEXT: b is a copy of
// the element, so b == v@[i] is known, and every field of b is the field of v@[i]. Reading the
// element once and testing its fields keeps the body short. The index needs i < v.len(), which
// a for loop over 0..v.len() gives by itself.
fn r1_is_long(v: &Vec<Booking>, i: usize) -> (ok: bool)
    requires
        i < v.len(),
    ensures
        ok == (v[i as int].len >= 60),
{
    let b = v[i];
    // ? assert(b == v@[i as int]);
    // ? assert(b.len == v[i as int].len);
    b.len >= 60
}

// R2 · an ordering invariant over all pairs, `forall|a, b| 0 <= a < b < i ==> v[a] <= v[b]`,
// changes the GOAL LIST: one pass adds the pairs (a, i), and the body checks only the adjacent
// pair (i - 1, i). That is enough: for a < i - 1 the verifier takes the pair (a, i - 1) from the
// invariant and chains it with the adjacent check by itself. The `return false` needs no step
// either: its `!forall` goal finds the pair (i - 1, i), whose terms the test just mentioned.
fn r2_rising(v: &Vec<u32>) -> (ok: bool)
    ensures
        ok <==> forall|a: int, b: int| 0 <= a < b < v.len() ==> v[a] <= v[b],
{
    if v.len() == 0 {
        return true;
    }
    for i in 1..v.len()
        invariant
            forall|a: int, b: int| 0 <= a < b < i ==> v[a] <= v[b],  // ◀ R2
    {
        if v[i] < v[i - 1] {
            return false;
        }
        // ? assert(forall|a: int| 0 <= a < i ==> v[a] <= v[i as int]);
    }
    true
}

// R3 · a previous-value variable `prev` changes the CONTEXT only through its invariant: the loop
// forgets what prev was set to. It needs two cases: i > 0 says prev is the element checked last,
// and i == 0 says what it was before the first pass. Without the i == 0 case, prev is an unknown
// u32 in the first pass, so a `return false` taken there has no witness.
fn r3_rising_prev(v: &Vec<u32>) -> (ok: bool)
    ensures
        ok <==> forall|a: int, b: int| 0 <= a < b < v.len() ==> v[a] <= v[b],
{
    let mut prev: u32 = 0;
    for i in 0..v.len()
        invariant
            forall|a: int, b: int| 0 <= a < b < i ==> v[a] <= v[b],
            i == 0 ==> prev == 0,  // ◀ R3
            i > 0 ==> prev == v[i - 1],  // ◀ R3
    {
        if v[i] < prev {
            return false;
        }
        prev = v[i];
    }
    true
}

// R4 · `assert(c == F) by (bit_vector) requires c == G;` changes the CONTEXT: it bridges two
// forms of a flag test. The ordinary solver treats `&` as an unknown function, so the mask test
// `f & 3 == 3` and the two-bit test `f & LOUD != 0 && f & QUIET != 0` are unrelated to it. The
// bit-vector solver sees only the assert and its `requires`, so restate what c is there. It also
// cannot read a struct field: copy the field into a local (`let f = b.tags;`) first.
fn r4_clash(b: Booking) -> (c: bool)
    ensures
        c == (b.tags & LOUD != 0 && b.tags & QUIET != 0),
{
    let f = b.tags;
    let c = f & 3 == 3;
    // ? assert(c == (f & LOUD != 0 && f & QUIET != 0));
    assert(c == (f & LOUD != 0 && f & QUIET != 0)) by (bit_vector) requires c == (f & 3 == 3);  // ◀ R4
    c
}

// R5 · a bound tested BEFORE a round-up changes the GOAL LIST: exec `(x + 59) / 60 * 60` adds an
// overflow goal for `x + 59`, which fails for an arbitrary u32. After `if x > DAY { return …; }`
// the verifier knows x <= DAY, so the sum fits, and the exec value equals hour_up(x): exec `/` and
// `*` by literals mean the same as in spec code.
fn r5_hour_end(x: u32) -> (r: Option<u32>)
    ensures
        r matches Some(e) ==> e == hour_up(x as int),
        x <= DAY ==> r is Some,
{
    // ? let bad: u32 = (x + 59) / 60 * 60;
    if x > DAY { return None; }  // ◀ R5
    Some((x + 59) / 60 * 60)
}

// R6 · `/` and `%` by a literal add facts to the CONTEXT by themselves: for a literal 60 the
// verifier knows x == 60 * (x / 60) + x % 60 and 0 <= x % 60 < 60. So rounding down never goes
// up, rounding up lands on a multiple of 60, and comparing x with a multiple of 60 is the same as
// comparing hour_down(x). By a variable divisor d none of this is known (it needs a lemma from
// vstd::arithmetic::div_mod).
proof fn r6_blocks(x: int, e: int, d: int)
    requires
        x >= 0,
        e >= 0,
        d > 0,
{
    // ? assert(hour_down(x) <= x);
    // ? assert(x <= hour_up(x));
    // ? assert(hour_up(e) % 60 == 0);
    // ? assert(x >= hour_up(e) <==> hour_down(x) >= hour_up(e));
    // ? assert(x / d * d <= x);
}

// ==== Part W ==================================================================================

// W1 · M250 R1 + R1 + R5: the hour-rounded end of a booking, or None when it runs past the day.
//   start + len > DAY is tested without adding (M250 R1); only then is the rounded end computed
//   (R5), from fields read off the copied booking (R1).
fn w1_block_end(v: &Vec<Booking>, i: usize) -> (r: Option<u32>)
    requires
        i < v.len(),
    ensures
        r is None <==> v[i as int].start + v[i as int].len > DAY,
        r matches Some(e) ==> e == hour_up(v[i as int].start + v[i as int].len),
{
    let b = v[i];
    if b.len > DAY || b.start > DAY - b.len { return None; }  // ◀ W1
    Some((b.start + b.len + 59) / 60 * 60)
}

} // verus!
