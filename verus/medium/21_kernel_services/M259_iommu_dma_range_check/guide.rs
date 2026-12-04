/* Guide for M259 (IOMMU: DMA reaches only mapped pages).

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
  - From a terminal: `tools/check-file verus/medium/21_kernel_services/M259_iommu_dma_range_check/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M259` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a room timetable stands in for
the IOMMU table: hours for pages, minutes for byte addresses, rooms for frames, flags for perms,
ticks for the lookup counter).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, u32/u64, Vec and v@,
spec fn, Option and match), and M250's overflow-safe range check and restated loop bound.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A day's room timetable. Minute m of the day lies in hour m / HOUR, at minute m % HOUR of that
// hour. hours[h] is Some((room, flags)) when hour h is booked in room `room`, and None when it is
// free. Flag bit OPEN = 1: the room is unlocked.
pub const HOUR: u32 = 60;

pub const NHOURS: u32 = 24;

pub const OPEN: u8 = 1;

// open_at(hours, m): minute m lies in a booked hour whose room is unlocked.
pub open spec fn open_at(hours: Seq<Option<(u32, u8)>>, m: int) -> bool {
    let h = m / (HOUR as int);
    0 <= m && h < hours.len() && hours[h] is Some && (hours[h]->0).1 & OPEN == OPEN
}

// hour_open is the exec getter for a whole hour: it answers for the hour's first minute.
fn hour_open(hours: &Vec<Option<(u32, u8)>>, h: u32) -> (r: bool)
    requires
        h < hours.len(),
    ensures
        r == open_at(hours@, h * HOUR),
{
    match hours[h as usize] {
        Some((_, f)) => f & OPEN == OPEN,
        None => false,
    }
}

// ==== Part R ==================================================================================

// R1 · exec `m / HOUR` and `m % HOUR` by a constant change the CONTEXT: the verifier knows
// m == HOUR * (m / HOUR) + m % HOUR and 0 <= m % HOUR < HOUR, and neither can overflow. Nothing
// bounds the block number m / HOUR, so it indexes a table only after a test.
fn r1_entry(hours: &Vec<Option<(u32, u8)>>, m: u32) -> (r: Option<(u32, u8)>)
    requires
        hours.len() == NHOURS,
    ensures
        m / HOUR < NHOURS ==> r == hours@[(m / HOUR) as int],
        m / HOUR >= NHOURS ==> r is None,
{
    let h = m / HOUR;
    // ? assert(m == HOUR * h + m % HOUR);
    // ? assert(h < NHOURS);
    if h >= NHOURS { return None; }  // ◀ R1
    hours[h as usize]
}

// R2 · a `forall` in `requires` about table entries changes the CONTEXT at the entry read: the
// read mentions hours@[h], which is the forall's trigger, so the bound on that entry's room is
// known, and room * HOUR + k cannot overflow.
fn r2_room_code(hours: &Vec<Option<(u32, u8)>>, h: u32, k: u32) -> (r: Option<u32>)
    requires
        hours.len() == NHOURS,
        h < NHOURS,
        k < HOUR,
        forall|i: int| 0 <= i < NHOURS && (#[trigger] hours@[i]) is Some ==> (hours@[i]->0).0 < 100,  // ◀ R2
    ensures
        r is Some <==> hours@[h as int] is Some,
        r is Some ==> r->0 == (hours@[h as int]->0).0 * HOUR + k,
{
    match hours[h as usize] {
        Some((room, _)) => {
            // ? assert(room < 100);
            Some(room * HOUR + k)
        },
        None => None,
    }
}

// R3 · a ghost counter `ticks: &mut Ghost<nat>` changes the GOAL LIST: an ensures about
// final(ticks)@ is a goal at every exit, so the tick `*ticks = Ghost(ticks@ + 1);` must run
// before each return. In a loop that ticks once per pass, ticks@ is forgotten like every other
// variable the body changes, so an invariant counts the passes. old(ticks)@ is the value at the
// function's start. The counter is ghost: it costs nothing at run time, and exec code cannot read
// it.
fn r3_count_booked(hours: &Vec<Option<(u32, u8)>>, ticks: &mut Ghost<nat>) -> (n: u32)
    requires
        hours.len() == NHOURS,
    ensures
        final(ticks)@ == old(ticks)@ + NHOURS,
        n <= NHOURS,
{
    let mut n: u32 = 0;
    for h in 0..NHOURS
        invariant
            hours.len() == NHOURS,
            n <= h,
            ticks@ == old(ticks)@ + h,  // ◀ R3
    {
        // ? assert(ticks@ == old(ticks)@);
        *ticks = Ghost(ticks@ + 1);  // ◀ R3
        if hours[h as usize].is_some() {
            n = n + 1;
        }
    }
    n
}

// R4 · returning false against `r <==> forall|m| s <= m < s + d ==> P(m)` changes the GOAL: it
// becomes "some m in the range has !P(m)", and the verifier does not search for that m. Name one
// that is in the range: here the first minute of the range in the closed hour h, the larger of s
// and h * HOUR. h * HOUR may lie below s, and s may lie in an earlier hour.
fn r4_blocked(hours: &Vec<Option<(u32, u8)>>, s: u32, d: u32, h: u32) -> (r: bool)
    requires
        d > 0,
        s / HOUR <= h,
        h * HOUR < s + d,
        !open_at(hours@, h * HOUR),
    ensures
        r <==> forall|m: int| s <= m < s + d ==> #[trigger] open_at(hours@, m),
{
    // ? assert(s <= h * HOUR);
    // ? assert(!open_at(hours@, s as int));
    let ghost w: int = if s > h * HOUR { s as int } else { h * HOUR };
    assert(!open_at(hours@, w));  // ◀ R4
    false
}

// R5 · a loop that checks one hour per pass keeps an invariant over MINUTES, not hours:
// "every minute below hour h's start is open". Checking hour h covers its 60 minutes at once,
// because the verifier knows m / HOUR == h for h * HOUR <= m < h * HOUR + HOUR. Here the
// `return false` needs no witness: h * HOUR is in the range, and the getter mentions it.
fn r5_hours_open(hours: &Vec<Option<(u32, u8)>>, h0: u32, h1: u32) -> (r: bool)
    requires
        h0 <= h1,
        h1 <= hours.len(),
    ensures
        r <==> forall|m: int| h0 * HOUR <= m < h1 * HOUR ==> #[trigger] open_at(hours@, m),
{
    for h in h0..h1
        invariant
            h1 <= hours.len(),
            forall|m: int| h0 * HOUR <= m < h * HOUR ==> #[trigger] open_at(hours@, m),  // ◀ R5
    {
        if !hour_open(hours, h) {
            // ? assert(!open_at(hours@, h * HOUR));
            return false;
        }
    }
    true
}

// R6 · the last block a range [s, s + d) touches is (s + d - 1) / HOUR, the block of its last
// minute; (s + d) / HOUR is one block too far when s + d is a block boundary. It exists only for
// d > 0, and exec `s + d - 1` underflows at s = d = 0, so test d == 0 first.
fn r6_last_hour(s: u32, d: u32) -> (r: u32)
    requires
        s + d <= NHOURS * HOUR,
    ensures
        d > 0 ==> r * HOUR < s + d,
        d > 0 ==> s + d <= r * HOUR + HOUR,
{
    if d == 0 { return 0; }  // ◀ R6
    // ? return (s + d) / HOUR;
    (s + d - 1) / HOUR
}

// ==== Part W ==================================================================================

// W1 · R3 + R1 + R2: the room code of minute m, room * HOUR + m % HOUR, when m's hour is booked
//   and its room is OPEN; None otherwise. Each call ticks once, the early None included (R3);
//   bound the hour before the read (R1); the requires bounds the room at the entry read (R2).
fn w1_room_code(hours: &Vec<Option<(u32, u8)>>, m: u32, ticks: &mut Ghost<nat>) -> (r: Option<u32>)
    requires
        hours.len() == NHOURS,
        forall|i: int| 0 <= i < NHOURS && (#[trigger] hours@[i]) is Some ==> (hours@[i]->0).0 < 100,
    ensures
        final(ticks)@ == old(ticks)@ + 1,
        r is Some <==> open_at(hours@, m as int),
        r is Some ==> r->0 == (hours@[(m / HOUR) as int]->0).0 * HOUR + m % HOUR,
{
    *ticks = Ghost(ticks@ + 1);  // ◀ W1
    let h = m / HOUR;
    if h >= NHOURS { return None; }  // ◀ W1
    match hours[h as usize] {
        Some((room, flags)) => if flags & OPEN == OPEN { Some(room * HOUR + m % HOUR) } else { None },
        None => None,
    }
}

} // verus!
