/* Guide for M261 (KVM memslot insertion and gfn -> hva).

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
  - From a terminal: `tools/check-file verus/medium/21_kernel_services/M261_kvm_set_memslot/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M261` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a lecture-hall timetable:
bookings stand for memslots, minutes of the week for guest frames and host addresses, and a
booking's lecturer for a second resource that must not be shared).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, loop isolation, an early
return in a loop, Vec and v@, Option, Result, an enum, spec fn, error precedence as a spec fn).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// The timetable of one lecture hall for a week of WEEK minutes. A booking is `periods` lectures
// of 50 minutes back to back from minute `start`, held by lecturer `host`: it holds the minutes
// [start, start + periods * 50). Over int, so nothing overflows in specs.
pub const WEEK: u32 = 10_080;

#[derive(Clone, Copy)]
pub struct Booking {
    pub start: u32,
    pub periods: u32,
    pub host: u32,
}

pub open spec fn end(b: Booking) -> int {
    b.start + b.periods * 50
}

pub open spec fn fits(b: Booking) -> bool {
    end(b) <= WEEK
}

// booking b is running at minute t
pub open spec fn holds(b: Booking, t: int) -> bool {
    b.start <= t < end(b)
}

pub open spec fn clash(a: Booking, b: Booking) -> bool {
    a.start < end(b) && b.start < end(a)
}

// A tidy timetable: every booking fits in the week, and no two bookings clash.
pub open spec fn tidy(s: Seq<Booking>) -> bool {
    &&& forall|i: int| 0 <= i < s.len() ==> fits(s[i])
    &&& forall|i: int, j: int| 0 <= i < j < s.len() ==> !clash(s[i], s[j])
}

pub enum BookErr {
    TooLong,
    Clash,
    Busy,
}

// The first reason a new booking b is refused, or None when it may be added.
pub open spec fn book_err(s: Seq<Booking>, b: Booking) -> Option<BookErr> {
    if !fits(b) {
        Some(BookErr::TooLong)
    } else if exists|k: int| 0 <= k < s.len() && clash(s[k], b) {
        Some(BookErr::Clash)
    } else if exists|k: int| 0 <= k < s.len() && s[k].host == b.host {
        Some(BookErr::Busy)
    } else {
        None
    }
}

// ==== Part R ==================================================================================

// R1 · an exec test of `a + n * K <= LIMIT` with untrusted a and n changes the GOAL LIST: the
// product `n * K` is an overflow goal of its own, before the addition. Bound n first with a
// literal division, `n > LIMIT / K`; after that test fails, n * K <= LIMIT, so `LIMIT - n * K`
// is safe, and `a > LIMIT - n * K` is the test without the addition (M250's range check).
fn r1_fits(b: Booking) -> (r: bool)
    ensures
        r <==> fits(b),
{
    // ? let bad: bool = b.start + b.periods * 50 <= WEEK;
    if b.periods > WEEK / 50 { return false; }  // ◀ R1
    b.start <= WEEK - b.periods * 50
}

// R2 · a table predicate in the loop invariant changes the CONTEXT inside the loop. The
// `requires tidy(v@)` is forgotten there (loop isolation), and with it every bound on the entries.
// Restated, its forall fires at the entry the body reads: after `let b = v[i];` the verifier knows
// fits(v[i]), so `b.start + b.periods * 50` cannot overflow.
fn r2_latest_end(v: &Vec<Booking>) -> (m: u32)
    requires
        tidy(v@),
    ensures
        forall|k: int| 0 <= k < v.len() ==> end(v[k]) <= m,
{
    let mut m: u32 = 0;
    for i in 0..v.len()
        invariant
            tidy(v@),  // ◀ R2
            forall|k: int| 0 <= k < i ==> end(v[k]) <= m,
    {
        let b = v[i];
        // ? assert(fits(v[i as int]));
        let e = b.start + b.periods * 50;
        if e > m {
            m = e;
        }
    }
    m
}

// R3 · two scans in a row change the CONTEXT of the second: what the first loop proved (its
// invariant at i = v.len()) is known after it, but not inside the next loop (loop isolation).
// With errors in a frozen order (`exists` in the spec fn), a return in the second scan needs "the
// first scan found nothing" to rule out the earlier error, so restate it in the second invariant.
fn r3_two_scans(v: &Vec<Booking>, b: Booking) -> (r: Result<(), BookErr>)
    requires
        fits(b),
        tidy(v@),
    ensures
        r matches Err(e) ==> book_err(v@, b) == Some(e),
        r is Ok ==> book_err(v@, b) is None,
{
    for i in 0..v.len()
        invariant
            fits(b),
            tidy(v@),
            forall|k: int| 0 <= k < i ==> !clash(v[k], b),
    {
        let c = v[i];
        if c.start < b.start + b.periods * 50 && b.start < c.start + c.periods * 50 {
            return Err(BookErr::Clash);
        }
    }
    // ? assert(forall|k: int| 0 <= k < v.len() ==> !clash(v[k], b));
    for i in 0..v.len()
        invariant
            fits(b),
            forall|k: int| 0 <= k < v.len() ==> !clash(v[k], b),  // ◀ R3
            forall|k: int| 0 <= k < i ==> v[k].host != b.host,
    {
        if v[i].host == b.host {
            return Err(BookErr::Busy);
        }
    }
    Ok(())
}

// R4 · `v.push(b)` on a `&mut Vec` changes the CONTEXT: final(v)@ == old(v)@.push(b). A pairwise
// predicate such as tidy then holds for the longer sequence by itself, with no proof steps, once b
// is known to be compatible with every old entry: b fits, and b clashes with none of them. Pairs
// of old entries are as before; pairs with b are the new facts.
fn r4_append(v: &mut Vec<Booking>, b: Booking)
    requires
        tidy(old(v)@),
        fits(b),
        forall|k: int| 0 <= k < old(v).len() ==> !clash(old(v)[k], b),  // ◀ R4
    ensures
        tidy(final(v)@),
        final(v)@ == old(v)@.push(b),
{
    v.push(b);
    // ? assert(tidy(v@));
}

// ==== Part W ==================================================================================

// W1 · R2 + a not-found invariant (M253 R4): which booking holds minute t, and which of its
//   lectures (0, 1, ...) is running then. `t - b.start` is computed only on the right of `&&`,
//   after `b.start <= t` (M250); `* 50` is safe because R2's restated tidy gives fits(v[i]). The
//   Some clause's `exists` needs no step: its trigger is `v[k]`, and the body has read v[i].
fn w1_lecture_at(v: &Vec<Booking>, t: u32) -> (r: Option<u32>)
    requires
        tidy(v@),
    ensures
        r matches Some(p) ==> exists|k: int|
            0 <= k < v.len() && holds(v[k], t as int) && p == (t - v[k].start) / 50,
        r is None ==> forall|k: int| 0 <= k < v.len() ==> !holds(v[k], t as int),
{
    for i in 0..v.len()
        invariant
            tidy(v@),  // ◀ W1
            forall|k: int| 0 <= k < i ==> !holds(v[k], t as int),  // ◀ W1
    {
        let b = v[i];
        if b.start <= t && t - b.start < b.periods * 50 {
            // ? assert(holds(v[i as int], t as int));
            return Some((t - b.start) / 50);
        }
    }
    None
}

} // verus!
