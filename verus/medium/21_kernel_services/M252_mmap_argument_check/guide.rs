/* Guide for M252 (mmap argument validation).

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
  - From a terminal: `tools/check-file verus/medium/21_kernel_services/M252_mmap_argument_check/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M252` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a warehouse order stands in
for the mapping: shelves of 16 slots for pages, order options for prot, CAP for TASK_SIZE).
Assumed: Verus basics (fn, requires/ensures, u32/u64, spec fn, Option and Result, enums,
`ensures match r { … }`) and M250's overflow-safe range check.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A warehouse stores an order of n items on whole shelves of 16 slots each, so it reserves
// shelf_round(n) slots: n rounded up to a multiple of 16, over int. An order carries option bits
// GIFT, EXPRESS and COLD; any other bit is invalid. The warehouse has CAP slots, numbered from 0.
// A refusal is Invalid (bad request) or NoRoom (it does not fit).
pub const CAP: u32 = 50_000;

pub const GIFT: u32 = 0x1;
pub const EXPRESS: u32 = 0x2;
pub const COLD: u32 = 0x4;

pub enum Refuse {
    Invalid,
    NoRoom,
}

pub open spec fn shelf_round(n: u32) -> int {
    ((n + 15) / 16) * 16
}

// The first refusal for an order of n items with options opts, in this order.
pub open spec fn refusal(n: u32, opts: u32) -> Option<Refuse> {
    if opts & !(GIFT | EXPRESS | COLD) != 0 {
        Some(Refuse::Invalid)
    } else if n > 1000 {
        Some(Refuse::NoRoom)
    } else {
        None
    }
}

// ==== Part R ==================================================================================

// R1 · a precedence spec fn returning Option<E>, with `ensures match r { Err(e) => f(..) ==
// Some(e), Ok(..) => f(..) is None … }`, changes the GOAL LIST: each `return Err(e)` must show
// that e is the FIRST error, so every earlier test must already have passed on that path. Exec
// code tests in the spec's order, one early return per branch. Both tests below can hold at
// once (bad options and n > 1000), so their order matters.
fn r1_first_refusal(n: u32, opts: u32) -> (r: Result<u32, Refuse>)
    ensures
        match r {
            Err(e) => refusal(n, opts) == Some(e),
            Ok(m) => refusal(n, opts) is None && m == n,
        },
{
    // ? if n > 1000 { return Err(Refuse::NoRoom); }
    if opts & !(GIFT | EXPRESS | COLD) != 0 { return Err(Refuse::Invalid); }  // ◀ R1
    if n > 1000 { return Err(Refuse::NoRoom); }
    Ok(n)
}

// R2 · `&`, `|` and `!` on machine integers are unknown functions to the ordinary solver, even
// on named constants with known values: it does not know GIFT | EXPRESS | COLD == 7. Writing the
// spec's own text in exec code matches it term for term. A different but equal form needs a
// bit-vector assert, which does know the constants' values.
fn r2_opts_ok(o: u32) -> (b: bool)
    ensures
        b == (o & !(GIFT | EXPRESS | COLD) == 0),
{
    // ? assert(GIFT | EXPRESS | COLD == 7);
    // ? assert(GIFT | EXPRESS | COLD == 7) by (bit_vector);
    assert((o & !(GIFT | EXPRESS | COLD) == 0) <==> o <= 7) by (bit_vector);  // ◀ R2
    o <= 7
}

// R3 · `assert(r == up / 16 * 16 && r & 15 == 0) by (bit_vector) requires r == up & !15u32;`
// changes the CONTEXT: after it, the mask result r is known in both forms, in terms of `/` and
// `*` (which the ordinary solver reasons about; shelf_round is written that way) and as the mask
// test r & 15 == 0 (whole shelves, the form callers test). The ordinary solver cannot get from
// one form to the other. The bit-vector solver sees only the assert's own `requires`, so the
// requires says what r is. Spec code computes `n + 15` in int, and `&` has no meaning on int:
// name the exec sum (`let up = n + 15;`) and mask that.
fn r3_round(n: u32) -> (r: u32)
    requires
        n <= 0xFFFF_FFF0,
    ensures
        r == shelf_round(n),
        r & 15 == 0,
{
    let up = n + 15;
    let r = up & !15u32;
    // ? assert(r == up / 16 * 16);
    // ? assert(r & 15 == 0);
    // ? assert(r == up / 16 * 16 && r & 15 == 0) by (bit_vector);
    assert(r == up / 16 * 16 && r & 15 == 0) by (bit_vector) requires r == up & !15u32;  // ◀ R3
    r
}

// R4 · a round-up overflow guard changes the GOAL LIST: `n + 15` on u32 adds the goal
// n + 15 < 2^32. 0xFFFF_FFF0 is the largest multiple of 16 in u32, so shelf_round(n) fits
// exactly when n <= 0xFFFF_FFF0. Testing n against that literal both makes `n + 15` safe and
// decides the spec's int test `shelf_round(n) > u32::MAX`: division by a literal is something
// the verifier handles by itself.
fn r4_shelves(n: u32) -> (r: Option<u32>)
    ensures
        r is None <==> shelf_round(n) > u32::MAX,
        r matches Some(k) ==> k == (n + 15) / 16,
{
    // ? if n > 0xFFFF_FFEF { return None; }
    if n > 0xFFFF_FFF0 { return None; }  // ◀ R4
    Some((n + 15) / 16)
}

// ==== Part W ==================================================================================

// The refusals for reserving shelves for n items from slot start, in this order.
pub open spec fn reserve_refusal(start: u32, n: u32, opts: u32) -> Option<Refuse> {
    if opts & !(GIFT | EXPRESS | COLD) != 0 {
        Some(Refuse::Invalid)
    } else if shelf_round(n) > u32::MAX {
        Some(Refuse::NoRoom)
    } else if start + shelf_round(n) > CAP {
        Some(Refuse::NoRoom)
    } else {
        None
    }
}

// W1 · R1 + R2 + R4 + R3 + M250's range check: reserve shelf_round(n) slots from slot start.
//   Tests in the spec's order (R1) with the spec's text (R2); the overflow guard (R4); the mask
//   round-up and its bit-vector bridge (R3); then start + m <= CAP without computing start + m.
fn w1_reserve(start: u32, n: u32, opts: u32) -> (r: Result<u32, Refuse>)
    ensures
        match r {
            Err(e) => reserve_refusal(start, n, opts) == Some(e),
            Ok(m) => reserve_refusal(start, n, opts) is None && m == shelf_round(n) && m & 15 == 0,
        },
{
    if opts & !(GIFT | EXPRESS | COLD) != 0 { return Err(Refuse::Invalid); }
    if n > 0xFFFF_FFF0 { return Err(Refuse::NoRoom); }  // ◀ W1
    let up = n + 15;
    let m = up & !15u32;
    assert(m == up / 16 * 16 && m & 15 == 0) by (bit_vector) requires m == up & !15u32;  // ◀ W1
    // ? if start + m > CAP { return Err(Refuse::NoRoom); }
    if m > CAP || start > CAP - m { return Err(Refuse::NoRoom); }  // ◀ W1
    Ok(m)
}

} // verus!
