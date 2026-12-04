/* Guide for M247 (Fee accrual with remainder carry).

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
  - From a terminal: `tools/check-file verus/medium/20_trading_systems/M247_fee_accrual_with_carry/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M247` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no fills, fees or rates).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, u32/u64/u128, Vec and
v@, tuples, spec fn, proof fn, ghost variables, &mut with old/final), and M037's prefix unfolding.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// area(s) = the total area of the rectangles s, each a pair (width, height). Like most recursive
// spec fns on sequences it peels off the LAST element.
spec fn area(rs: Seq<(u16, u16)>) -> int
    decreases rs.len(),
{
    if rs.len() == 0 { 0 } else { area(rs.drop_last()) + rs.last().0 * rs.last().1 }
}

// For Part W: total(s) = the total of durations s in milliseconds, and whole(s) = the total of
// the whole seconds s reported so far.
spec fn total(ds: Seq<u32>) -> int
    decreases ds.len(),
{
    if ds.len() == 0 { 0 } else { total(ds.drop_last()) + ds.last() }
}

spec fn whole(ws: Seq<u64>) -> int
    decreases ws.len(),
{
    if ws.len() == 0 { 0 } else { whole(ws.drop_last()) + ws.last() }
}

// ==== Part R ==================================================================================

// R1 · `assert(w * h <= K * K) by (nonlinear_arith);` changes the GOAL, then the CONTEXT. The
// exec product of two variables, `(w as u128) * (h as u128)`, has an overflow goal that the
// verifier does not prove from the bounds of w and h: it does not multiply bounds, even when the
// product is far below 2^128. nonlinear_arith proves the bound (it knows each machine-typed
// variable's range, here w, h < 2^32), and afterwards the bound is known.
fn r1_area(w: u32, h: u32) -> (a: u128)
    ensures
        a == w * h,
{
    // ? assert(w * h <= 0xFFFF_FFFF * 0xFFFF_FFFF);
    assert(w * h <= 0xFFFF_FFFF * 0xFFFF_FFFF) by (nonlinear_arith);  // ◀ R1
    (w as u128) * (h as u128)
}

// R2 · `assert(F) by (nonlinear_arith) requires A;` changes the GOAL LIST: each A is first a goal
// here, then nonlinear_arith proves F from A and the type ranges only. The function's requires
// are NOT visible inside it, so a bound such as r <= 1000 has to be passed in as A.
fn r2_scaled(r: u64, a: u128) -> (y: u128)
    requires
        r <= 1000,
        a <= 0xFFFF_FFFF_FFFF_FFFF,
    ensures
        y == r * a,
{
    // ? assert(r * a <= 1000 * a) by (nonlinear_arith);
    assert(r * a <= 1000 * a) by (nonlinear_arith) requires r <= 1000;  // ◀ R2
    (r as u128) * a
}

// R3 · `assert(r * (a + b) == r * a + r * b) by (nonlinear_arith);` changes the CONTEXT. A product
// of two variables in spec code is an opaque term for the verifier: it does not distribute it over
// a sum. When a total grows by b, a scaled total r * (a + b) has to be split by hand.
proof fn r3_distribute(r: int, a: int, b: int)
    ensures
        r * (a + b) == r * a + r * b,
{
    assert(r * (a + b) == r * a + r * b) by (nonlinear_arith);  // ◀ R3
}

// R4 · `/` and `%` by a LITERAL are known in the CONTEXT: t == 1000 * (t / 1000) + t % 1000 and
// 0 <= t % 1000 < 1000, in exec and spec code alike. So q * 1000 + c == x with 0 <= c < 1000 is
// enough to know q == x / 1000 and c == x % 1000: nothing to write. By a VARIABLE d > 0 the same
// conclusion is unknown.
fn r4_divmod(t: u64) -> (r: (u64, u64))
    ensures
        r.0 * 1000 + r.1 == t,
        r.1 < 1000,
{
    // ? assert(t == 1000 * (t / 1000) + t % 1000);
    (t / 1000, t % 1000)
}

proof fn r4_floor(q: int, c: int, x: int)
    requires
        q * 1000 + c == x,
        0 <= c < 1000,
{
    // ? assert(q == x / 1000 && c == x % 1000);
}

proof fn r4_by_variable(q: int, c: int, d: int)
    requires
        q >= 0,
        0 <= c < d,
{
    // ? assert((q * d + c) / d == q);
}

// R5 · a narrowing cast `e as u64` (from u128) is known in the CONTEXT to equal e only where the
// verifier knows that e fits in u64. Otherwise its value is unknown (not e % 2^64). There is no
// overflow error at the cast; the failure shows up at the clause that uses the value.
fn r5_narrow(t: u128) -> (q: u64)
    requires
        t < 1000 * 0x1_0000_0000_0000_0000,
    ensures
        q == t / 1000,
{
    // ? assert((t / 1000) as u64 == t / 1000);
    // ? assert(t as u64 == t);
    (t / 1000) as u64
}

// R6 · `assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));` changes the CONTEXT: with
// it, area of the longer prefix unfolds one element to area of the shorter prefix (as in M037).
proof fn r6_unfold(s: Seq<(u16, u16)>, k: int)
    requires
        0 <= k < s.len(),
    ensures
        area(s.subrange(0, k + 1)) == area(s.subrange(0, k)) + s[k].0 * s[k].1,
{
    assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));  // ◀ R6
}

// R7 · after `w.push(x)`, facts about spec fns of w@'s prefixes change the CONTEXT only through
// `=~=`: inside a spec fn's argument, `==` of two sequences is not compared element by element.
// `let ghost before = w@;` names the old contents. Then
//   assert forall|k: int| 0 <= k <= before.len() implies #[trigger] w@.subrange(0, k) =~= before.subrange(0, k) by {}
// says every old prefix is still a prefix. The #[trigger] goes on the NEW side, w@.subrange(0, k):
// that is the term the goal mentions. Left to itself Verus picks before.subrange(0, k), which only
// the old fact mentions, and the forall is never used. `assert(w@.drop_last() =~= before);` lets
// whole(w@) unfold to whole(before) + x.
fn r7_prefixes(w: &mut Vec<u64>, x: u64)
    requires
        forall|k: int| 0 <= k <= old(w).len() ==> whole(old(w)@.subrange(0, k)) <= 9 * k,
    ensures
        forall|k: int| 0 <= k <= old(w).len() ==> whole(final(w)@.subrange(0, k)) <= 9 * k,
        whole(final(w)@) == whole(old(w)@) + x,
{
    let ghost before = w@;
    w.push(x);
    // ? assert forall|k: int| 0 <= k <= before.len() implies w@.subrange(0, k) =~= before.subrange(0, k) by {} assert forall|k: int| 0 <= k <= before.len() implies whole(w@.subrange(0, k)) <= 9 * k by {}
    assert forall|k: int| 0 <= k <= before.len() implies #[trigger] w@.subrange(0, k) =~= before.subrange(0, k) by {}  // ◀ R7
    assert(w@.drop_last() =~= before);  // ◀ R7
}

// ==== Part W ==================================================================================

// W1 · R4 + R6 + R7 + a carry invariant: report a list of durations in milliseconds as whole
// seconds, one entry per duration, carrying the leftover milliseconds (left < 1000) to the next
// one. Invariant: the whole seconds reported so far, times 1000, plus the carry, are exactly the
// milliseconds seen so far. In the body: unfold total one element (R6), and whole one element
// after the push (R7). After the loop the scanned part is all of ms, and R4 turns the invariant
// into the floor.
fn w1_seconds(ms: &Vec<u32>) -> (secs: Vec<u64>)
    ensures
        secs.len() == ms.len(),
        whole(secs@) == total(ms@) / 1000,
{
    let mut secs: Vec<u64> = Vec::new();
    let mut left: u64 = 0;
    for i in 0..ms.len()
        invariant
            secs.len() == i,
            left < 1000,  // ◀ W1
            whole(secs@) * 1000 + left == total(ms@.subrange(0, i as int)),  // ◀ W1
    {
        let t: u64 = left + ms[i] as u64;
        left = t % 1000;
        let ghost before = secs@;
        secs.push(t / 1000);
        assert(ms@.subrange(0, i + 1).drop_last() =~= ms@.subrange(0, i as int));  // ◀ W1
        assert(secs@.drop_last() =~= before);  // ◀ W1
    }
    // ? assert(whole(secs@) == total(ms@) / 1000);
    assert(ms@.subrange(0, ms.len() as int) =~= ms@);  // ◀ W1
    secs
}

} // verus!
