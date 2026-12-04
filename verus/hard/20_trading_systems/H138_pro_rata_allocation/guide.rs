/* Guide for H138 (Pro-rata fill allocation with FIFO residual).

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
  - From a terminal: `tools/check-file verus/hard/20_trading_systems/H138_pro_rata_allocation/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H138` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no orders, no lots, no fill).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants and loop isolation,
u32/u64, Vec and v@, spec fn, proof fn), and M037's running total with its drop_last unfolding.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// ev(x) is 1 when x is even and 0 when it is odd. evens(s) counts the even entries of s, peeling
// off the LAST entry. psum(s, k) = s[0] + ... + s[k - 1], peeling off the last INDEX k - 1.
pub open spec fn ev(x: u32) -> int {
    if x % 2 == 0 { 1 } else { 0 }
}

pub open spec fn evens(s: Seq<u32>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { evens(s.drop_last()) + ev(s.last()) }
}

pub open spec fn psum(s: Seq<u8>, k: int) -> int
    decreases k,
{
    if k <= 0 { 0 } else { psum(s, k - 1) + s[k - 1] }
}

// ==== Part R ==================================================================================

// R1 · `assert(a * b <= B) by (nonlinear_arith);` changes the CONTEXT: the bound on a product of
// two variables becomes known. Exec `x * y` adds an overflow goal, and the default solver does not
// multiply bounds: pages < 2^64 and size < 2^32 do not tell it pages * size < 2^128. nonlinear_arith
// knows the type range of every machine-typed variable it mentions, so it proves the bound alone.
fn r1_bytes(pages: u64, size: u32) -> (b: u128)
    ensures
        b == pages * size,
{
    // ? let bad: u64 = pages * (size as u64);
    assert((pages as int) * (size as int) <= 0xFFFF_FFFF_FFFF_FFFF * 0xFFFF_FFFF) by (nonlinear_arith);  // ◀ R1
    (pages as u128) * (size as u128)
}

// R2 · `by (nonlinear_arith)` changes the GOAL: it proves facts about `/` and `%` by a VARIABLE
// that the default solver does not know. The solver knows only the bounds 0 <= x % d < d; the
// equation x == d * (x / d) + x % d, and inequalities such as (x * k) / d <= k, need nonlinear_arith.
proof fn r2_divmod(x: int, d: int)
    requires
        0 <= x,
        0 < d,
    ensures
        x == d * (x / d) + x % d,
{
    // ? assert(x % d < d);
    // ? assert(x == d * (x / d) + x % d);
    assert(x == d * (x / d) + x % d) by (nonlinear_arith) requires 0 < d;  // ◀ R2
}

// R3 · a narrowing cast `q as u16` changes the CONTEXT only where q's bound is known: then the
// result equals q. Otherwise its value is unknown, and the failure shows up later, at whatever
// needs it (here the postcondition). The bound total / n <= 1000 needs nonlinear_arith (R2).
fn r3_average(total: u64, n: u64) -> (a: u16)
    requires
        0 < n,
        total <= 1000 * n,
    ensures
        a == total / n,
{
    let q = total / n;
    // ? assert(q <= 1000);
    assert(q <= 1000) by (nonlinear_arith) requires q == total / n, total <= 1000 * n, 0 < n;  // ◀ R3
    q as u16
}

// R4 · a lemma about `s.update(i, x)`, proved by induction, changes the CONTEXT where it is called:
// evens of the updated sequence in terms of evens(s). evens peels the last entry, so the proof
// splits on whether i IS the last index: if so, s.update(i, x) without its last entry is
// s.drop_last(); if not, it is s.drop_last().update(i, x), and the recursive call is the
// induction hypothesis. Each `=~=` makes the verifier compare the two sequences entry by entry.
proof fn r4_evens_update(s: Seq<u32>, i: int, x: u32)
    requires
        0 <= i < s.len(),
    ensures
        evens(s.update(i, x)) == evens(s) - ev(s[i]) + ev(x),
    decreases s.len(),
{
    if i == s.len() - 1 {
        assert(s.update(i, x).drop_last() =~= s.drop_last());  // ◀ R4
    } else {
        assert(s.update(i, x).drop_last() =~= s.drop_last().update(i, x));  // ◀ R4
        r4_evens_update(s.drop_last(), i, x);  // ◀ R4
    }
}

// R4, push form · after v.push(x), v@ is the old v@.push(x), and evens of it unfolds to
// evens(v@.push(x).drop_last()) + ev(x). That drop_last is the old v@ only after an `=~=` step,
// written before the push (while v@ is still the old sequence).
fn r4_push(v: &mut Vec<u32>, x: u32)
    ensures
        evens(final(v)@) == evens(old(v)@) + ev(x),
{
    assert(v@.push(x).drop_last() =~= v@);  // ◀ R4
    v.push(x);
}

// R5 · `assert(F) by (nonlinear_arith) requires A;` changes the GOAL LIST: A becomes a goal at that
// point, then F is proved from A ALONE (plus the type ranges). Invariants and earlier facts are not
// visible inside, so a fact F depends on goes into A. Here t == k * i is the invariant, and
// t + k == k * (i + 1) needs it.
fn r5_repeat(k: u32, n: u32) -> (t: u64)
    ensures
        t == k * n,
{
    let mut t: u64 = 0;
    // At the loop entry the invariant t == k * i reads 0 == k * 0, a product with a variable;
    // this assert states it outright, so the entry check does not rest on the nonlinear search.
    assert(k * 0 == 0);
    for i in 0..n
        invariant
            t == k * i,
            t <= i * 0xFFFF_FFFF,
    {
        // ? assert(t + k == k * (i + 1)) by (nonlinear_arith);
        assert(t + k == k * (i + 1)) by (nonlinear_arith) requires t == k * i;  // ◀ R5
        t = t + k as u64;
    }
    t
}

// R6 · a budget invariant `left > 0 ==> left * d <= rest` changes the GOAL LIST. It shows that a
// count left runs out: each pass that spends one unit lowers left * d by d, and rest (here the
// tail psum(c, n) - psum(c, i)) by c[i] < d, so the inequality survives. Guard it with left > 0:
// once left is 0 the inequality is no longer needed, and unguarded it would need rest >= 0. At the
// end rest is 0, and left > 0 ==> left * d >= d (nonlinear_arith) rules out left > 0.
fn r6_budget(c: &Vec<u8>, d: u64, r: u64) -> (left: u64)
    requires
        0 < d,
        forall|k: int| 0 <= k < c.len() ==> c[k] < d,
        r * d <= psum(c@, c.len() as int),
    ensures
        left == 0,
{
    let n = c.len();
    let mut left = r;
    for i in 0..n
        invariant
            n == c.len(),
            0 < d,
            forall|k: int| 0 <= k < n ==> c[k] < d,
            left > 0 ==> left * d <= psum(c@, n as int) - psum(c@, i as int),  // ◀ R6
            // ? left * d <= psum(c@, n as int) - psum(c@, i as int),
    {
        // ? assert(psum(c@, i + 1) == psum(c@, i as int) + c[i as int]);
        if left > 0 && c[i] != 0 {
            assert((left - 1) * d == left * d - d) by (nonlinear_arith);  // ◀ R6
            left = left - 1;
        }
    }
    assert(left > 0 ==> left * d >= d) by (nonlinear_arith) requires 0 < d;  // ◀ R6
    left
}

// ==== Part W ==================================================================================

// W1 · R4 + v.set + priority invariants: make the first r odd entries of v even by adding 1 to
// each, in index order, and return how many of the r were not used (left).
//   invariant: entries from i on are untouched; each entry before i is old or old + 1, and only
//   odd ones got + 1; while left > 0, every odd entry before i got + 1; and if a later entry j got
//   + 1, every odd entry before it did too; evens(v@) + left is unchanged.
//   in the body: call the R4 lemma with v@ before v.set changes it.
fn w1_even_up(v: &mut Vec<u32>, r: u64) -> (left: u64)
    requires
        forall|k: int| 0 <= k < old(v).len() ==> old(v)[k] < 1000,
    ensures
        final(v).len() == old(v).len(),
        evens(final(v)@) + left == evens(old(v)@) + r,
        forall|k: int| 0 <= k < old(v).len() ==>
            final(v)[k] == old(v)[k] || (final(v)[k] == old(v)[k] + 1 && old(v)[k] % 2 == 1),
        forall|k: int| 0 <= k < old(v).len() && left > 0 && old(v)[k] % 2 == 1
            ==> final(v)[k] == old(v)[k] + 1,
        forall|k: int, j: int| 0 <= k < j < old(v).len() && final(v)[j] == old(v)[j] + 1
            && old(v)[k] % 2 == 1 ==> final(v)[k] == old(v)[k] + 1,
{
    let n = v.len();
    let mut left = r;
    for i in 0..n
        invariant
            n == v.len(),
            n == old(v).len(),
            forall|k: int| 0 <= k < n ==> old(v)[k] < 1000,
            forall|k: int| i <= k < n ==> v[k] == old(v)[k],  // ◀ W1
            forall|k: int| 0 <= k < i ==> v[k] == old(v)[k] || (v[k] == old(v)[k] + 1 && old(v)[k] % 2 == 1),  // ◀ W1
            forall|k: int| 0 <= k < i && left > 0 && old(v)[k] % 2 == 1 ==> v[k] == old(v)[k] + 1,  // ◀ W1
            forall|k: int, j: int| 0 <= k < j < i && v[j] == old(v)[j] + 1 && old(v)[k] % 2 == 1 ==> v[k] == old(v)[k] + 1,  // ◀ W1
            evens(v@) + left == evens(old(v)@) + r,  // ◀ W1
    {
        if left > 0 && v[i] % 2 == 1 {
            proof { r4_evens_update(v@, i as int, (v[i as int] + 1) as u32); }  // ◀ W1
            let x = v[i] + 1;
            v.set(i, x);
            left = left - 1;
        }
    }
    left
}

} // verus!
