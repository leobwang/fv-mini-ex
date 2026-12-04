/* Guide for M255 (APIC in-service priority stack).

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
  - From a terminal: `tools/check-file verus/medium/21_kernel_services/M255_apic_in_service_priorities/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M255` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a pile of crates stands in for
the stack of vectors, and a crate's size tier for a vector's priority class).
Assumed: Verus basics (fn, requires/ensures, u16/u32, Vec and v@, Seq, spec fn, proof fn, Option,
an early return).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A timetable: departure times in minutes, each one strictly later than every earlier one.
// rising(s) states it pairwise: for every two positions i < j, s[i] < s[j].
pub open spec fn rising(s: Seq<u32>) -> bool {
    forall|i: int, j: int| 0 <= i < j < s.len() ==> s[i] < s[j]
}

// A crate label c: u16. Its top four bits are its size tier: tier(c) = c >> 12, between 0 and 15.
// A pile of crates is stacked well when the tiers strictly rise from the bottom (position 0) up.
pub open spec fn tier(c: u16) -> u16 {
    c >> 12
}

pub open spec fn stacked(s: Seq<u16>) -> bool {
    forall|i: int, j: int| 0 <= i < j < s.len() ==> tier(s[i]) < tier(s[j])
}

// ==== Part R ==================================================================================

// R1 · a `&mut Vec` parameter changes the GOAL LIST: the ensures speak about old(t) (t at the
// start) and final(t) (t at the return), and each clause about final(t) is a goal at every
// return. After `t.push(x)`, t@ is the old t@ with x appended.
fn r1_append(t: &mut Vec<u32>, x: u32)
    ensures
        final(t)@ == old(t)@.push(x),
{
    t.push(x);  // ◀ R1
    // ? assert(t.len() == old(t).len() + 1);
}

// R2 · a guarded reject before the push changes the CONTEXT for the code after it. `n > 0 && …`
// reads t[n - 1] only when there is a last element, and the early return leaves t untouched, so
// `!ok ==> final(t)@ == old(t)@` holds there. After the `if`, n == 0 || x > t[n - 1] is
// known, which keeps the pairwise predicate after the push.
fn r2_add_later(t: &mut Vec<u32>, x: u32) -> (ok: bool)
    requires
        rising(old(t)@),
    ensures
        rising(final(t)@),
        ok ==> final(t)@ == old(t)@.push(x),
        !ok ==> final(t)@ == old(t)@,
{
    let n = t.len();
    // ? if x <= t[n - 1] { return false; }
    if n > 0 && x <= t[n - 1] { return false; }  // ◀ R2
    t.push(x);
    true
}

// R3 · an exec shift `a >> 12` is the same term as the spec shift in tier(a), so comparing two
// exec shifts proves a fact about tier with no bit-vector step. `a / 4096` is the same number, but
// the ordinary solver does not know that `>>` is a division.
fn r3_same_tier(a: u16, b: u16) -> (r: bool)
    ensures
        r <==> tier(a) == tier(b),
{
    // ? return a / 4096 == b / 4096;
    (a >> 12) == (b >> 12)
}

// R4 · `t.pop()` changes the CONTEXT: on a non-empty t it returns Some(old t@.last()) and leaves
// t@ == old t@.drop_last(); on an empty t it returns None and t is unchanged. A pairwise
// predicate survives the pop by itself: every pair of the shorter sequence is a pair of the
// longer one. (drop_last of an EMPTY sequence is an unspecified value, so a fact about it needs
// the length test.)
fn r4_take_last(t: &mut Vec<u32>) -> (r: Option<u32>)
    requires
        rising(old(t)@),
    ensures
        rising(final(t)@),
        old(t).len() > 0 ==> r == Some(old(t)@.last()) && final(t)@ == old(t)@.drop_last(),
{
    // ? assert(rising(t@.drop_last()));
    // ? assert(t.len() > 0 ==> rising(t@.drop_last()));
    // ? return None;
    t.pop()
}

// R5 · `proof fn … by (bit_vector)` changes the GOAL: the whole lemma goes to the bit-vector
// solver, which knows `>>`, `&`, `|` at the parameter's width (u16 here) and sees only the
// lemma's own requires. The ordinary solver knows nothing about `>>`, even on a literal.
proof fn r5_tier_at_most_15(c: u16)
    by (bit_vector)  // ◀ R5
    ensures
        c >> 12 <= 15,
{
}

proof fn r5_tier_at_least_3(c: u16)
    by (bit_vector)
    requires
        c >= 0x3000,  // ◀ R5
    ensures
        c >> 12 >= 3,
{
}

// R6 · a call of a bit-vector lemma at a term changes the CONTEXT: its ensures, about that term,
// become known (here `s[k] >> 12 >= 3`, which is tier(s[k]) >= 3 once tier is unfolded). Its
// requires is a goal at the call, proved by the ordinary solver from what is known there.
proof fn r6_use_lemma(s: Seq<u16>, k: int)
    requires
        0 <= k < s.len(),
        s[k] >= 0x3000,
    ensures
        tier(s[k]) >= 3,
{
    // ? assert(0x3000u16 >> 12 == 3);
    r5_tier_at_least_3(s[k]);  // ◀ R6
}

// R7 · a recursive proof fn with `decreases i` is a proof by induction on i: the call on i - 1
// makes the claim for i - 1 known (the induction hypothesis), and the pairwise predicate at the
// pair (i - 1, i) gives the one-step gap. `decreases i` is the termination goal for that call.
proof fn r7_spread(s: Seq<u32>, i: int)
    requires
        rising(s),
        0 <= i < s.len(),
    ensures
        s[i] >= s[0] + i,
    decreases i,
{
    if i > 0 {
        r7_spread(s, i - 1);  // ◀ R7
        // ? assert(s[i - 1] < s[i]);
    }
}

// R8 · a length bound proved by contradiction: if the sequence were longer than the bound, the
// induction lemma at the first index past the bound gives a value too large to exist. The `if`
// branch then has contradictory facts, so its goal holds, and outside it the bound is the
// negated condition.
proof fn r8_few_departures(s: Seq<u32>)
    requires
        rising(s),
        forall|k: int| 0 <= k < s.len() ==> s[k] < 60,
    ensures
        s.len() <= 60,
{
    if s.len() > 60 {
        // ? r7_spread(s, 61);
        r7_spread(s, 60);  // ◀ R8
    }
}

// ==== Part W ==================================================================================

// W1 · R7 + R5 + R6 + R8: a well-stacked pile has at most 16 crates. By induction (R7), the
// crate at position i has tier at least i. If there were 17 or more crates, the crate at
// position 16 would have tier >= 16 (R8), but the bit-vector lemma (R5, called at that crate as
// in R6) says every tier is at most 15.
proof fn w1_tier_grows(s: Seq<u16>, i: int)
    requires
        stacked(s),
        0 <= i < s.len(),
    ensures
        tier(s[i]) >= i,
    decreases i,
{
    if i > 0 {
        w1_tier_grows(s, i - 1);  // ◀ W1
    }
}

proof fn w1_pile_height(s: Seq<u16>)
    requires
        stacked(s),
    ensures
        s.len() <= 16,
{
    if s.len() > 16 {
        w1_tier_grows(s, 16);  // ◀ W1
        r5_tier_at_most_15(s[16]);  // ◀ W1
    }
}

} // verus!
