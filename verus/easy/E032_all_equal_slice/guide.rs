/* Guide for E032 (All equal slice).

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
  - From a terminal: `tools/check-file verus/easy/E032_all_equal_slice/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E032` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no equality, no pairs).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, u64, forall over an int
index, Seq, proof fn).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// tenfold(k) = 10 * k, a spec fn that R3 uses as a second term in a forall.
pub open spec fn tenfold(k: int) -> int {
    10 * k
}

// ==== Part R ==================================================================================

// R1 · a slice `s: &[u64]` is read like a Vec: `s.len()` and `s[i]` in exec code, where `s[i]`
// adds the PRECONDITION `i < s.len()` to the GOAL LIST. Spec code talks about its view `s@`, a
// `Seq<u64>`: `s@.len()`, `s@[i]` (the same values as `s.len()`, `s[i]`).
fn r1_last(s: &[u64]) -> (r: u64)
    requires
        s.len() > 0,  // ◀ R1
    ensures
        r == s@[s@.len() - 1],
{
    // ? assert(s@.len() == s.len());
    // ? let bad = s[s.len()];
    s[s.len() - 1]
}

// R2 · `for i in lo..hi` puts every invariant at loop entry on the GOAL LIST. When lo <= hi is
// known there, the verifier knows i == lo; when lo > hi is possible (1..n with n possibly 0) it
// does not, so an invariant that holds because i starts at lo (here c < i, true at i = 1) fails
// with "invariant not satisfied before loop". An early `return` on the empty case supplies
// hi >= lo, and with it i == lo.
fn r2_rises(s: &[u64]) -> (c: usize)
    ensures
        c <= s.len(),
{
    if s.len() == 0 {
        return 0;  // ◀ R2
    }
    // ? assert(s.len() >= 1);
    let mut c: usize = 0;
    for i in 1..s.len()
        invariant
            c < i,
    {
        if s[i - 1] < s[i] {
            c = c + 1;
        }
    }
    c
}

// R3 · `#[trigger]` marks the term that makes the verifier use a forall, and so changes what the
// CONTEXT yields: with `#[trigger] s[k]`, `forall|k| … ==> s[k] == tenfold(k)` is applied at every
// j for which some s[j] occurs. Without it Verus picks a trigger itself, here tenfold(k), and a
// goal about s[j] alone never brings in tenfold(j). A forall that reads the SAME sequence at k and
// at a fixed index (s[k] and s[0]) gets no trigger from Verus at all (the first probe): it stops
// with "Could not automatically infer triggers", and you write `#[trigger] s[k]`.
// On its own line, `#[trigger]` is a toggleable step.
proof fn r3_trigger(s: Seq<int>, j: int)
    requires
        0 <= j < s.len(),
        forall|k: int| 0 <= k < s.len() ==>
            #[trigger]  // ◀ R3
            s[k] == tenfold(k),
        // ? forall|k: int| 0 <= k < s.len() ==> s[k] <= s[0],
    ensures
        s[j] == 10 * j,
{
    // ? assert(s[j] == tenfold(j));
}

// R4 · `ensures b <==> P` on a bool result is two GOALS at every return: b ==> P and P ==> b.
// `return false;` must show P false: for P = forall|k| …, a k where it fails, which the verifier
// finds when that element appears in the code (the `if` reading s[0]). `return e;` with e a
// test must show e is exactly P on that path.
fn r4_all_small(s: &[u64]) -> (b: bool)
    requires
        s.len() == 2,
    ensures
        b <==> (forall|k: int| 0 <= k < s@.len() ==> s@[k] < 10),
{
    if s[0] >= 10 {
        return false;  // ◀ R4
    }
    // ? assert(s@[0] < 10);
    s[1] < 10
}

// R5 · a two-variable forall `forall|i: int, j: int| …` as a GOAL: the verifier takes arbitrary i
// and j and proves the body for them. A one-variable fact that ties EVERY element to one anchor
// value c gives every pair at once, with no loop and no induction: t[i] and t[j] both sit in
// [c, c + 3], so they differ by at most 3.
proof fn r5_pairs(t: Seq<int>, c: int)
    requires
        forall|k: int| 0 <= k < t.len() ==> c <= t[k] && t[k] <= c + 3,  // ◀ R5
    ensures
        forall|i: int, j: int| 0 <= i < t.len() && 0 <= j < t.len() ==> t[i] - t[j] <= 3,
{
    // ? assert(t.len() >= 2 ==> t[1] - t[0] <= 3);
    // ? assert(forall|i: int, j: int| 0 <= i < t.len() && 0 <= j < t.len() ==> t[i] - t[j] <= 2);
}

// ==== Part W ==================================================================================

// W1 · R2 + R1 + R3 + R4: whether no element of s is above the first one.
//   the empty case first (R2); scan from 1, reading s[i] and s[0] (R1); invariant: every element
//   scanned so far is at most s@[0], with #[trigger] on s@[j] (R3); return false at the first
//   element above it (R4). The postcondition reads s@ twice as well, so it carries a #[trigger]
//   too; it has one bound variable, so no pair step (R5) is needed.
fn w1_first_is_largest(s: &[u64]) -> (b: bool)
    ensures
        b <==> (forall|k: int| 0 <= k < s@.len() ==> #[trigger] s@[k] <= s@[0]),
{
    if s.len() == 0 {
        return true;  // ◀ W1
    }
    for i in 1..s.len()
        invariant
            forall|j: int| 0 <= j < i ==> #[trigger] s@[j] <= s@[0],  // ◀ W1
    {
        if s[i] > s[0] {
            return false;  // ◀ W1
        }
    }
    // ? assert(forall|k: int| 0 <= k < s@.len() ==> #[trigger] s@[k] <= s@[0]);
    true
}

} // verus!
