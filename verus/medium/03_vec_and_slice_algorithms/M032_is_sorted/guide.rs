/* Guide for M032 (Is sorted).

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
  - From a terminal: `tools/check-file verus/medium/03_vec_and_slice_algorithms/M032_is_sorted/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M032` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no sortedness check).
Assumed: Verus basics (fn, requires/ensures, while loops with invariants, Vec and v@, spec fn,
proof fn); `for i in lo..hi` loops (E015, E066) and Vec::new/push (E034).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// same_as_prev(s, k): position k repeats the element just before it.
pub open spec fn same_as_prev(s: Seq<u8>, k: int) -> bool {
    s[k - 1] == s[k]
}

// ==== Part R ==================================================================================

// R1 · `ensures b <==> P` changes the GOAL LIST: at every return Verus proves both directions,
// `b ==> P` and `P ==> b`. A `return true` must show P; a `return false` must show !P. A `return`
// inside a loop is a return like any other: the postcondition is checked there, with what is known
// at that point (the invariant at i, the `if` condition), and the loop's invariant is not.
fn r1_has_zero(v: &Vec<u8>) -> (b: bool)
    ensures
        b <==> exists|k: int| 0 <= k < v.len() && v[k] == 0,
{
    for i in 0..v.len()
        invariant
            forall|k: int| 0 <= k < i ==> v[k] != 0,  // ◀ R1
    {
        if v[i] == 0 {
            return true;
        }
    }
    // ? assert(!(exists|k: int| 0 <= k < v.len() && v[k] == 0));
    false
}

// R2 · `for i in lo..hi` starts with i == lo only when lo <= hi is known. If it is not known,
// Verus knows NOTHING about i at loop entry, so an invariant that mentions i (here `c < i`) can
// fail with "invariant not satisfied before loop". A loop that may be empty is fine in itself; the
// trouble is only the invariant. For `for i in 1..n` with n possibly 0, handle the empty case
// first with an early `return`: after it n >= 1 is known, and i starts at 1.
fn r2_changes(v: &Vec<u8>) -> (c: usize)
    ensures
        c <= v.len(),
{
    if v.len() == 0 {
        return 0;  // ◀ R2
    }
    // ? assert(v.len() >= 1);
    let mut c: usize = 0;
    for i in 1..v.len()
        invariant
            c < i,
    {
        if v[i - 1] != v[i] {
            c = c + 1;
        }
    }
    c
}

// R3 · a PAIRWISE invariant `forall|a: int, b: int| 0 <= a < b < n ==> w[a] < w[b]` changes the GOAL
// LIST: it must be kept when one element joins. The body only compares the new element with the
// LAST one; the verifier gets "every earlier element < new" by itself, from the invariant
// (w[a] < w[last]) and transitivity. Here w keeps the "records" of v: each element larger than all
// kept before it.
fn r3_records(v: &Vec<i64>) -> (w: Vec<i64>)
    ensures
        forall|a: int, b: int| 0 <= a < b < w.len() ==> w[a] < w[b],
{
    let mut w: Vec<i64> = Vec::new();
    for i in 0..v.len()
        invariant
            forall|a: int, b: int| 0 <= a < b < w.len() ==> w[a] < w[b],  // ◀ R3
    {
        if w.len() == 0 || w[w.len() - 1] < v[i] {
            // ? assert(forall|a: int| 0 <= a < w.len() ==> w[a] < v[i as int]);
            w.push(v[i]);
        }
    }
    w
}

// R4 · `assert(F);` mentioning a COUNTEREXAMPLE changes the CONTEXT. To prove `!forall|x| P(x)`
// the verifier needs one x with !P(x), and it only tries x for which a term such as s[x] appears in
// what it knows. Asserting a fact about s[0] and s[1] puts those terms there, and the `forall` is
// refuted at a = 0, b = 1.
proof fn r4_not_distinct(s: Seq<u8>)
    requires
        s.len() >= 2,
        forall|k: int| 0 <= k < s.len() ==> s[k] == 7,
    ensures
        !(forall|a: int, b: int| 0 <= a < b < s.len() ==> s[a] != s[b]),
{
    // ? assert(!(forall|a: int, b: int| 0 <= a < b < s.len() ==> s[a] != s[b]));
    assert(s[0] == s[1]);  // ◀ R4
}

// ==== Part W ==================================================================================

// W1 · R2 + R1 + R4: true exactly when no element repeats the one before it.
//   Empty Vec first (R2); the invariant covers positions 1..i (R1); at `return false` the
//   counterexample is position i, written as the term same_as_prev(v@, i) (R4).
fn w1_no_repeats(v: &Vec<u8>) -> (b: bool)
    ensures
        b <==> forall|k: int| 1 <= k < v.len() ==> !same_as_prev(v@, k),
{
    if v.len() == 0 {
        return true;  // ◀ W1
    }
    for i in 1..v.len()
        invariant
            forall|k: int| 1 <= k < i ==> !same_as_prev(v@, k),  // ◀ W1
    {
        if v[i - 1] == v[i] {
            assert(same_as_prev(v@, i as int));  // ◀ W1
            return false;
        }
    }
    true
}

} // verus!
