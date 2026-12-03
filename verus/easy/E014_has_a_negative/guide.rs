/* Guide for E014 (Has a negative).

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
  - From a terminal: `tools/check-file verus/easy/E014_has_a_negative/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E014` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no negatives, no i64).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, Vec and v@, forall,
proof fn).
*/
use vstd::prelude::*;

verus! {

// ==== Part R ==================================================================================

// R1 · `exists|k: int| 0 <= k < n && P(k)` (a bound n, a property P of an index) changes the GOAL:
// to prove it, the verifier must find a witness, a concrete index w with 0 <= w < n && P(w). It only tries terms that already appear in
// what it knows (here: some s[w]). An `assert` that mentions s[w] puts the witness in front of it.
// Under `exists` the range and the property are joined with `&&`; under `forall`, with `==>`.
proof fn r1_witness(s: Seq<int>)
    requires
        s.len() == 5,
        forall|k: int| 0 <= k < 5 ==> s[k] == k - 2,
    ensures
        exists|k: int| 0 <= k < s.len() && s[k] < 0,
{
    // ? assert(exists|k: int| 0 <= k < s.len() && s[k] < 0);
    assert(s[0] < 0);  // ◀ R1
}

// R2 · a scan with an early `return` and the invariant "no hit in the scanned part",
// `forall|j: int| 0 <= j < i ==> !P(j)`, changes the GOAL LIST. A `return` inside the loop is
// checked against the `ensures` right there, with what is known at that point: the invariant, the
// loop's own facts and the test just made (which also mentions v[i], a witness for an `exists`,
// R1). The code after the loop runs only if no pass returned; it sees the invariant at
// i = v.len(), which says the whole Vec has no hit, so no index can be a witness either.
fn r2_first_over(v: &Vec<u32>, t: u32) -> (r: usize)
    ensures
        r <= v.len(),
        forall|j: int| 0 <= j < r ==> v[j] <= t,
        r < v.len() ==> v[r as int] > t,
{
    for i in 0..v.len()
        invariant
            forall|j: int| 0 <= j < i ==> v[j] <= t,  // ◀ R2
    {
        if v[i] > t {
            // ? assert(exists|k: int| 0 <= k < v.len() && v[k] > t);
            return i;
        }
    }
    // ? assert(!(exists|k: int| 0 <= k < v.len() && v[k] > t));
    v.len()
}

// ==== Part W ==================================================================================

// W1 · R2 + R1, the dual of an `exists`: "every element is at most t", a `forall`. The first hit
// v[i] > t refutes it, and the test mentions v[i], the witness against the `forall` (R1), so
// `return false` right there is proved. `return true` after the loop needs the invariant (R2).
fn w1_all_at_most(v: &Vec<u32>, t: u32) -> (r: bool)
    ensures
        r == (forall|k: int| 0 <= k < v.len() ==> v[k] <= t),
{
    for i in 0..v.len()
        invariant
            forall|j: int| 0 <= j < i ==> v[j] <= t,  // ◀ W1
    {
        if v[i] > t {
            // ? assert(!(forall|k: int| 0 <= k < v.len() ==> v[k] <= t));
            return false;
        }
    }
    true
}

} // verus!
