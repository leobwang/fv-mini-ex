/* Guide for E045 (Ends of a sorted Vec).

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
  - From a terminal: `tools/check-file verus/easy/E045_ends_of_a_sorted_vec/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E045` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Assumed: Verus basics (fn, requires/ensures, Vec and v@, the exec index v[i], usize subtraction,
forall, exists and its witness, spec fn, proof fn).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// within(s, d): any two elements of s differ by at most d. A predicate: a spec fn returning bool,
// whose body quantifies over a PAIR of indices i, j.
spec fn within(s: Seq<i64>, d: int) -> bool {
    forall|i: int, j: int| 0 <= i < s.len() && 0 <= j < s.len() ==> s[i] - s[j] <= d
}

// ==== Part R ==================================================================================

// R1 · a spec predicate in `requires`, `within(v@, 100)`, changes the CONTEXT: the predicate is a
// name for its body, and the verifier unfolds it by itself, so the body's forall is known in the
// function. It instantiates that forall at the elements in sight: here v[0] and v[1], in both
// orders (i, j) = (0, 1) and (1, 0), which bounds v[0] - v[1] from both sides. A predicate keeps
// the contract short and readable.
fn r1_gap(v: &Vec<i64>) -> (g: i64)
    requires
        v.len() >= 2,
        within(v@, 100),  // ◀ R1
    ensures
        -100 <= g <= 100,
{
    // ? assert(v[1] - v[0] <= 100);
    v[0] - v[1]
}

// R2 · `s.contains(x)` changes the GOAL: it is vstd's name for
// `exists|k: int| 0 <= k < s.len() && s[k] == x`, so proving it needs a witness index, a term
// s[w] in sight with s[w] == x. A value read from the sequence brings its own witness; a value
// known only through a forall does not, until an `assert` mentions an element.
proof fn r2_contains(s: Seq<u64>)
    requires
        s.len() >= 1,
        forall|k: int| 0 <= k < s.len() ==> s[k] == 7,
    ensures
        s.contains(7),
{
    // ? assert(s.contains(7));
    assert(s[0] == 7);  // ◀ R2
    // ? assert(exists|k: int| 0 <= k < s.len() && s[k] == 7);
}

// R3 · a tuple result `-> (r: (u64, u64))` changes the GOAL: an `ensures` on r.0 / r.1 becomes a
// goal on the returned pair's fields, one per field. `(x, y).0 == x` and `(x, y).1 == y` are
// known, so a pair built in the wrong order fails exactly those goals. Here r starts as (b, a);
// the step swaps its fields back.
fn r3_pair(a: u64, b: u64) -> (r: (u64, u64))
    ensures
        r.0 == a,
        r.1 == b,
{
    let mut r = (b, a);
    // ? assert(r.0 == b && r.1 == a);
    r = (r.1, r.0);  // ◀ R3
    r
}

} // verus!
