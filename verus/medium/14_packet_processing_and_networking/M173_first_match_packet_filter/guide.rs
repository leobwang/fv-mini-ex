/* Guide for M173 (First-match packet filter).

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
  - From a terminal: `tools/check-file verus/medium/14_packet_processing_and_networking/M173_first_match_packet_filter/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M173` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a Vec<u32> searched for its
first "hot" element: no rules, no packets, no masks).
Assumed: Verus basics (fn, requires/ensures, for and while loops with invariants, u8/u32, Vec and
v@, spec fn, structs and enums, Option).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// allows(o, x): an optional tag o allows the value x. None is a wildcard (it allows every x);
// Some(t) allows only x == t.
pub open spec fn allows(o: Option<u8>, x: u8) -> bool {
    o is None || o == Some(x)
}

// hot(x): x ends in the digit 7. It is a spec fn, so a fact `hot(v[k])` is a term the verifier
// can match on; the exec test `v[i] % 10 == 7` computes the same bool.
pub open spec fn hot(x: u32) -> bool {
    x % 10 == 7
}

// ==== Part R ==================================================================================

// R1 · `if let Some(q) = o { … }` on an Option changes the CONTEXT: inside the branch o == Some(q)
// is known (o is Some, and q == o->0), outside it o is None. For a wildcard, start from `true`
// (None allows everything) and let only the Some branch refuse.
fn r1_allows(o: Option<u8>, x: u8) -> (b: bool)
    ensures
        b == allows(o, x),
{
    let mut b = true;
    if let Some(q) = o {
        // ? assert(o == Some(q));
        b = q == x;  // ◀ R1
    }
    b
}

// R2 · exec `x & m` on a machine integer is the same operation as `x & m` in spec code, so an exec
// test written with the spec's own expression returns exactly the spec's bool: nothing to prove.
// But `&` has no arithmetic meaning for the main solver, not even that it commutes: `m & x` and
// `x & m` are unrelated terms until a `by (bit_vector)` assert relates them.
fn r2_mask(x: u32, m: u32, v: u32) -> (b: bool)
    ensures
        b == (x & m == v),
{
    // ? assert(x & m <= x);
    // ? assert(m & x == x & m);
    assert(m & x == x & m) by (bit_vector);  // ◀ R2
    m & x == v
}

// R3 · the invariant `forall|j: int| 0 <= j < i ==> !P(v[j])` ("none before i") changes the GOAL
// LIST of a scan that stops at the first hit: one pass that does not stop at i adds !P(v[i]), so it
// keeps the invariant; after the loop it holds at i == v.len(), which is "none at all".
fn r3_all_cold(v: &Vec<u32>) -> (ok: bool)
    ensures
        ok ==> forall|j: int| 0 <= j < v.len() ==> !hot(v[j]),
{
    for i in 0..v.len()
        invariant
            forall|j: int| 0 <= j < i ==> !hot(v[j]),  // ◀ R3
    {
        if v[i] % 10 == 7 {
            return false;
        }
        // ? assert(!hot(v[i as int]));
    }
    true
}

// R4 · a `return` inside the loop must prove an `exists|k| … #[trigger] hot(v[k]) …` in the
// ensures, and that changes the GOAL: the verifier does not search for k. It proves the exists
// only when a term hot(v[w]) for some w is already in the context. The exec test `v[i] % 10 == 7`
// does not mention hot, so name the witness: `assert(hot(v[i as int]));`.
fn r4_some_hot(v: &Vec<u32>) -> (b: bool)
    ensures
        b ==> exists|k: int| 0 <= k < v.len() && #[trigger] hot(v[k]),
{
    for i in 0..v.len() {
        if v[i] % 10 == 7 {
            // ? assert(exists|k: int| 0 <= k < v.len() && #[trigger] hot(v[k]));
            assert(hot(v[i as int]));  // ◀ R4
            return true;
        }
    }
    false
}

// ==== Part W ==================================================================================

// W1 · R3 + R4: is there a hot element, and if so the FIRST one is a witness: the exists says
// "some k is hot and none before k is". The invariant (R3) supplies the "none before" part at the
// return, the assert (R4) the witness; after the loop the invariant is the `!b` clause.
fn w1_first_hot(v: &Vec<u32>) -> (b: bool)
    ensures
        b ==> exists|k: int|
            0 <= k < v.len() && #[trigger] hot(v[k]) && forall|j: int| 0 <= j < k ==> !hot(v[j]),
        !b ==> forall|j: int| 0 <= j < v.len() ==> !hot(v[j]),
{
    for i in 0..v.len()
        invariant
            forall|j: int| 0 <= j < i ==> !hot(v[j]),  // ◀ W1
    {
        if v[i] % 10 == 7 {
            assert(hot(v[i as int]));  // ◀ W1
            return true;
        }
    }
    false
}

} // verus!
