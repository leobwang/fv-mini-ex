/* Guide for M031 (Max element).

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
  - From a terminal: `tools/check-file verus/medium/03_vec_and_slice_algorithms/M031_max_element/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M031` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no running maximum).
Assumed: Verus basics (fn, requires/ensures, while loops with invariants, u8/u64/usize, Vec and
v@, forall in specs, proof fn), and `for i in 0..n` loops as in E015 (R2).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// None of its own: every entry works on a Vec<u8> named v, or on a Seq<int> named s.

// ==== Part R ==================================================================================

// R1 · `for i in 1..n` changes the GOAL LIST like any for loop (invariant at the start, kept by one
// pass, used after the loop), but the start is i = 1: element 0 is handled BEFORE the loop, and
// every invariant must already hold at i = 1 from the lines before it. In the body 1 <= i < n is
// known by itself. Here c counts the elements, and starts at 1 because element 0 is counted.
fn r1_from_one(v: &Vec<u8>) -> (c: usize)
    requires
        v.len() > 0,
    ensures
        c == v.len(),
{
    let mut c: usize = 1;
    // ? c = 0;
    for i in 1..v.len()
        invariant
            c == i,  // ◀ R1
    {
        // ? assert(1 <= i < v.len());
        c = c + 1;
    }
    c
}

// R2 · `let ghost mut w: int = 0;` and `proof { w = e; }` change the CONTEXT: w is a ghost variable,
// a value the proof keeps that the compiled code never stores or computes. Exec code may not assign
// it directly; a `proof { … }` block inside exec code can. Here w remembers WHERE a 0 was found,
// so the invariant can say `v[w] == 0` and the `exists` after the loop has its witness. When the
// code moves on to a new position, the proof block moves w along with it.
fn r2_ghost(v: &Vec<u8>) -> (found: bool)
    ensures
        found ==> exists|k: int| 0 <= k < v.len() && v[k] == 0,
{
    let mut found = false;
    let ghost mut w: int = 0;
    for i in 0..v.len()
        invariant
            found ==> 0 <= w < v.len(),  // ◀ R2
            found ==> v[w] == 0,  // ◀ R2
    {
        if v[i] == 0 {
            found = true;
            proof { w = i as int; }  // ◀ R2
        }
    }
    found
}

// R3 · an `exists` GOAL `exists|k| R(k) && P(k)` is proved by a WITNESS TERM: some term s[j] in the
// context with R(j) and P(j) known. The verifier never invents j by itself; it tries only the
// terms of the shape s[_] that already occur. An `assert` that mentions s[3] puts that term in the
// context, and here also proves s[3] == 6 from the forall in the `requires`.
proof fn r3_witness(s: Seq<int>)
    requires
        s.len() == 10,
        forall|k: int| 0 <= k < s.len() ==> #[trigger] s[k] == 2 * k,
    ensures
        exists|k: int| 0 <= k < s.len() && s[k] == 6,
{
    // ? assert(exists|k: int| 0 <= k < s.len() && s[k] == 6);
    assert(s[3] == 6);  // ◀ R3
}

// R4 · the invariant `forall|k: int| 0 <= k < i ==> v[k] <= t` changes the GOAL LIST: "t bounds every
// element scanned so far". The bound `k < i` grows with the loop, and at i = v.len() it is a bound
// on all of v. When t changes in the body, the verifier checks again that the old elements stay
// below the new t and that v[i] is below it too. Here t is a running total of u8 values, which can
// only grow. The two unmarked invariants only keep `t + v[i]` inside u64, and both are needed
// (without either: "possible arithmetic underflow/overflow" on the addition): inside a loop the
// function's `requires` are not known, so `v.len() <= 1000` is restated; and `t <= i * 255` holds
// because each u8 adds at most 255, so t stays <= 255000 and the addition cannot overflow.
fn r4_bound(v: &Vec<u8>) -> (t: u64)
    requires
        v.len() <= 1000,
    ensures
        forall|k: int| 0 <= k < v.len() ==> v[k] <= t,
{
    let mut t: u64 = 0;
    for i in 0..v.len()
        invariant
            v.len() <= 1000,  // the requires, restated: not known inside the loop
            t <= i * 255,  // each u8 adds at most 255: keeps t + v[i] inside u64
            forall|k: int| 0 <= k < i ==> v[k] <= t,  // ◀ R4
    {
        t = t + v[i] as u64;
        // ? assert(v[i as int] <= t);
    }
    t
}

// ==== Part W ==================================================================================

// W1 · R1 + R4 + R2 (+ R3): does some later element exceed the first one? Element 0 is the
// reference, so the loop starts at 1 (R1). While nothing bigger is found, v[0] bounds the scanned
// part (R4); once something is, the ghost index w says where (R2), and after the loop v[w] is the
// witness term for the `exists` (R3). `#[trigger] v[k]` picks v[k], not v[0], as the term that
// makes the verifier think of each quantifier.
fn w1_has_bigger(v: &Vec<u8>) -> (b: bool)
    requires
        v.len() > 0,
    ensures
        b ==> exists|k: int| 0 < k < v.len() && #[trigger] v[k] > v[0],
        !b ==> forall|k: int| 0 <= k < v.len() ==> #[trigger] v[k] <= v[0],
{
    let first = v[0];
    let mut b = false;
    let ghost mut w: int = 0;
    for i in 1..v.len()
        invariant
            b ==> 0 < w < v.len() && v[w] > first,  // ◀ W1
            !b ==> forall|k: int| 0 <= k < i ==> v[k] <= first,  // ◀ W1
    {
        if v[i] > first {
            b = true;
            proof { w = i as int; }  // ◀ W1
        }
    }
    b
}

} // verus!
