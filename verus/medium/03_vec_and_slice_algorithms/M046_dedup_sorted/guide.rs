/* Guide for M046 (Dedup a sorted Vec).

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
  - From a terminal: `tools/check-file verus/medium/03_vec_and_slice_algorithms/M046_dedup_sorted/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M046` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no sorted input, no dedup).
Assumed: Verus basics (fn, requires/ensures, while loops with invariants, u32/u64, Vec and v@,
spec fn, proof fn), and `Vec::new`/`push` and `for` loops as in M037.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// small(s): every element of s is below 1000.
pub open spec fn small(s: Seq<u32>) -> bool {
    forall|k: int| 0 <= k < s.len() ==> s[k] < 1000
}

// This guide has NO `broadcast use` at file level, so that R1 can show what it adds. The
// entries that need it write it inside a body, which covers only that block (see R1, R4).

// ==== Part R ==================================================================================

// R1 · `broadcast use vstd::seq_lib::group_seq_properties;` changes the CONTEXT: a group of vstd
// lemmas about sequences becomes known, among them
//     s.push(y).contains(x) <==> y == x || s.contains(x)
//     s.contains(x) <==> exists|k: int| 0 <= k < s.len() && s[k] == x
// `s.contains(x)` is defined by that `exists`, and to prove an `exists` the verifier needs an
// index k; without the group it does not find one. At file level (right after `verus! {`) the
// group covers every function of the file, loops included. Inside a body it covers only that
// block: not the loops in it, and not the code after a loop it sits in.
proof fn r1_contains(s: Seq<u64>, y: u64)
    requires
        s.contains(7),
    ensures
        s.push(y).contains(7),
        s.push(y).contains(y),
{
    broadcast use vstd::seq_lib::group_seq_properties;  // ◀ R1
    // ? assert(s.push(y).contains(8));
    // ? assert(s.push(y)[s.len() as int] == y);
}

// R2 · inside a loop, the function's `requires` are NOT known (loop isolation), even a fact
// about an input that the loop never changes, such as small(v@). A precondition the loop needs is
// restated in the invariant; it then also holds trivially at the start.
fn r2_restate(v: &Vec<u32>) -> (w: Vec<u32>)
    requires
        small(v@),
    ensures
        w.len() == v.len(),
{
    let mut w: Vec<u32> = Vec::new();
    for i in 0..v.len()
        invariant
            small(v@),  // ◀ R2
            w.len() == i,
    {
        // ? assert(v[i as int] < 1000);
        w.push(v[i] + 1);
    }
    w
}

// R3 · "w is strictly increasing", `forall|a: int, b: int| 0 <= a < b < w.len() ==> w[a] < w[b]`,
// changes the GOAL LIST as an invariant. A push keeps it only if the new value is larger than
// every entry already there, so the invariant also needs a fact that bounds all entries by the
// next value pushed: here every entry is an index already scanned, so below i.
fn r3_increasing(v: &Vec<u32>) -> (w: Vec<usize>)
    ensures
        forall|a: int, b: int| 0 <= a < b < w.len() ==> w[a] < w[b],
{
    let mut w: Vec<usize> = Vec::new();
    for i in 0..v.len()
        invariant
            forall|a: int, b: int| 0 <= a < b < w.len() ==> w[a] < w[b],  // ◀ R3
            forall|k: int| 0 <= k < w.len() ==> w[k] < i,  // ◀ R3
    {
        // ? assert(w.len() > 0 ==> w[w.len() - 1] < i);
        if v[i] % 2 == 0 {
            w.push(i);
        }
    }
    w
}

// R4 · "w contains exactly the values of the scanned part that pass the test", with the scanned
// part written v@.subrange(0, i as int), changes the GOAL LIST as an invariant. With the R1 group
// the verifier relates v@.subrange(0, i + 1) to v@.subrange(0, i as int) by itself. After the loop
// the invariant speaks of v@.subrange(0, v.len() as int); `=~=` turns that into v@. (Here the
// group sits in the loop body, so after the loop it is not known and the `=~=` step is needed
// for the direction "every even value of v is in w".)
fn r4_filter(v: &Vec<u64>) -> (w: Vec<u64>)
    ensures
        forall|x: u64| w@.contains(x) <==> (v@.contains(x) && x % 2 == 0),
{
    let mut w: Vec<u64> = Vec::new();
    for i in 0..v.len()
        invariant
            forall|x: u64| w@.contains(x) <==> (v@.subrange(0, i as int).contains(x) && x % 2 == 0),  // ◀ R4
    {
        broadcast use vstd::seq_lib::group_seq_properties;
        if v[i] % 2 == 0 {
            w.push(v[i]);
        }
    }
    // ? assert(forall|x: u64| w@.contains(x) ==> v@.contains(x));
    // ? assert(forall|x: u64| v@.contains(x) && x % 2 == 0 ==> w@.contains(x));
    assert(v@.subrange(0, v.len() as int) =~= v@);  // ◀ R4
    w
}

// R5 · a LINK invariant ties w's last entry to another quantity the loop tracks,
// `w.len() > 0 ==> w[w.len() - 1] == m`. It changes the GOAL LIST. The loop compares the next
// value with m, not with w's last entry, so without the link the verifier does not know that a
// value larger than m is larger than the entries of w. Guard the link by when it makes sense
// (here: w nonempty).
fn r5_records(v: &Vec<u64>) -> (w: Vec<u64>)
    ensures
        forall|a: int, b: int| 0 <= a < b < w.len() ==> w[a] < w[b],
{
    let mut w: Vec<u64> = Vec::new();
    let mut m: u64 = 0;  // the largest value pushed so far
    for i in 0..v.len()
        invariant
            forall|a: int, b: int| 0 <= a < b < w.len() ==> w[a] < w[b],
            w.len() > 0 ==> w[w.len() - 1] == m,  // ◀ R5
    {
        // ? assert(forall|k: int| 0 <= k < w.len() ==> w[k] <= m);
        if w.len() == 0 || v[i] > m {
            w.push(v[i]);
            m = v[i];
        }
    }
    w
}

// R6 · reading the last entry, `w[w.len() - 1]`, adds two goals to the GOAL LIST: `w.len() - 1`
// on usize must not underflow, and the index must be below w.len() (a precondition of `[]`).
// Both need w.len() > 0. An early return supplies it; so does `||`, which evaluates its right
// side only when the left side is false: in `w.len() == 0 || w[w.len() - 1] != 5` the read
// happens only when w is nonempty.
fn r6_last(w: &Vec<u64>) -> (r: u64)
    ensures
        w.len() > 0 ==> r == w[w.len() - 1],
{
    // ? let bad = w[w.len() - 1];
    // ? let ok = w.len() == 0 || w[w.len() - 1] != 5;
    if w.len() == 0 { return 0; }  // ◀ R6
    w[w.len() - 1]
}

// ==== Part W ==================================================================================

// W1 · R1 + R3 + R4 + R6: the records of v (each value larger than all before it), read from
//   w's last entry. invariant: w strictly increasing (R3); every value of w occurs in the scanned
//   part (R4, one direction only). Body: push v[i] when w is empty or v[i] is larger than w's
//   last entry, read behind the `||` (R6). After the loop nothing more: for this direction the
//   verifier finds the index in v@ by itself (the R4 probes show which direction needs `=~=`).
fn w1_records(v: &Vec<u64>) -> (w: Vec<u64>)
    ensures
        forall|a: int, b: int| 0 <= a < b < w.len() ==> w[a] < w[b],
        forall|x: u64| w@.contains(x) ==> v@.contains(x),
{
    let mut w: Vec<u64> = Vec::new();
    for i in 0..v.len()
        invariant
            forall|a: int, b: int| 0 <= a < b < w.len() ==> w[a] < w[b],  // ◀ W1
            forall|x: u64| w@.contains(x) ==> v@.subrange(0, i as int).contains(x),  // ◀ W1
    {
        broadcast use vstd::seq_lib::group_seq_properties;
        if w.len() == 0 || v[i] > w[w.len() - 1] {
            w.push(v[i]);
        }
    }
    w
}

} // verus!
