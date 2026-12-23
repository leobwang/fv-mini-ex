/* Guide for M079 (Binary heap push by sift-up).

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
  - From a terminal: `tools/check-file verus/medium/06_heap_data_structures/M079_heap_push_sift_up/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M079` runs every experiment and prints what it says.
  - To try a SKELETON checkpoint, copy your problem.rs (or solution.rs), edit the copy and run
    `tools/check-file <copy>` (it prints the whole output; plain `./check` prints the last 25
    lines and only the message and location of each earlier error).
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no heap, no parent index).
Assumed: Verus basics (fn, requires/ensures, while loops with invariants and decreases, u32/u64,
Vec and v@, v.set, spec fn), old(v)/final(v) on a `&mut` parameter, Seq::to_multiset and
`broadcast use` (E031).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A row of mugs on a counter: w: Vec<u32>, where w[i] is the temperature of the mug at place i.
// A mug is cold when its temperature is below 100. Which mugs are on the counter, ignoring their
// places, is the multiset w@.to_multiset(): a mug moved to another place leaves it unchanged.

// ==== Part R ==================================================================================

// R1 · `broadcast use vstd::seq_lib::group_to_multiset_ensures;` changes the CONTEXT: vstd's
// to_multiset facts become known in this fn. Without it `w.push(t)` gives only w@ == old w@.push(t)
// (a sequence fact); with it, also "the multiset gained one copy of t" (.insert(t)).
fn r1_add_mug(w: &mut Vec<u32>, t: u32)
    ensures
        final(w)@ == old(w)@.push(t),
        final(w)@.to_multiset() == old(w)@.to_multiset().insert(t),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;  // ◀ R1
    w.push(t);
    // ? assert(w@ == old(w)@.push(t));
}

// R2 · two `w.set` calls with the old values read first exchange two places. That changes the
// CONTEXT: w@ is the old w@ with two updates. The multiset is unchanged, but only with R1's group
// switched on: it says how each update changes the multiset, and that the value taken out was
// there. A fn whose `ensures` states both facts is the form a loop can use (W1): inside a loop,
// two inline sets lose the multiset (cheatsheet, Traps).
fn r2_pass_left(w: &mut Vec<u32>, k: usize)
    requires
        0 < k < old(w).len(),
    ensures
        final(w)@ == old(w)@.update(k - 1, old(w)@[k as int]).update(k as int, old(w)@[k - 1]),
        final(w)@.to_multiset() == old(w)@.to_multiset(),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;  // ◀ R2
    let a = w[k - 1];
    let b = w[k];
    w.set(k - 1, b);
    w.set(k, a);  // ◀ R2
}

// R3 · a `while` condition that reads the Vec, on an index that halves, changes the GOAL LIST. The
// reads `w[..]` in the condition are index goals, proved from the invariant alone (k < w.len()).
// `decreases k` is the termination measure: each pass must make k smaller and keep it >= 0.
// After the loop the verifier knows the condition is false: k == 0, or the mug at k / 2 is cold.
fn r3_back_by_halves(w: &Vec<u32>, k0: usize) -> (k: usize)
    requires
        k0 < w.len(),
    ensures
        k < w.len(),
        k == 0 || w[(k / 2) as int] < 100,
{
    let mut k = k0;
    while k > 0 && w[k / 2] >= 100
        invariant
            k < w.len(),  // ◀ R3
        decreases k,  // ◀ R3
    {
        k = k / 2;
    }
    // ? assert(!(k > 0 && w[(k / 2) as int] >= 100));
    k
}

// R4 · an invariant `forall|i| … && i != k ==> P(i)` says "P holds everywhere except at k", where
// k is the place the loop is working on. That changes the GOAL LIST: the loop has to keep P only at
// the places it is done with, and when k moves, the place it leaves must satisfy P. Here one hot mug
// at k is passed to the end of the row; every other mug is cold. At the end k is the last place.
fn r4_pass_hot(w: &mut Vec<u32>, k0: usize)
    requires
        k0 < old(w).len(),
        forall|i: int| 0 <= i < old(w).len() && i != k0 ==> old(w)[i] < 100,
    ensures
        final(w).len() == old(w).len(),
        forall|i: int| 0 <= i < final(w).len() - 1 ==> final(w)[i] < 100,
{
    let mut k = k0;
    while k + 1 < w.len()
        invariant
            w.len() == old(w).len(),
            k < w.len(),
            forall|i: int| 0 <= i < w.len() && i != k ==> w[i] < 100,  // ◀ R4
        decreases w.len() - k,
    {
        // ? assert(forall|i: int| 0 <= i < w.len() ==> w[i] < 100);
        let hot = w[k];
        let next = w[k + 1];
        w.set(k + 1, hot);
        w.set(k, next);
        // ? assert(w[k as int] < 100);
        k = k + 1;
    }
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R4: put a mug of any temperature t at the end of the row, then pass it to the
// front with R2's exchange. Afterwards the row holds the old mugs plus t (the multiset invariant,
// kept by R2's `ensures`), and every mug but the front one is cold (R4's except-at-k invariant).
fn w1_new_mug_to_front(w: &mut Vec<u32>, t: u32)
    requires
        old(w).len() < usize::MAX,
        forall|i: int| 0 <= i < old(w).len() ==> old(w)[i] < 100,
    ensures
        final(w)@.to_multiset() == old(w)@.to_multiset().insert(t),
        forall|i: int| 0 < i < final(w).len() ==> final(w)[i] < 100,
{
    r1_add_mug(w, t);
    let mut k: usize = w.len() - 1;
    while k > 0
        invariant
            k < w.len(),
            w@.to_multiset() == old(w)@.to_multiset().insert(t),  // ◀ W1
            forall|i: int| 0 <= i < w.len() && i != k ==> w[i] < 100,  // ◀ W1
        decreases k,
    {
        r2_pass_left(w, k);
        k = k - 1;
    }
}

} // verus!
