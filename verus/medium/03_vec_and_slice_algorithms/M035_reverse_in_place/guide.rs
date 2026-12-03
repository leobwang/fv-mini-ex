/* Guide for M035 (Reverse in place).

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
  - From a terminal: `tools/check-file verus/medium/03_vec_and_slice_algorithms/M035_reverse_in_place/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M035` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no reversal).
Assumed: Verus basics (fn, requires/ensures, while loops with invariants and decreases, usize,
Vec and v@, indexing v[i]).
*/
use vstd::prelude::*;

verus! {

// The guide's objects are small exec functions on a `&mut Vec<u64>` w: halve the first entry,
// zero every entry, halve every entry, set one entry, swap two entries, fill both ends, and swap
// the two halves.

// ==== Part R ==================================================================================

// R1 · a `&mut w` parameter: `old(w)` and `final(w)` in the `ensures` change the GOAL LIST of the
// function, and what its CALLERS know. old(w) is w at entry, final(w) is w at exit; in the body,
// `w` is the current value. A caller knows about w afterwards only what the ensures say about
// final(w): leave out the length and the caller cannot index w any more.
fn r1_halve_first(w: &mut Vec<u64>)
    requires
        old(w).len() > 0,
    ensures
        final(w).len() == old(w).len(),  // ◀ R1
        final(w)[0] == old(w)[0] / 2,
{
    // ? assert(w.len() == old(w).len());
    let x = w[0];
    w.set(0, x / 2);
}

fn r1_caller(w: &mut Vec<u64>) -> (y: u64)
    requires
        old(w).len() > 1,
{
    r1_halve_first(w);
    // ? assert(w[1] == old(w)[1]);
    w[1]
}

// R2 · the mirror index `n - 1 - i` on usize adds an OVERFLOW (underflow) goal: it is safe only
// when i < n. A bound `i < n / 2` gives more: i < n - 1 - i, so i and its mirror are two
// different entries, and the left half [0, i] never meets the right half [n - 1 - i, n).
fn r2_mirror(n: usize, i: usize) -> (j: usize)
    requires
        i < n / 2,  // ◀ R2
    ensures
        j == n - 1 - i,
        i < j,
{
    // ? assert(i + 1 < n - i);
    n - 1 - i
}

// R3 · a loop that changes w forgets everything about w, its length included (the loop goal list
// of ANNOTATION_EFFECTS.md). `set` keeps the length, but only an invariant `w.len() == n` carries
// that across passes; without it every w[i] and w.set(i, ..) in the body loses its precondition.
fn r3_zero(w: &mut Vec<u64>)
    ensures
        final(w).len() == old(w).len(),
        forall|k: int| 0 <= k < final(w).len() ==> final(w)[k] == 0,
{
    let n = w.len();
    let mut i: usize = 0;
    while i < n
        invariant
            w.len() == n,  // ◀ R3
            i <= n,
            forall|k: int| 0 <= k < i ==> w[k] == 0,
        decreases n - i,
    {
        // ? assert(i < w.len());
        w.set(i, 0);
        i += 1;
    }
}

// R4 · `old(w)` in a loop invariant relates the current w to w at entry. A loop that reads w[i]
// before it overwrites it needs the UNTOUCHED part `forall|k: int| i <= k < n ==> w[k] == old(w)[k]`
// next to the DONE part: without it the verifier does not know that the w[i] it reads is still
// the entry value, so the done part is not maintained.
fn r4_halve_all(w: &mut Vec<u64>)
    ensures
        final(w).len() == old(w).len(),
        forall|k: int| 0 <= k < old(w).len() ==> final(w)[k] == old(w)[k] / 2,
{
    let n = w.len();
    let mut i: usize = 0;
    while i < n
        invariant
            w.len() == n,
            i <= n,
            forall|k: int| 0 <= k < i ==> w[k] == old(w)[k] / 2,
            forall|k: int| i <= k < n ==> w[k] == old(w)[k],  // ◀ R4
        decreases n - i,
    {
        // ? assert(w[i as int] == old(w)[i as int]);
        let x = w[i];
        w.set(i, x / 2);
        i += 1;
    }
}

// R5 · `w.set(k, x)` changes the CONTEXT: w@ becomes w@.update(k, x). So the length is unchanged,
// w[k] == x, and every other entry keeps its value. Its precondition is k < w.len().
fn r5_set(w: &mut Vec<u64>)
    requires
        old(w).len() == 3,
    ensures
        final(w)[1] == 7,
        final(w)[2] == old(w)[2],
{
    w.set(1, 7);  // ◀ R5
    // ? assert(w.len() == 3);
    // ? assert(w[0] == old(w)[0]);
    // ? assert(w@ =~= old(w)@.update(1, 7));
}

// R6 · a swap reads BOTH entries into locals before writing either: after `w.set(i, b)` the old
// w[i] is gone from w, but the local `a` still holds it. (Verus supports neither `slice::swap` nor
// `std::mem::replace`.) When i == j the two writes store the same value, so the swap is still right.
fn r6_swap(w: &mut Vec<u64>, i: usize, j: usize)
    requires
        i < old(w).len(),
        j < old(w).len(),
    ensures
        final(w).len() == old(w).len(),
        final(w)[i as int] == old(w)[j as int],
        final(w)[j as int] == old(w)[i as int],
        forall|k: int| 0 <= k < old(w).len() && k != i && k != j ==> final(w)[k] == old(w)[k],
{
    let a = w[i];
    let b = w[j];
    w.set(i, b);
    // ? assert(w[j as int] == old(w)[i as int]);
    w.set(j, a);  // ◀ R6
    // ? assert(a == old(w)[i as int]);
}

// ==== Part W ==================================================================================

// W1 · R2 + R3 + R4: fill w from both ends at once, 1 on the left and 2 on the right, i < n / 2.
//   in the body: the left index i and its mirror n - 1 - i (R2);
//   invariant: the length (R3); the done left part [0, i), the done right part [n - i, n), and
//   the untouched middle [i, n - i) (R4).
fn w1_fill_ends(w: &mut Vec<u64>)
    ensures
        final(w).len() == old(w).len(),
        forall|k: int| 0 <= k < old(w).len() / 2 ==> final(w)[k] == 1,
        forall|k: int| old(w).len() - old(w).len() / 2 <= k < old(w).len() ==> final(w)[k] == 2,
        old(w).len() % 2 == 1 ==> final(w)[(old(w).len() / 2) as int] == old(w)[(old(w).len() / 2) as int],
{
    let n = w.len();
    let mut i: usize = 0;
    while i < n / 2
        invariant
            w.len() == n,  // ◀ W1
            i <= n / 2,
            forall|k: int| 0 <= k < i ==> w[k] == 1,  // ◀ W1
            forall|k: int| n - i <= k < n ==> w[k] == 2,  // ◀ W1
            forall|k: int| i <= k < n - i ==> w[k] == old(w)[k],  // ◀ W1
        decreases n / 2 - i,
    {
        w.set(i, 1);
        w.set(n - 1 - i, 2);
        i += 1;
    }
}

// W2 · R3 + R4 + R6: swap the two halves of an even-length w, entry k with entry k + h, h = n / 2.
//   invariant: the length and h == n / 2 (R3); the done parts [0, i) and [h, h + i), the untouched
//   parts [i, h) and [h + i, n) (R4); in the body: the two-read swap (R6).
fn w2_swap_halves(w: &mut Vec<u64>)
    requires
        old(w).len() % 2 == 0,
    ensures
        final(w).len() == old(w).len(),
        forall|k: int| 0 <= k < old(w).len() / 2 ==> final(w)[k] == old(w)[k + old(w).len() / 2],
        forall|k: int| old(w).len() / 2 <= k < old(w).len() ==> final(w)[k] == old(w)[k - old(w).len() / 2],
{
    let n = w.len();
    let h = n / 2;
    let mut i: usize = 0;
    while i < h
        invariant
            w.len() == n,
            h == n / 2,
            forall|k: int| 0 <= k < i ==> w[k] == old(w)[k + h],
            forall|k: int| h <= k < h + i ==> w[k] == old(w)[k - h],
            forall|k: int| i <= k < h ==> w[k] == old(w)[k],  // ◀ W2
            forall|k: int| h + i <= k < n ==> w[k] == old(w)[k],  // ◀ W2
        decreases h - i,
    {
        let a = w[i];
        let b = w[i + h];
        w.set(i, b);
        w.set(i + h, a);  // ◀ W2
        i += 1;
    }
}

} // verus!
