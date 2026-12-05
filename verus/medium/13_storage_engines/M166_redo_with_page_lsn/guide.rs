/* Guide for M166 (Redo replay with the pageLSN test).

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
  - From a terminal: `tools/check-file verus/medium/13_storage_engines/M166_redo_with_page_lsn/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M166` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (counters that are reset, a
table of best scores; no pages and no log records).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, u8/u32/u64/usize, Vec and
v@, v.set, spec fn, proof fn, forall), and M037's drop_last unfolding (R6 is a refresher).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// Hit counters that saturate: t[k] counts the accesses to slot k, but it stops at 100.
// bump(t, k) is one access to slot k: add 1 to t[k], unless k is out of range or t[k] is already
// 100 (then nothing changes).
spec fn bump(t: Seq<u32>, k: int) -> Seq<u32> {
    if 0 <= k < t.len() && t[k] < 100 {
        t.update(k, (t[k] + 1) as u32)
    } else {
        t
    }
}

// zero(t, k) resets slot k to 0 (nothing changes if k is out of range). resets(t, a) replays a
// list of resets a (slot numbers) from t, in order. Like most recursive spec fns on sequences it
// peels off the LAST reset.
spec fn zero(t: Seq<u32>, k: int) -> Seq<u32> {
    if 0 <= k < t.len() { t.update(k, 0) } else { t }
}

spec fn resets(t: Seq<u32>, a: Seq<u8>) -> Seq<u32>
    decreases a.len(),
{
    if a.len() == 0 { t } else { zero(resets(t, a.drop_last()), a.last() as int) }
}

// A table of best scores: b[k] = (score, round) is the best score slot k has seen and the round it
// came in. best(b, sc, k, r) is one submission of score sc to slot k in round r: it replaces b[k]
// by (sc, r) only when k is in range and sc beats the stored score; otherwise nothing changes.
spec fn best(b: Seq<(u32, u32)>, sc: u32, k: int, r: u32) -> Seq<(u32, u32)> {
    if 0 <= k < b.len() && sc > b[k].0 { b.update(k, (sc, r)) } else { b }
}

// ==== Part R ==================================================================================

// R1 · tuples change the CONTEXT: `let (k, x) = v[i];` names the fields of entry i, so k == v[i].0
// and x == v[i].1 are known. `w.set(j, (x, true))` writes a whole tuple: afterwards
// w@ == old(w)@.update(j, (x, true)), every other entry unchanged. Spec code reads a field with
// `.0`, `.1`, …, and writes a tuple as `(a, b)`.
fn r1_tuples(w: &mut Vec<(u32, bool)>, v: &Vec<(u8, u32)>, i: usize)
    requires
        i < v.len(),
        v[i as int].0 < old(w).len(),
    ensures
        final(w)@ == old(w)@.update(v[i as int].0 as int, (v[i as int].1, true)),
{
    let (k, x) = v[i];
    // ? assert(k == v[i as int].0 && x == v[i as int].1);
    w.set(k as usize, (x, true));  // ◀ R1
}

// R2 · an early `return` when the guard fails changes the CONTEXT of the lines below it: there
// the guard is known to hold. It is how exec code follows a spec of the shape
// `if guard { s.update(..) } else { s }`: skip, or write. Without it the write happens always,
// which the `else` branch of the spec rules out.
fn r2_guard(t: &mut Vec<u32>, k: usize)
    requires
        k < old(t).len(),
    ensures
        final(t)@ == bump(old(t)@, k as int),
{
    if t[k] >= 100 { return; }  // ◀ R2
    // ? assert(t[k as int] < 100);
    let c = t[k];
    t.set(k, c + 1);
}

// R3 · a `&mut` Vec that a loop changes with `set` changes the CONTEXT inside and after the loop:
// only the invariant describes it, even its length. `t.len() == 4` in the invariant brings the
// length back, so `t.set(i, …)` is in bounds.
fn r3_len(t: &mut Vec<u32>)
    requires
        old(t).len() == 4,
    ensures
        final(t).len() == 4,
        forall|k: int| 0 <= k < 4 ==> final(t)[k] == 0,
{
    for i in 0..4
        invariant
            t.len() == 4,  // ◀ R3
            forall|k: int| 0 <= k < i ==> t[k] == 0,
    {
        t.set(i, 0);
    }
}

// R4 · inside a loop the function's `requires` are NOT known (loop isolation), and that includes a
// `forall` about an input the loop only reads. Restate it in the invariant: there it holds
// trivially at the start, and every pass may use it.
fn r4_restate(t: &mut Vec<u32>, a: &Vec<u8>)
    requires
        old(t).len() == 4,
        forall|j: int| 0 <= j < a.len() ==> #[trigger] a[j] < 4,
    ensures
        final(t).len() == 4,
{
    for i in 0..a.len()
        invariant
            t.len() == 4,
            forall|j: int| 0 <= j < a.len() ==> #[trigger] a[j] < 4,  // ◀ R4
    {
        let k = a[i];
        t.set(k as usize, 0);
    }
}

// R5 · `old(t)` in a loop invariant changes the GOAL LIST: it means t at the start of the
// FUNCTION, not of the loop, so the invariant can relate the current t to the original one. Here
// the untouched part still equals the original, which is what the next pass reads.
fn r5_old(t: &mut Vec<u32>)
    requires
        old(t).len() == 4,
        forall|k: int| 0 <= k < 4 ==> old(t)[k] < 100,
    ensures
        forall|k: int| 0 <= k < 4 ==> final(t)[k] == old(t)[k] + 1,
{
    for i in 0..4
        invariant
            t.len() == 4,
            forall|k: int| 0 <= k < 4 ==> old(t)[k] < 100,
            forall|k: int| 0 <= k < i ==> t[k] == old(t)[k] + 1,
            forall|k: int| i <= k < 4 ==> t[k] == old(t)[k],  // ◀ R5
    {
        // ? assert(t[i as int] == old(t)[i as int]);
        let c = t[i];
        t.set(i, c + 1);
    }
}

// R6 · `assert(a.subrange(0, k + 1).drop_last() =~= a.subrange(0, k));` changes the CONTEXT. To
// unfold resets(t, a.subrange(0, k + 1)) one reset, the verifier needs "the longer prefix without
// its last element is the shorter prefix". It does not see that by itself: `=~=` makes it compare
// the two sequences element by element, and afterwards the unfolding works.
proof fn r6_unfold(t: Seq<u32>, a: Seq<u8>, k: int)
    requires
        0 <= k < a.len(),
    ensures
        resets(t, a.subrange(0, k + 1)) == zero(resets(t, a.subrange(0, k)), a[k] as int),
{
    assert(a.subrange(0, k + 1).drop_last() =~= a.subrange(0, k));  // ◀ R6
}

// ==== Part W ==================================================================================

// W1 · R3 + R4 + R5 + R6: replay a list of resets into the counters, in place. Every reset is
// written; there is no test.
//   invariant: the length (R3), the restated slot bound (R4), and "t is the original counters
//   with the first i resets replayed" (R5's old(t)); in the body: unfold resets one step (R6),
//   then the write; after the loop: the replayed prefix is all of a.
fn w1_replay(t: &mut Vec<u32>, a: &Vec<u8>)
    requires
        old(t).len() == 4,
        forall|j: int| 0 <= j < a.len() ==> #[trigger] a[j] < 4,
    ensures
        final(t)@ == resets(old(t)@, a@),
{
    for i in 0..a.len()
        invariant
            t.len() == 4,
            forall|j: int| 0 <= j < a.len() ==> #[trigger] a[j] < 4,
            t@ == resets(old(t)@, a@.subrange(0, i as int)),  // ◀ W1
    {
        assert(a@.subrange(0, i + 1).drop_last() =~= a@.subrange(0, i as int));  // ◀ W1
        t.set(a[i] as usize, 0);
    }
    // ? assert(t@ == resets(old(t)@, a@));
    assert(a@.subrange(0, a.len() as int) =~= a@);  // ◀ W1
}

// W2 · R1 + R2: one submission into the table of best scores. The test reads the current entry's
// first field; the write stores a whole pair. The early `return` skips the write when the score
// does not beat the stored one (an equal score does not).
fn w2_submit(b: &mut Vec<(u32, u32)>, sc: u32, k: u8, r: u32)
    requires
        (k as int) < old(b).len(),
    ensures
        final(b)@ == best(old(b)@, sc, k as int, r),
{
    if sc <= b[k as usize].0 { return; }  // ◀ W2
    // ? assert(sc > b[k as int].0);
    b.set(k as usize, (sc, r));  // ◀ W2
}

} // verus!
