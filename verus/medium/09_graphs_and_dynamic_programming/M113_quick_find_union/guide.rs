/* Guide for M113 (Quick-find union).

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
  - From a terminal: `tools/check-file verus/medium/09_graphs_and_dynamic_programming/M113_quick_find_union/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M113` runs every experiment and prints what it says.
  - To try a SKELETON checkpoint on the exercise itself: edit problem.rs in place, save, run
    `./check -v verus M113` (the whole output; plain `./check` shows only the last 25 lines), then
    undo. (tools/check-file accepts only the folder's own files, not a scratch copy.)
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no labels, no union).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, u32/usize, Vec and v@,
spec fn), loop isolation (a loop does not see the function's `requires`), &mut with old/final
(E024, M035), v.set and in-place invariants split at i (E025). R1–R3 recap those; R4 and the
two-variable clause of W1 are new.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A row of pixels t: Vec<u32>; t[k] is the colour of pixel k.
// capped(x, c) = x lowered to at most c.
pub open spec fn capped(x: u32, c: u32) -> u32 {
    if x > c { c } else { x }
}

// alike(s, x, y) = pixels x and y have the same colour in s.
pub open spec fn alike(s: Seq<u32>, x: int, y: int) -> bool {
    s[x] == s[y]
}

// ==== Part R ==================================================================================

// R1 · `t.set(i, x)` on `t: &mut Vec<u32>` changes the CONTEXT: afterwards t@ is the old t@ with
// entry i replaced by x (`update`): the same length, every other entry unchanged. It needs
// i < t.len(). In the `ensures`, old(t) is t at the start of the function and final(t) at the end.
fn r1_set(t: &mut Vec<u32>, i: usize)
    requires
        i < old(t).len(),
    ensures
        final(t).len() == old(t).len(),
        final(t)[i as int] == 0,
        forall|k: int| 0 <= k < old(t).len() && k != i ==> #[trigger] final(t)[k] == old(t)[k],
{
    t.set(i, 0);  // ◀ R1
    // ? assert(t@ == old(t)@.update(i as int, 0));
}

// R2 · `t.len() == n` in the invariant of a loop that writes t changes the GOAL LIST. Inside and
// after the loop, a variable the loop modifies is described only by the invariant, even its length:
// `set` keeps the length, but the verifier forgets it at the loop head. Without the invariant, the
// index goal of t.set(i, ..) (i < t.len()) and any length postcondition fail.
fn r2_len(t: &mut Vec<u32>)
    ensures
        final(t).len() == old(t).len(),
{
    let n = t.len();
    for i in 0..n
        invariant
            t.len() == n,  // ◀ R2
    {
        t.set(i, 0);
    }
}

// R3 · `old(t)` inside a loop invariant means t at the start of the FUNCTION, not of the loop. An
// in-place pass over t keeps two invariants, split at i: the scanned part has its new value,
// written as a function of old(t)[k], and the rest still has its old value. The second one is what
// the body reads at t[i]; the first one becomes the postcondition at i = n. Both change the GOAL
// LIST.
fn r3_cap(t: &mut Vec<u32>, c: u32)
    ensures
        final(t).len() == old(t).len(),
        forall|k: int| 0 <= k < old(t).len() ==> #[trigger] final(t)[k] == capped(old(t)[k], c),
{
    let n = t.len();
    for i in 0..n
        invariant
            t.len() == n,
            forall|k: int| 0 <= k < i ==> #[trigger] t[k] == capped(old(t)[k], c),  // ◀ R3
            forall|k: int| i <= k < n ==> #[trigger] t[k] == old(t)[k],  // ◀ R3
    {
        if t[i] > c {
            t.set(i, c);
        }
    }
}

// R4 · a value saved before the loop, `let c = t[p];`, changes the CONTEXT. c is a plain local the
// loop never writes, while t[p] may be overwritten by the loop. Inside the loop nothing ties t[p]
// to c, nor c to old(t)[p], and even reading t[p] fails: p < t.len() came from `requires`, which
// the loop does not see (loop isolation). After the loop, facts from before it about variables it
// does not modify are known again, so `c == old(t)[p]` holds there with no invariant.
fn r4_saved(t: &mut Vec<u32>, p: usize) -> (c: u32)
    requires
        p < old(t).len(),
    ensures
        c == old(t)[p as int],
{
    let c = t[p];
    let n = t.len();
    for i in 0..n
        invariant
            t.len() == n,
    {
        // ? assert(t[p as int] == c);
        // ? assert(c == old(t)[p as int]);
        // ? let d = t[p];
        t.set(i, 0);
    }
    // ? assert(old(t)[p as int] == c);
    c
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3 + R4: erase the bright pixels. Every pixel at least as bright as pixel p was
//   becomes 0, the others keep theirs. p's colour is saved first (R4): t[p] itself is erased, so a
//   loop that compared against t[p] would, once past p, compare against 0 and erase everything.
//   Invariants: the length (R2), the scanned part and the rest (R3). The two clauses over pairs
//   (bright pixels now share a colour; two dark pixels are alike now iff they were before) need
//   no step of their own: the verifier uses the per-pixel clause at x and at y, in both directions.
fn w1_erase_bright(t: &mut Vec<u32>, p: usize)
    requires
        p < old(t).len(),
    ensures
        final(t).len() == old(t).len(),
        forall|k: int| 0 <= k < old(t).len() ==> #[trigger] final(t)[k] == if old(t)[k] >= old(t)[p as int] { 0 } else { old(t)[k] },
        forall|x: int, y: int| 0 <= x < old(t).len() && 0 <= y < old(t).len()
            && old(t)[x] >= old(t)[p as int] && old(t)[y] >= old(t)[p as int] ==> #[trigger] alike(final(t)@, x, y),
        forall|x: int, y: int| 0 <= x < old(t).len() && 0 <= y < old(t).len()
            && old(t)[x] < old(t)[p as int] && old(t)[y] < old(t)[p as int]
            ==> (#[trigger] alike(final(t)@, x, y) <==> alike(old(t)@, x, y)),
{
    let c = t[p];
    let n = t.len();
    for i in 0..n
        invariant
            t.len() == n,  // ◀ W1
            forall|k: int| 0 <= k < i ==> #[trigger] t[k] == if old(t)[k] >= c { 0 } else { old(t)[k] },  // ◀ W1
            forall|k: int| i <= k < n ==> #[trigger] t[k] == old(t)[k],  // ◀ W1
    {
        // ? if t[i] >= t[p] { t.set(i, 0); }
        if t[i] >= c {
            t.set(i, 0);
        }
    }
}

} // verus!
