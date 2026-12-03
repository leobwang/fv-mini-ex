/* Guide for E086 (Split a slice into halves).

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
  - From a terminal: `tools/check-file verus/easy/E086_split_slice_in_halves/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E086` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Assumed: Verus basics (fn, proof fn, requires/ensures, u64/usize, Seq and subrange), E054
(slices &[T] with view s@, the sub-slice &s[a..b] and its bound goal a <= b <= s.len()).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// None: the experiments below work on slices s: &[u64] and sequences s: Seq<u64> directly.

// ==== Part R ==================================================================================

// R1 · `s.split_at(m)` changes the GOAL LIST and the CONTEXT. It adds the goal m <= s.len() (its
// precondition), and returns a pair of slices that borrow from s, the part before index m and
// the part from m on: afterwards p.0@ == s@.subrange(0, m) and p.1@ == s@.subrange(m, s.len()).
// The pair is a tuple: its type is written (&[u64], &[u64]), its parts are p.0 and p.1 (also in
// ensures), and `let (a, b) = s.split_at(m);` names them. Here p starts as (s, s), and the step
// cuts s after its first two elements.
fn r1_split_at(s: &[u64]) -> (p: (&[u64], &[u64]))
    requires
        s.len() >= 3,
    ensures
        p.0@ == s@.subrange(0, 2),
        p.1@ == s@.subrange(2, s.len() as int),
{
    // ? let bad = s.split_at(4);
    let mut p: (&[u64], &[u64]) = (s, s);
    p = s.split_at(2);  // ◀ R1
    // ? assert(p.1.len() == s.len() - 2);
    p
}

// R2 · the open ranges `&s[..m]` and `&s[m..]` change the GOAL LIST and the CONTEXT like `&s[a..b]`
// (E054): a missing start is 0, a missing end is s.len(). So `&s[..m]` has the view
// s@.subrange(0, m), `&s[m..]` has the view s@.subrange(m, s.len()), and each adds the goal
// m <= s.len(). Here the two pieces are the first element and the rest.
fn r2_open_ranges(s: &[u64]) -> (p: (&[u64], &[u64]))
    requires
        s.len() >= 3,
    ensures
        p.0@ == s@.subrange(0, 1),
        p.1@ == s@.subrange(1, s.len() as int),
{
    // ? let bad = &s[4..];
    let mut head: &[u64] = s;
    let mut tail: &[u64] = s;
    head = &s[..1];  // ◀ R2
    tail = &s[1..];  // ◀ R2
    // ? assert(tail.len() == s.len() - 1);
    (head, tail)
}

// R3 · `a + b` on sequences is concatenation: the elements of a, then those of b, in that order.
// Cutting s at any m with 0 <= m <= s.len() and concatenating the two subranges gives s back.
// The verifier proves it with no help when the `==` is written directly in an ensures (or an
// assert): it compares the two sequences element by element. The range `requires` changes the
// CONTEXT: without it subrange's bounds are not known, and nothing about the pieces follows.
proof fn r3_concat(s: Seq<u64>, m: int)
    requires
        0 <= m <= s.len(),  // ◀ R3
    ensures
        s.subrange(0, m) + s.subrange(m, s.len() as int) == s,
{
    // ? assert((s.subrange(0, m) + s.subrange(m, s.len() as int)).len() == s.len());
    // ? assert(s.subrange(m, s.len() as int) + s.subrange(0, m) == s);
}

} // verus!
