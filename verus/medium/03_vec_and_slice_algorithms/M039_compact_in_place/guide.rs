/* Guide for M039 (Remove a value in place).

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
  - From a terminal: `tools/check-file verus/medium/03_vec_and_slice_algorithms/M039_compact_in_place/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M039` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no value is removed in place).
Assumed: Verus basics (fn, requires/ensures, while and for loops with invariants, u64, Vec and
v@, push, spec fn, proof fn), and `old(v)`/`final(v)` for a `&mut` parameter.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// evens(t) = the even elements of t, in order. Like most recursive spec fns on sequences it peels
// off the LAST element: evens(t) is evens(t.drop_last()), with t.last() pushed back if it is even.
pub open spec fn evens(t: Seq<u64>) -> Seq<u64>
    decreases t.len(),
{
    if t.len() == 0 {
        Seq::empty()
    } else if t.last() % 2 == 0 {
        evens(t.drop_last()).push(t.last())
    } else {
        evens(t.drop_last())
    }
}

// ==== Part R ==================================================================================

// R1 · `s[i] = y` on a `&mut [u64]` slice changes the CONTEXT: s@ becomes s@.update(i, y), so
// s[i] == y and every other entry keeps its value. It first adds the goal i < s.len() ("index in
// bounds"). A slice never changes its length, so final(s).len() == 3 here needs no step.
fn r1_write(s: &mut [u64])
    requires
        s.len() == 3,
    ensures
        final(s).len() == 3,
        final(s)[1] == 7,
        final(s)[2] == old(s)[2],
{
    s[1] = 7;  // ◀ R1
    // ? assert(s@ =~= old(s)@.update(1, 7));
    // ? s[3] = 0;
}

// R2 · a loop that writes into s forgets everything about s, its length included. The invariant
// `s.len() == old(s).len()` carries the length across passes: with it, `for i in 0..s.len()`
// gives i < s.len() in the body, so s[i] is in bounds, and after the loop every k < old(s).len()
// is a valid index of final(s).
fn r2_zero(s: &mut [u64])
    ensures
        forall|k: int| 0 <= k < old(s).len() ==> final(s)[k] == 0,
{
    for i in 0..s.len()
        invariant
            s.len() == old(s).len(),  // ◀ R2
            forall|k: int| 0 <= k < i ==> s[k] == 0,
    {
        // ? assert(i < s.len());
        s[i] = 0;
    }
}

// R3 · two pointers: the loop's r READS every entry once, and a write index w moves on only
// sometimes. `w <= r` in the invariant changes the GOAL LIST (one more invariant to keep) and pays
// for itself: in the body w <= r < s.len(), so `s[w] = ..` is in bounds, and w <= s.len() after.
fn r3_big_to_front(s: &mut [u64]) -> (w: usize)
    ensures
        w <= old(s).len(),
        forall|k: int| 0 <= k < w ==> final(s)[k] > 100,
{
    let mut w: usize = 0;
    for r in 0..s.len()
        invariant
            s.len() == old(s).len(),
            w <= r,  // ◀ R3
            forall|k: int| 0 <= k < w ==> s[k] > 100,
    {
        let y = s[r];
        if y > 100 {
            // ? assert(w < s.len());
            s[w] = y;
            w = w + 1;
        }
    }
    w
}

// R4 · `old(s)` in a loop invariant: the UNREAD SUFFIX `forall|k: int| r <= k < s.len() ==>
// s[k] == old(s)[k]` says the entries the loop has not read yet still hold their entry values.
// The loop reads s[r] after writing below r; without the suffix the verifier does not know that
// value is old(s)[r], and the done part is not maintained.
fn r4_shift_left(s: &mut [u64])
    requires
        s.len() > 0,
    ensures
        forall|k: int| 0 <= k < old(s).len() - 1 ==> final(s)[k] == old(s)[k + 1],
{
    for r in 1..s.len()
        invariant
            s.len() == old(s).len(),
            forall|k: int| 0 <= k < r - 1 ==> s[k] == old(s)[k + 1],
            forall|k: int| r <= k < s.len() ==> s[k] == old(s)[k],  // ◀ R4
    {
        // ? assert(s[r as int] == old(s)[r as int]);
        let y = s[r];
        s[r - 1] = y;
    }
}

// R5 · `assert(t.subrange(0, k + 1).drop_last() =~= t.subrange(0, k));` changes the CONTEXT. To
// unfold evens(t.subrange(0, k + 1)) one element, the verifier needs "the longer prefix without
// its last element is the shorter prefix". Inside evens(..)'s argument it never tries to prove
// that. The assert makes it a goal, proved element by element, and then a known fact. (Written
// directly in an assert, `==` is proved the same way; `=~=` says so explicitly.)
proof fn r5_unfold(t: Seq<u64>, k: int)
    requires
        0 <= k < t.len(),
    ensures
        evens(t.subrange(0, k + 1)) == if t[k] % 2 == 0 {
            evens(t.subrange(0, k)).push(t[k])
        } else {
            evens(t.subrange(0, k))
        },
{
    assert(t.subrange(0, k + 1).drop_last() =~= t.subrange(0, k));  // ◀ R5
}

// R6 · `assert(t.subrange(0, t.len() as int) =~= t);` changes the CONTEXT: the prefix of full
// length is t itself. A loop invariant about the read prefix ends at the whole range, and a spec
// fn applied to it, evens(t.subrange(0, t.len())), is not seen to be evens(t) without this step.
proof fn r6_whole(t: Seq<u64>)
    ensures
        evens(t.subrange(0, t.len() as int)) == evens(t),
{
    assert(t.subrange(0, t.len() as int) =~= t);  // ◀ R6
}

// ==== Part W ==================================================================================

// W1 · R2 + R3 + R4: keep the entries at even positions, moved to the front in place. The write
//   index is exactly w == (r + 1) / 2 here, so it trails r (R3).
//   invariant: the length (R2); the done part [0, w) and the unread suffix [r, s.len()) (R4).
fn w1_even_positions(s: &mut [u64]) -> (w: usize)
    ensures
        w <= old(s).len(),
        forall|k: int| 0 <= k < w ==> final(s)[k] == old(s)[2 * k],
{
    let mut w: usize = 0;
    for r in 0..s.len()
        invariant
            s.len() == old(s).len(),  // ◀ W1
            w == (r + 1) / 2,  // ◀ W1
            forall|k: int| 0 <= k < w ==> s[k] == old(s)[2 * k],  // ◀ W1
            forall|k: int| r <= k < s.len() ==> s[k] == old(s)[k],  // ◀ W1
    {
        if r % 2 == 0 {
            let y = s[r];
            s[w] = y;
            w = w + 1;
        }
    }
    w
}

// W2 · R5 + R6: collect the even elements of a slice into a new Vec, out@ == evens(v@).
//   invariant: out is evens of the read prefix v@.subrange(0, i); an `==` between two sequences
//   written in the invariant itself is proved element by element, so out.push(..) needs no step.
//   in the body: unfold evens one element (R5); after the loop: the read prefix is all of v (R6).
fn w2_collect_evens(v: &[u64]) -> (out: Vec<u64>)
    ensures
        out@ == evens(v@),
{
    let mut out: Vec<u64> = Vec::new();
    for i in 0..v.len()
        invariant
            out@ == evens(v@.subrange(0, i as int)),  // ◀ W2
    {
        assert(v@.subrange(0, i + 1).drop_last() =~= v@.subrange(0, i as int));  // ◀ W2
        if v[i] % 2 == 0 {
            out.push(v[i]);
        }
    }
    // ? assert(out@ == evens(v@));
    assert(v@.subrange(0, v.len() as int) =~= v@);  // ◀ W2
    out
}

} // verus!
