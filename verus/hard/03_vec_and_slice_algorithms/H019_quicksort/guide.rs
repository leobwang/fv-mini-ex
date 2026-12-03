/* Guide for H019 (Quicksort on a slice).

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
  - From a terminal: `tools/check-file verus/hard/03_vec_and_slice_algorithms/H019_quicksort/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H019` runs every experiment and prints what it says.
    `tools/guide_sync.py --verify FILE` (or `--folder PATH`) verifies a scratch copy: tools/check-file
    accepts only the four files of a problem folder, so a SKELETON checkpoint experiment otherwise
    edits problem.rs in place.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no pivot, no ordering between
entries, no three-piece split, no recursion on the pieces).
Assumed: Verus basics (fn, requires/ensures, while and for loops with invariants, u64, usize,
slices and s@, spec fn, proof fn, `assert forall … implies … by { }`), `old(s)`/`final(s)` for a
`&mut` parameter, and writing into a slice with `s[i] = x` (E085, M039).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A slice of sensor readings (u64). all_even(t): every reading in t is even.
pub open spec fn all_even(t: Seq<u64>) -> bool {
    forall|k: int| 0 <= k < t.len() ==> t[k] % 2 == 0
}

// ==== Part R ==================================================================================

// R1 · `broadcast use vstd::seq_lib::group_to_multiset_ensures;` changes the CONTEXT: it makes
// vstd's facts about to_multiset known, among them that s@.update(i, a) has the multiset of s@
// with s@[i] taken out and a put in. So a hand-written swap (two reads, two writes) keeps the
// multiset. Without the group nothing at all is known about to_multiset. A `broadcast use` in a
// fn body does not reach the body of a later loop: this one sits inside the loop body.
// The loop moves the first reading to the end by swapping neighbours.
fn r1_bubble_first(s: &mut [u64])
    ensures
        old(s).len() == final(s).len(),
        old(s)@.to_multiset() == final(s)@.to_multiset(),
{
    for r in 1..s.len()
        invariant
            s.len() == old(s).len(),
            s@.to_multiset() == old(s)@.to_multiset(),
    {
        // ? assert(s@.to_multiset().len() == s.len());
        broadcast use vstd::seq_lib::group_to_multiset_ensures;  // ◀ R1
        let t = s[r - 1];
        s[r - 1] = s[r];
        s[r] = t;
    }
}

// R2 · `let (left, right) = s.split_at_mut(m);` changes the CONTEXT: left and right are two
// `&mut` slices, left@ == s@.subrange(0, m) and right@ == s@.subrange(m, s.len()). They do not
// overlap, so both can be written, and every write lands in s: right[0] is s[m]. Afterwards
// s@ == left@ + right@ with the new contents, and a fact about s that needs no rewriting inside
// a spec fn's argument (an entry, the length) follows with no step.
fn r2_split_write(s: &mut [u64])
    requires
        s.len() == 4,
    ensures
        final(s)[0] == 1,
        final(s)[1] == old(s)[1],
        final(s)[2] == 2,
{
    let (left, right) = s.split_at_mut(2);
    // ? assert(right.len() == 2);
    left[0] = 1;
    right[0] = 2;  // ◀ R2
    // ? assert(s@ == left@ + right@);
}

// R3 · `vstd::seq_lib::lemma_multiset_commutative(a, b);` changes the CONTEXT: afterwards
// (a + b).to_multiset() == a.to_multiset().add(b.to_multiset()) is known, for exactly these a
// and b. Here a + b and b + a need one call each; the verifier then sees that the two adds are
// the same bag.
proof fn r3_swap_halves(a: Seq<u64>, b: Seq<u64>)
    ensures
        (a + b).to_multiset() == (b + a).to_multiset(),
{
    vstd::seq_lib::lemma_multiset_commutative(a, b);  // ◀ R3
    vstd::seq_lib::lemma_multiset_commutative(b, a);  // ◀ R3
}

// R4 · `assert(t == u + v);` changes the CONTEXT: an `==` between sequences written directly in an
// assert is proved element by element, and afterwards it is known. A fact about
// (u + v).to_multiset() then applies to t.to_multiset(). Without the assert the verifier never
// compares t with u + v, because the equality is needed inside to_multiset(..)'s argument.
proof fn r4_glue(t: Seq<u64>, k: int)
    requires
        0 <= k <= t.len(),
    ensures
        t.to_multiset() == t.subrange(0, k).to_multiset().add(t.subrange(k, t.len() as int).to_multiset()),
{
    vstd::seq_lib::lemma_multiset_commutative(t.subrange(0, k), t.subrange(k, t.len() as int));
    // ? assert(t.to_multiset() == (t.subrange(0, k) + t.subrange(k, t.len() as int)).to_multiset());
    assert(t == t.subrange(0, k) + t.subrange(k, t.len() as int));  // ◀ R4
}

// R5 · `assert(b.to_multiset().count(b[k]) > 0);` changes the CONTEXT: it mentions the term that
// vstd's `s.contains(x) <==> s.to_multiset().count(x) > 0` is triggered on. From it the verifier
// goes b.contains(b[k]) -> b's count -> a's count (the multisets are equal) -> a.contains(b[k]),
// some a[i] == b[k], where a's property holds. So a property of every entry moves from a to any
// rearrangement b of a. The group from R1 must be in use as well.
proof fn r5_even_transfer(a: Seq<u64>, b: Seq<u64>)
    requires
        a.to_multiset() == b.to_multiset(),
        all_even(a),
    ensures
        all_even(b),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;  // ◀ R5
    assert forall|k: int| 0 <= k < b.len() implies b[k] % 2 == 0 by {
        // ? assert(a.contains(b[k]));
        assert(b.to_multiset().count(b[k]) > 0);  // ◀ R5
    }
}

// R6 · `decreases old(s).len()` on a recursive fn over `&mut [u64]` changes the GOAL LIST: each
// recursive call adds the goal that its slice is shorter than s on entry. A piece of
// split_at_mut is shorter only when the other piece is not empty, so the base cases must catch
// every slice the split would not shrink: here length 0 (split at 0) and length 1.
fn r6_clamp(s: &mut [u64])
    ensures
        old(s).len() == final(s).len(),
        forall|k: int| 0 <= k < final(s).len() ==> final(s)[k] <= 100,
    decreases old(s).len(),
{
    if s.len() == 0 { return; }  // ◀ R6
    if s.len() == 1 {
        if s[0] > 100 {
            s[0] = 100;
        }
        return;
    }
    let (left, right) = s.split_at_mut(s.len() / 2);
    r6_clamp(left);
    r6_clamp(right);
}

// ==== Part W ==================================================================================

// W1 · R1 + region invariants: move the even readings to the front by swaps, return their number.
//   A read index r and a trailing write index w. invariant: the length, w <= r, [0, w) even,
//   [w, r) odd, and the multiset (R1). No pivot cell and no swap after the loop.
fn w1_evens_first(s: &mut [u64]) -> (w: usize)
    ensures
        old(s).len() == final(s).len(),
        w <= final(s).len(),
        old(s)@.to_multiset() == final(s)@.to_multiset(),
        forall|k: int| 0 <= k < w ==> final(s)[k] % 2 == 0,
        forall|k: int| w <= k < final(s).len() ==> final(s)[k] % 2 == 1,
{
    let mut w: usize = 0;
    for r in 0..s.len()
        invariant
            s.len() == old(s).len(),  // ◀ W1
            w <= r,  // ◀ W1
            forall|k: int| 0 <= k < w ==> s[k] % 2 == 0,  // ◀ W1
            forall|k: int| w <= k < r ==> s[k] % 2 == 1,  // ◀ W1
            s@.to_multiset() == old(s)@.to_multiset(),  // ◀ W1
    {
        broadcast use vstd::seq_lib::group_to_multiset_ensures;  // ◀ W1
        if s[r] % 2 == 0 {
            let t = s[w];
            s[w] = s[r];
            s[r] = t;
            w = w + 1;
        }
    }
    w
}

// W2 · R2 + R3 + R4 + R5, with ghost snapshots: evens to the front (W1), then rearrange each
//   side (R1), and show that the multiset is kept and the front is still all even.
//   `let ghost t = s@;` names s's contents at that point; left0 and right0 name the two sides
//   before they change. After the calls, left@ and right@ are the new contents.
//   proof: carry all_even from left0 to left@ (R5); glue the snapshots (R4) and take the
//   multiset of each glued pair (R3).
fn w2_evens_then_bubble(s: &mut [u64]) -> (w: usize)
    ensures
        old(s).len() == final(s).len(),
        w <= final(s).len(),
        old(s)@.to_multiset() == final(s)@.to_multiset(),
        all_even(final(s)@.subrange(0, w as int)),
{
    let w = w1_evens_first(s);
    let ghost t = s@;
    let (left, right) = s.split_at_mut(w);
    let ghost left0 = left@;
    let ghost right0 = right@;
    r1_bubble_first(left);
    r1_bubble_first(right);
    proof {
        r5_even_transfer(left0, left@);  // ◀ W2
        assert(t == left0 + right0);  // ◀ W2
        vstd::seq_lib::lemma_multiset_commutative(left0, right0);  // ◀ W2
        vstd::seq_lib::lemma_multiset_commutative(left@, right@);  // ◀ W2
        // s@ == left@ + right@ is known from the split (R2's probe), so it needs no assert here.
        // ? assert(left@ + right@ == s@);
    }
    w
}

} // verus!
