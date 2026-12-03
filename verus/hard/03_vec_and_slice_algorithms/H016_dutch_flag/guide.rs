/* Guide for H016 (Dutch national flag).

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
  - From a terminal: `tools/check-file verus/hard/03_vec_and_slice_algorithms/H016_dutch_flag/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H016` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no pivot, no swap, no partition).
Assumed: Verus basics (fn, requires/ensures, while loops with invariants and decreases, usize/i64,
Vec and v@, spec fn, proof fn).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// put(w, i, x) overwrites one position of w. Its ensures is all a caller learns about w (R2).
fn put(w: &mut Vec<i64>, i: usize, x: i64)
    requires
        i < w.len(),
    ensures
        final(w)@ == old(w)@.update(i as int, x),  // ◀ R2
{
    w.set(i, x);
}

// ==== Part R ==================================================================================

// R1 · `w.set(i, x)` changes the CONTEXT: afterwards w@ is the old w@ with position i replaced by x,
// that is old(w)@.update(i, x). The length and every other position are unchanged. `set` requires
// i < w.len(), a PRECONDITION goal at the call.
fn r1_set(w: &mut Vec<i64>)
    requires
        w.len() == 3,
    ensures
        final(w)@ == old(w)@.update(1, 7),
{
    w.set(1, 7);  // ◀ R1
    // ? assert(w[1] == 7 && w[0] == old(w)[0]);
    // ? w.set(3, 0);
}

// R2 · in the `ensures` of a fn with a `w: &mut Vec` parameter, `old(w)` is w at the start and
// `final(w)` is w at the end (a bare `w` is rejected there). A CALL `put(w, i, x)` changes the
// caller's CONTEXT: put's ensures, with old(w) = w before the call and final(w) = w after. Nothing
// else about w survives the call, not even its length.
fn r2_call(w: &mut Vec<i64>)
    requires
        w.len() == 2,
    ensures
        final(w)[0] == 1,
        final(w)[1] == 2,
{
    put(w, 0, 1);
    // ? assert(w.len() == 2);
    put(w, 1, 2);
}

// R3 · `broadcast use vstd::seq_lib::group_to_multiset_ensures;` changes the CONTEXT: the library's
// facts about `s.to_multiset()` (the multiset, or bag, of the elements of s: each value with how
// often it occurs) after push, update, drop_last, … become known. Without them the verifier knows
// nothing about to_multiset.
proof fn r3_multiset(s: Seq<i64>, a: i64, b: i64)
    ensures
        s.push(a).push(b).to_multiset() == s.push(b).push(a).to_multiset(),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;  // ◀ R3
    // ? assert(s.push(a).to_multiset() == s.to_multiset().insert(a));
}

// R4 · `proof { l(w@, …); }` in exec code changes the CONTEXT: l's ensures about w@ AS IT IS NOW
// become known. Call it BEFORE you change w: the fact is about that value of w@, and after the
// change old(w)@ (or a let-bound copy) still names it.
fn r4_push_two(w: &mut Vec<i64>, a: i64, b: i64)
    ensures
        final(w)@.to_multiset() == old(w)@.push(b).push(a).to_multiset(),
{
    proof { r3_multiset(w@, a, b); }  // ◀ R4
    w.push(a);
    w.push(b);
    // ? assert(w@.to_multiset() == old(w)@.push(b).push(a).to_multiset());
}

// R5 · a loop that changes a Vec forgets everything about it, its LENGTH included. So the invariant
// carries `w.len() == n` (n = the length saved before the loop): without it, `w.set(i, …)` and every
// `w[i]` lose their bounds.
fn r5_fill(w: &mut Vec<i64>, x: i64)
    ensures
        final(w).len() == old(w).len(),
        forall|k: int| 0 <= k < final(w).len() ==> final(w)[k] == x,
{
    let n = w.len();
    let mut i: usize = 0;
    while i < n
        invariant
            w.len() == n,  // ◀ R5
            i <= n,
            forall|k: int| 0 <= k < i ==> w[k] == x,
        decreases n - i,
    {
        w.set(i, x);
        i += 1;
    }
}

// R6 · two indices that close in: `lo <= hi` in the invariant, `while lo < hi`, a pass moves lo up
// OR hi down, and `decreases hi - lo`. In the pass that runs `hi -= 1` the guard lo < hi gives
// hi > 0, so the usize subtraction cannot underflow. The result is a tuple: `-> (r: (usize, usize))`,
// `r.0` and `r.1` in the ensures, `(lo, hi)` to return.
fn r6_trim(w: &Vec<u8>) -> (r: (usize, usize))
    ensures
        r.0 <= r.1 <= w.len(),
        forall|k: int| 0 <= k < r.0 ==> w[k] == 0,
        forall|k: int| r.1 <= k < w.len() ==> w[k] == 0,
{
    let mut lo: usize = 0;
    let mut hi: usize = w.len();
    while lo < hi && (w[lo] == 0 || w[hi - 1] == 0)
        invariant
            lo <= hi <= w.len(),  // ◀ R6
            forall|k: int| 0 <= k < lo ==> w[k] == 0,
            forall|k: int| hi <= k < w.len() ==> w[k] == 0,
        decreases hi - lo,
    {
        if w[lo] == 0 {
            lo += 1;
        } else {
            // ? assert(hi > 0);
            // ? let bad: usize = lo - 1;
            hi -= 1;
        }
    }
    (lo, hi)
}

// ==== Part W ==================================================================================

// W1 · R1 + R5: clamp every entry of w to at most c, in place. The invariant splits w into the
// part already handled, [0, i), where each entry is <= c and either unchanged or c, and the part
// not yet handled, [i, n), where each entry is still the original. The second region is what
// tells the body that w[i] is old(w)[i].
fn w1_clamp(w: &mut Vec<i64>, c: i64)
    ensures
        final(w).len() == old(w).len(),
        forall|k: int| 0 <= k < final(w).len() ==> final(w)[k] <= c,
        forall|k: int| 0 <= k < final(w).len() ==> final(w)[k] == old(w)[k] || final(w)[k] == c,
{
    let n = w.len();
    let mut i: usize = 0;
    while i < n
        invariant
            w.len() == n,
            i <= n,
            forall|k: int| 0 <= k < i ==> w[k] <= c,  // ◀ W1
            forall|k: int| 0 <= k < i ==> w[k] == old(w)[k] || w[k] == c,  // ◀ W1
            forall|k: int| i <= k < n ==> w[k] == old(w)[k],  // ◀ W1
        decreases n - i,
    {
        if w[i] > c {
            w.set(i, c);
        }
        i += 1;
    }
}

// The fact W2 needs about one move: taking the last element of s and pushing it onto t keeps the
// combined multiset. `m1.add(m2)` is the multiset sum (each value's counts added); `s.last()` is the
// last element of s and `s.drop_last()` is s without it (what `pop` leaves). `a =~= b` is
// extensional equality: it proves `a == b` by comparing element by element (count by count for
// multisets); Verus also prints a failed `==` on sequences or multisets as `=~=`.
proof fn lemma_move_last(s: Seq<i64>, t: Seq<i64>)
    requires
        s.len() > 0,
    ensures
        t.push(s.last()).to_multiset().add(s.drop_last().to_multiset())
            == t.to_multiset().add(s.to_multiset()),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    assert(s =~= s.drop_last().push(s.last()));
    assert(t.push(s.last()).to_multiset().add(s.drop_last().to_multiset())
        =~= t.to_multiset().add(s.to_multiset()));
}

// W2 · R3 + R4: move every element of a onto b, keeping the combined multiset. The invariant is a
// multiset equation with old(…) on its right side; each pass keeps it because of one lemma call
// about the views BEFORE the pop and the push.
fn w2_drain(a: &mut Vec<i64>, b: &mut Vec<i64>)
    ensures
        final(a).len() == 0,
        final(b)@.to_multiset().add(final(a)@.to_multiset())
            == old(b)@.to_multiset().add(old(a)@.to_multiset()),
{
    while a.len() > 0
        invariant
            b@.to_multiset().add(a@.to_multiset()) == old(b)@.to_multiset().add(old(a)@.to_multiset()),  // ◀ W2
        decreases a.len(),
    {
        proof { lemma_move_last(a@, b@); }  // ◀ W2
        let x = a.pop().unwrap();
        b.push(x);
    }
    // ? assert(a.len() == 0);
}

} // verus!
