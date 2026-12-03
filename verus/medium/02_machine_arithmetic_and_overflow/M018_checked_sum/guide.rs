/* Guide for M018 (Checked sum of a Vec).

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
  - From a terminal: `tools/check-file verus/medium/02_machine_arithmetic_and_overflow/M018_checked_sum/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M018` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no sums, no checked total).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, u64, Vec and v@, spec fn,
proof fn), and Option with a `match` in the ensures (E020).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// count(s) = how many elements of s are even. Like the exercise's spec fn it peels off the LAST
// element: count(s) is defined from count(s.drop_last()).
pub open spec fn count(s: Seq<u32>) -> nat
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { count(s.drop_last()) + if s.last() % 2 == 0 { 1nat } else { 0nat } }
}

// ==== Part R ==================================================================================

// R1 · `assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));` changes the CONTEXT. To
// unfold count(s.subrange(0, k + 1)) one element, the verifier needs "the longer prefix without
// its last element is the shorter prefix". It does not see that by itself: `=~=` makes it compare
// the two sequences element by element (extensionality), and afterwards the unfolding works.
proof fn r1_unfold(s: Seq<u32>, k: int)
    requires
        0 <= k < s.len(),
    ensures
        count(s.subrange(0, k + 1)) == count(s.subrange(0, k)) + if s[k] % 2 == 0 { 1nat } else { 0nat },
{
    assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));  // ◀ R1
}

// R2 · the test `a > u64::MAX - b` changes the GOAL LIST. Exec `a + b` on u64 carries an overflow
// goal (a + b <= u64::MAX). Testing `a + b > u64::MAX` in exec code would compute a + b first, and
// overflow in the test itself. `u64::MAX - b` cannot underflow (b <= u64::MAX), so the test is
// safe, and on the branch where it is false the verifier knows a + b <= u64::MAX.
fn r2_add_or_cap(a: u64, b: u64) -> (r: u64)
    ensures
        a + b <= u64::MAX ==> r == a + b,
        a + b > u64::MAX ==> r == u64::MAX,
{
    // ? if a + b > u64::MAX { return u64::MAX; }
    if a > u64::MAX - b { return u64::MAX; }  // ◀ R2
    // ? assert(a + b <= u64::MAX);
    a + b
}

// R3 · induction: a proof fn that calls itself on s.drop_last() changes the CONTEXT. The call puts
// its ensures for the shorter sequence (the induction hypothesis) into the context; `decreases
// s.len()` adds the goal that the argument got shorter. A call on s itself fails that goal.
// Here: count(s) <= s.len(). The verifier unfolds count(s) one level by itself, but the fact for
// s.drop_last() needs the call.
proof fn r3_count_le_len(s: Seq<u32>)
    ensures
        count(s) <= s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        // ? r3_count_le_len(s);
        r3_count_le_len(s.drop_last());  // ◀ R3
    }
}

// R4 · `proof { l(x); }` inside an exec fn changes the CONTEXT: exec code cannot call a proof fn
// directly, so the call goes in a proof block. l's requires at x become a goal there, and its
// ensures at x are known for the rest of the function, including at a `return` right after it.
fn r4_evens_fit(v: &Vec<u32>) -> (n: usize)
    ensures
        count(v@) <= n,
{
    // ? assert(count(v@) <= v.len());
    proof { r3_count_le_len(v@); }  // ◀ R4
    v.len()
}

// R5 · `assert(s.subrange(0, k) =~= s.drop_last().subrange(0, k));` changes the CONTEXT: for
// k < s.len(), the first k elements of s are also the first k elements of the shorter sequence
// s.drop_last(). With it, a fact about a prefix of s.drop_last() (an induction hypothesis) becomes
// a fact about the same prefix of s.
proof fn r5_shorter(s: Seq<u32>, k: int)
    requires
        0 <= k < s.len(),
    ensures
        count(s.subrange(0, k)) == count(s.drop_last().subrange(0, k)),
{
    // ? assert(count(s.subrange(0, k)) == count(s.drop_last().subrange(0, k)));
    assert(s.subrange(0, k) =~= s.drop_last().subrange(0, k));  // ◀ R5
}

// R6 · `assert(s.subrange(0, s.len() as int) =~= s);` changes the CONTEXT: the prefix of full
// length is s itself. A loop's invariant about v@.subrange(0, i) holds at i = v.len() after the
// loop; this step turns it into a fact about v@.
proof fn r6_whole(s: Seq<u32>)
    ensures
        count(s.subrange(0, s.len() as int)) == count(s),
{
    assert(s.subrange(0, s.len() as int) =~= s);  // ◀ R6
}

// ==== Part W ==================================================================================

// W1 · R1 + R6 with an early return: the index of the first even element, or None if there is
// none. `return Some(i)` inside the loop ends the function there: the ensures is a goal at that
// return, with the invariant, the loop's facts (i < v.len()) and the if-condition as context.
//   invariant: no even element in the scanned part, count(v@.subrange(0, i)) == 0;
//   in the body: unfold count one element (R1); after the loop: the scanned part is v@ (R6).
fn w1_first_even(v: &Vec<u32>) -> (r: Option<usize>)
    ensures
        match r {
            Some(i) => i < v.len() && v[i as int] % 2 == 0,
            None => count(v@) == 0,
        },
{
    for i in 0..v.len()
        invariant
            count(v@.subrange(0, i as int)) == 0,  // ◀ W1
    {
        if v[i] % 2 == 0 {
            return Some(i);
        }
        assert(v@.subrange(0, i + 1).drop_last() =~= v@.subrange(0, i as int));  // ◀ W1
    }
    // ? assert(count(v@) == 0);
    assert(v@.subrange(0, v.len() as int) =~= v@);  // ◀ W1
    None
}

// W2 · R3 + R5 + R6: count is additive over a split point k, by induction on s.len().
//   k == s.len(): the prefix is s (R6) and the suffix is empty.
//   k < s.len(): the prefix is a prefix of s.drop_last() (R5), the suffix without its last element
//   is the suffix of s.drop_last(), and the induction hypothesis at s.drop_last() (R3) finishes.
proof fn w2_split(s: Seq<u32>, k: int)
    requires
        0 <= k <= s.len(),
    ensures
        count(s.subrange(0, k)) + count(s.subrange(k, s.len() as int)) == count(s),
    decreases s.len(),
{
    if k == s.len() {
        assert(s.subrange(0, k) =~= s);  // ◀ W2
    } else {
        assert(s.subrange(0, k) =~= s.drop_last().subrange(0, k));  // ◀ W2
        assert(s.subrange(k, s.len() as int).drop_last() =~= s.drop_last().subrange(k, s.len() - 1));  // ◀ W2
        w2_split(s.drop_last(), k);  // ◀ W2
    }
}

} // verus!
