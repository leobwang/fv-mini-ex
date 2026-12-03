/* Guide for M004 (Sum distributes over concat).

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
  - From a terminal: `tools/check-file verus/medium/01_specs_and_proof_engineering/M004_sum_concat/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M004` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no sum, no concatenation).
Assumed: Verus basics (spec fn with decreases, proof fn, requires/ensures, assert, Seq and its
len / indexing). Also used: s.drop_last() (s without its last element), s.last() (its last
element), s.push(x) (s with x appended at the end), s.map_values(|x: int| 2 * x) (2 * x for each
element x of s; |x: int| 2 * x is a closure, an unnamed function), s.subrange(0, i) (s[0 .. i),
the first i elements of s).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// evens(s) = how many elements of s are even. Like the exercise's spec fn it peels off the LAST
// element: evens(s) is defined from evens(s.drop_last()) and s.last().
pub open spec fn evens(s: Seq<int>) -> nat
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { evens(s.drop_last()) + if s.last() % 2 == 0 { 1nat } else { 0nat } }
}

// ==== Part R ==================================================================================

// R1 · induction on a sequence: a proof fn that calls itself on s.drop_last() changes the CONTEXT.
// The call puts the ensures at s.drop_last() (the induction hypothesis) into the context. The
// `decreases s.len()` clause, written between the ensures and the body, adds the goal that every
// recursive call is on a shorter sequence; without it Verus rejects the recursion outright. The
// base case (s.len() == 0) needs nothing here: evens unfolds once by itself.
proof fn r1_induct(s: Seq<int>)
    ensures
        evens(s) <= s.len(),
    decreases s.len(),  // ◀ R1
{
    if s.len() > 0 {
        // ? assert(evens(s.drop_last()) <= s.drop_last().len());
        r1_induct(s.drop_last());  // ◀ R1
        // ? r1_induct(s);
    }
}

// R2 · `assert(t =~= s);` changes the CONTEXT when two different expressions t and s denote the
// same sequence. A spec fn applied to them, evens(t) and evens(s), is only known equal once t == s
// is known, and the verifier does not look for that equality inside a function argument. The
// assert makes it compare t and s element by element (extensionality); afterwards evens(t) and
// evens(s) are the same value. (Here t is s with its last element taken off and put back.)
proof fn r2_same_seq(s: Seq<int>)
    requires
        s.len() > 0,
    ensures
        evens(s.drop_last().push(s.last())) == evens(s),
{
    // ? assert(evens(s.drop_last().push(s.last())) == evens(s));
    // ? assert(s.drop_last().len() == s.len() - 1);
    assert(s.drop_last().push(s.last()) =~= s);  // ◀ R2
}

// ==== Part W ==================================================================================

// W1 · R1 + R2: doubling every element makes every element even, so evens(doubled s) == s.len().
//   Induct on s (R1). evens peels the doubled sequence's last element, and the rest must be seen
//   as "doubled s.drop_last()" so the induction hypothesis applies (R2).
proof fn w1_doubled(s: Seq<int>)
    ensures
        evens(s.map_values(|x: int| 2 * x)) == s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        w1_doubled(s.drop_last());  // ◀ W1
        // ? assert(evens(s.map_values(|x: int| 2 * x)) == s.len());
        assert(s.map_values(|x: int| 2 * x).drop_last() =~= s.drop_last().map_values(|x: int| 2 * x));  // ◀ W1
    }
}

// W2 · R1 + R2 with two arguments: a longer prefix has at least as many even elements. evens peels
//   the right end of s.subrange(0, j), so induct on j, the argument that moves that end, and keep
//   i fixed. The base case j == i is the same prefix on both sides.
proof fn w2_prefix_mono(s: Seq<int>, i: int, j: int)
    requires
        0 <= i <= j <= s.len(),
    ensures
        evens(s.subrange(0, i)) <= evens(s.subrange(0, j)),
    decreases j - i,
{
    if i < j {
        w2_prefix_mono(s, i, j - 1);  // ◀ W2
        assert(s.subrange(0, j).drop_last() =~= s.subrange(0, j - 1));  // ◀ W2
    }
}

} // verus!
