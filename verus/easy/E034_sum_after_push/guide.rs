/* Guide for E034 (Sum after push).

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
  - From a terminal: `tools/check-file verus/easy/E034_sum_after_push/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E034` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no sums, no push).
Assumed: Verus basics (spec fn with decreases, proof fn, requires/ensures, assert, Seq).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// count(s) = how many elements of s are positive. Like most recursive spec fns on sequences it
// peels off the LAST element: count(s) is defined from count(s.drop_last()) and s.last().
pub open spec fn count(s: Seq<int>) -> nat
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { count(s.drop_last()) + if s.last() > 0 { 1nat } else { 0nat } }
}

// ==== Part R ==================================================================================

// R1 · `s.drop_last()` and `s.last()` change the CONTEXT through the definition of count: every
// count(t) that appears in a goal or an assert is unfolded ONE level, to count(t.drop_last()) plus
// the contribution of t.last(), as soon as the verifier knows t.len() > 0. A term that only
// appears after that unfolding (count(s.drop_last()) here) is not unfolded again until a line
// names it. Facts about drop_last and last themselves (length, entries) are known automatically.
proof fn r1_unfold(s: Seq<int>)
    requires
        s.len() >= 2,
        s[s.len() - 2] > 0,
        s.last() > 0,
    ensures
        count(s) == count(s.drop_last().drop_last()) + 2,
{
    // ? assert(count(s) == count(s.drop_last()) + 1);
    // ? assert(s.drop_last().last() == s[s.len() - 2]);
    assert(count(s.drop_last()) == count(s.drop_last().drop_last()) + 1);  // ◀ R1
}

// R2 · `assert(a =~= b);` changes the CONTEXT: it makes the verifier compare the two sequences
// element by element (extensionality), and afterwards a == b is known. A top-level `==` between
// sequences is compared that way by itself, but an equality hidden INSIDE a function argument is
// not: to get count(a) == count(b) the verifier needs a == b as a known fact first.
proof fn r2_same_argument(s: Seq<int>, i: int)
    requires
        0 <= i < s.len(),
    ensures
        count(s.update(i, s[i])) == count(s),
{
    // ? assert(count(s.update(i, s[i])) == count(s));
    // ? assert(s.update(i, s[i]) == s);
    assert(s.update(i, s[i]) =~= s);  // ◀ R2
}

// ==== Part W ==================================================================================

// W1 · R1 + R2: overwrite the last element with v. count(s.update(s.len() - 1, v)) unfolds one
// level by itself (R1) to count(of that sequence without its last element) plus v's contribution;
// that shorter sequence is s.drop_last() element by element, and R2 makes it known.
proof fn w1_overwrite_last(s: Seq<int>, v: int)
    requires
        s.len() > 0,
    ensures
        count(s.update(s.len() - 1, v)) == count(s.drop_last()) + if v > 0 { 1nat } else { 0nat },
{
    // ? assert(s.update(s.len() - 1, v).last() == v);
    assert(s.update(s.len() - 1, v).drop_last() =~= s.drop_last());  // ◀ W1
}

} // verus!
