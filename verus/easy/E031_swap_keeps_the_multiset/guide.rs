/* Guide for E031 (Swap keeps the multiset).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). Other probes are broken alternatives that show
    an error on purpose.
  - When a postcondition fails, the ✔/✘ tree under the error (--expand-errors) shows which part
    the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/easy/E031_swap_keeps_the_multiset/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E031` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no update, no swap).
Assumed: Verus basics (spec fn, proof fn, requires/ensures, assert) and Seq (s[i], s.len(),
s.push(x), s.remove(i)).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// to_back(s, i): s with the element at position i taken out and put back at the end.
pub open spec fn to_back(s: Seq<int>, i: int) -> Seq<int> {
    s.remove(i).push(s[i])
}

// ==== Part R ==================================================================================

// R1 · `broadcast use vstd::seq_lib::group_to_multiset_ensures;` changes the CONTEXT: from this
// line to the end of the block, vstd's lemmas about s.to_multiset() are known, each one firing
// whenever its trigger term appears. s.to_multiset() is the multiset of s's elements (order does
// not matter, copies do): m.count(x) is how many copies of x it holds, m.insert(x) adds one copy,
// m.remove(x) takes one away (a count of 0 stays 0), m.len() is the total number of copies. The
// group covers the to_multiset of s.push(x), s.remove(i), the Seq s.insert(i, a) (a placed at
// position i) and s.update(i, x), plus facts about its len and about s.contains(a) (a occurs in s).
// Without it, to_multiset is an opaque function and nothing about it is known. Written at module
// level (outside any fn), a `broadcast use` is in force in the whole file.
proof fn r1_group(s: Seq<int>, x: int)
    ensures
        s.push(x).to_multiset().count(x) == s.to_multiset().count(x) + 1,
{
    // ? assert(s.push(x).to_multiset() == s.to_multiset().insert(x));
    // ? assert(s.push(x).to_multiset() == s.to_multiset().insert(x)) by { broadcast use vstd::seq_lib::group_to_multiset_ensures; }
    broadcast use vstd::seq_lib::group_to_multiset_ensures;  // ◀ R1
    // ? assert(s.to_multiset().len() == s.len());
}

// R2 · `s.update(i, x)` (s with position i replaced by x) and its multiset fact change the
// CONTEXT. One lemma of the group, vstd::seq_lib::to_multiset_update, called like any lemma, gives
// s.update(i, x).to_multiset() == s.to_multiset().insert(x).remove(s[i]): one copy of x in
// (multiset insert), one copy of s[i] out (multiset remove). That alone does not say s held a copy
// of s[i] to remove (count > 0): that is another lemma of the group, to_multiset_contains. So the
// whole group is the simpler choice.
proof fn r2_update(s: Seq<int>, i: int, x: int)
    requires
        0 <= i < s.len(),
        s[i] != x,
    ensures
        s.update(i, x).to_multiset().count(x) == s.to_multiset().count(x) + 1,
{
    vstd::seq_lib::to_multiset_update(s, i, x);  // ◀ R2
    // ? assert(s.update(i, x).to_multiset().count(s[i]) + 1 == s.to_multiset().count(s[i]));
}

// ==== Part W ==================================================================================

// W1 · R1 on a chain of two operations: to_back(s, i) has the same multiset as s. The group fires
// once on the push (one copy of s[i] in) and once on the remove (one copy of s[i] out), and its
// contains lemma says s had a copy of s[i] to remove. One `broadcast use` line does it all.
proof fn w1_to_back(s: Seq<int>, i: int)
    requires
        0 <= i < s.len(),
    ensures
        to_back(s, i).to_multiset() == s.to_multiset(),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;  // ◀ W1
}

} // verus!
