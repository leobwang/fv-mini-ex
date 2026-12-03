/* Guide for E053 (Multiset by hand).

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
  - From a terminal: `tools/check-file verus/easy/E053_multiset_by_hand/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E053` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no bag of three values).
Assumed: Verus basics (spec fn, proof fn, requires/ensures, assert), Seq and s.to_multiset(), and
`broadcast use` of a vstd lemma group (E031).
*/
use vstd::prelude::*;
use vstd::multiset::Multiset;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// pair(x, y): the multiset with one copy of x and one copy of y (two copies of x when x == y),
// built from the empty multiset one copy at a time.
pub open spec fn pair(x: int, y: int) -> Multiset<int> {
    Multiset::empty()
        .insert(x)  // ◀ R1
        .insert(y)
}

// ==== Part R ==================================================================================

// R1 · `Multiset::empty()` and `m.insert(x)` change the CONTEXT: for a multiset built with them,
// the verifier knows count, len and contains without help. empty() has count 0 everywhere and
// len 0; m.insert(x) has one more copy of x than m (count of x up by 1, every other count the
// same) and len one more. So pair(x, x) has two copies of x. Equality of two built multisets
// (same counts, in any order) is known too. Multiset::singleton(x) and m.add(n) (counts summed)
// build the same values.
proof fn r1_multiset(x: int, y: int)
    ensures
        pair(x, y).count(x) >= 1,
        pair(x, x).count(x) == 2,
        pair(x, y).len() == 2,
        pair(x, y).contains(y),
{
    // ? assert(pair(x, y).count(y) == 1);
    // ? assert(x != y ==> pair(x, y).count(y) == 1);
    // ? assert(pair(x, y) == pair(y, x));
    // ? assert(pair(x, y) == Multiset::singleton(x).add(Multiset::singleton(y)));
}

// ==== Part W ==================================================================================

// W1 · R1 + `broadcast use` (E031): a sequence's multiset s.to_multiset() is a multiset like any
// other. With vstd's group_to_multiset_ensures enabled, pushing x onto a sequence inserts one copy
// of x into its multiset, so the multiset of a sequence built by push is the one built by insert,
// and reordering the pushes leaves it the same. Without the group nothing is known about
// to_multiset.
proof fn w1_seq_multiset(s: Seq<int>, x: int, y: int)
    ensures
        s.push(x).push(y).to_multiset() == s.to_multiset().insert(x).insert(y),
        s.push(x).push(y).to_multiset().len() == s.len() + 2,
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;  // ◀ W1
    // ? assert(s.push(x).push(y).to_multiset() == s.push(y).push(x).to_multiset());
}

} // verus!
