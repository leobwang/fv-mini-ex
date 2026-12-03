/* Guide for E060 (Distinct entries are few).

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
  - From a terminal: `tools/check-file verus/easy/E060_distinct_entries_are_few/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E060` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (characters drawn from an
alphabet set, not integers below a bound).
Assumed: Verus basics (proof fn, requires/ensures, assert, Seq and Set, forall with #[trigger]).
*/
use vstd::prelude::*;
use vstd::set_lib::{lemma_int_range, lemma_len_subset, set_int_range};

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// None: the entries use plain sequences of characters (Seq<char>), sets of characters
// (Set<char>) and sets of integers (Set<int>).

// ==== Part R ==================================================================================

// R1 · `s.unique_seq_to_set();` changes the CONTEXT: it is a vstd lemma about s. Its requires,
// s.no_duplicates(), becomes a goal at the call; afterwards s.len() == s.to_set().len() is known.
// s.no_duplicates() is an open spec fn: any two different positions hold different values. The
// set s.to_set() holds the values of s, so without duplicates it has exactly s.len() of them.
proof fn r1_unique_seq_to_set(s: Seq<char>)
    requires
        s.no_duplicates(),
    ensures
        s.to_set().len() == s.len(),
{
    // ? assert(s.len() >= 2 ==> s[0] != s[1]);
    // ? assert(s.to_set().len() <= s.len());
    s.unique_seq_to_set();  // ◀ R1
    // ? seq!['a', 'a'].unique_seq_to_set();
}

// R2 · `s.to_set()` and `a.subset_of(b)` change the CONTEXT with no step: a broadcast lemma in
// vstd's default group says s.to_set().contains(x) exactly when s.contains(x), that is, when
// x == s[i] for some index i. So "every entry of s lies in a" gives s.to_set().subset_of(a) by
// itself. Membership is all it gives: nothing about sizes.
proof fn r2_to_set(s: Seq<char>, a: Set<char>)
    requires
        forall|i: int| 0 <= i < s.len() ==> a.contains(#[trigger] s[i]),
{
    // ? assert(s.len() > 0 ==> s.to_set().contains(s[0]));
    // ? assert(s.to_set().subset_of(a));
    // ? assert(a.subset_of(s.to_set()));
    // ? assert(s.to_set().len() <= a.len());
}

// R3 · `lemma_len_subset(a, b);` changes the CONTEXT: its requires a.subset_of(b) becomes a goal
// at the call, and afterwards a.len() <= b.len() is known. Every vstd Set is finite at this pin,
// so the lemma needs nothing else.
proof fn r3_len_subset(a: Set<int>, b: Set<int>)
    requires
        a.subset_of(b),
    ensures
        a.len() <= b.len(),
{
    lemma_len_subset(a, b);  // ◀ R3
    // ? lemma_len_subset(b, a);
}

// R4 · `set_int_range(lo, hi)` is the set of integers x with lo <= x < hi. Its membership is known
// by itself, and so is its size hi - lo, but only where lo <= hi is known: for lo > hi the set is
// empty and hi - lo is negative. lemma_int_range(lo, hi) (E059) states the same two facts; here
// it adds nothing, since the default broadcast lemmas already give them.
proof fn r4_int_range(lo: int, hi: int) {
    // ? assert(set_int_range(3, 8).contains(5));
    // ? assert(set_int_range(3, 8).len() == 5);
    // ? assert(set_int_range(lo, hi).len() == hi - lo);
    // ? assert(lo <= hi ==> set_int_range(lo, hi).len() == hi - lo);
    // ? lemma_int_range(lo, hi);
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3: a sequence of distinct characters, each from the alphabet set a, is no longer
// than a. R1 turns the length into the size of s.to_set(); R2 makes s.to_set() a subset of a by
// itself; R3 bounds the size of that subset.
proof fn w1_distinct_in_alphabet(s: Seq<char>, a: Set<char>)
    requires
        s.no_duplicates(),
        forall|i: int| 0 <= i < s.len() ==> a.contains(#[trigger] s[i]),
    ensures
        s.len() <= a.len(),
{
    s.unique_seq_to_set();  // ◀ W1
    lemma_len_subset(s.to_set(), a);  // ◀ W1
}

} // verus!
