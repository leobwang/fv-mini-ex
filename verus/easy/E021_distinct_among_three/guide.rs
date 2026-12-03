/* Guide for E021 (Distinct among three).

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
  - From a terminal: `tools/check-file verus/easy/E021_distinct_among_three/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E021` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects (sets of two
characters or parities, membership of 0; never the size of set![a, b, c]).
Assumed: Verus basics (exec fn, proof fn, requires/ensures, u8/u64, assert, if/else, return).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// None: the entries use small set literals of characters (Set<char>) and of u8 values (Set<u8>).

// ==== Part R ==================================================================================

// R1 · `set![x, y, …]` and `s.len()`: the size of a literal is computed from the (dis)equalities
// in the CONTEXT; the step, `requires x != y`, adds the one this count needs (it is what makes
// set![x, y, x] have exactly 2 elements). The literal and s.len() are terms, not steps: the
// literal is Set::empty().insert(x).insert(y)…, inserting an element that is already there adds
// nothing, so duplicates collapse, and s.len() (a nat) counts the distinct elements.
proof fn r1_literal_len(x: char, y: char)
    requires
        x != y,  // ◀ R1
    ensures
        set![x, y, x].len() == 2,
{
    // ? assert(set!['a', 'b', 'a'].len() == 2);
    // ? assert(set![x, x] == set![x]);
    // ? assert(set![x, y] == set![y, x]);
    // ? assert(set![x, y].len() <= 2);
    // ? assert(set![x, y, 'a'].len() == 3);
}

// R2 · `if c { … }` changes the CONTEXT of each branch: inside the branch c is known; after an
// `if` whose branch returned, or in the `else`, !c is known. An `else if` arm knows its own
// condition and that every earlier condition was false. That case knowledge is what lets R1
// compute a set's size in each branch.
fn r2_parities(a: u8, b: u8) -> (r: u64)
    ensures
        r == set![a % 2, b % 2].len(),
{
    // ? assert(set![a % 2, b % 2].len() == 2);
    if a % 2 == b % 2 {
        // ? assert(set![a % 2, b % 2].len() == 1);
        return 1;  // ◀ R2
    }
    // ? assert(a % 2 != b % 2);
    2
}

// R3 · a condition built with `||` (or `&&`) changes the CONTEXT of its branch by the whole
// condition: in `if p || q { … }` the verifier knows p || q, not which one holds, and splits the
// two cases by itself when a goal needs it. After the branch it knows the negation,
// !(p || q), that is !p && !q (and !(p && q) is !p || !q).
fn r3_has_zero(a: u8, b: u8) -> (r: bool)
    ensures
        r == set![a, b].contains(0),
{
    if a == 0 || b == 0 {
        // ? assert(set![a, b].contains(0));
        // ? assert(a == 0);
        return true;  // ◀ R3
    }
    // ? assert(a != 0 && b != 0);
    false
}

} // verus!
