/* Guide for E078 (Your first broadcast lemma).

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
  - From a terminal: `tools/check-file verus/easy/E078_first_broadcast_lemma/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E078` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no count, no client).
Assumed: Verus basics (spec fn with decreases, proof fn with requires/ensures, Seq with push and
drop_last), E031 (`broadcast use` of a vstd lemma group) and E068 (a broadcast proof fn with
#[trigger], listed in your own group).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// total(s) = the sum of the elements of s. Like count in the exercise it peels off the LAST
// element: total(s) is defined from total(s.drop_last()).
pub open spec fn total(s: Seq<int>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { total(s.drop_last()) + s.last() }
}

// ==== Part R ==================================================================================

// R1 · `assert(s.push(y).drop_last() =~= s);` changes the CONTEXT. With fuel 1 the verifier
// unfolds total(s.push(y)) one level by itself, to total(s.push(y).drop_last()) + y (the first
// probe). It does not see that s.push(y).drop_last() is s: `=~=` makes it compare the two
// sequences element by element (extensionality), and afterwards total(s.push(y)) == total(s) + y.
proof fn r1_total_push_once(s: Seq<int>, y: int)
    ensures
        total(s.push(y)) == total(s) + y,
{
    // ? assert(total(s.push(y)) == total(s.push(y).drop_last()) + y);
    assert(s.push(y).drop_last() =~= s);  // ◀ R1
}

// R2 · `broadcast proof fn` with one `#[trigger]` term, switched on by `broadcast use l;` (one
// lemma, no group), changes the CONTEXT: from that line to the end of the block, the verifier
// knows forall s, y. total(s.push(y)) == total(s) + y, and uses it at every term of the shape
// total(A.push(B)) it meets, with s := A, y := B. The trigger must mention every parameter, so
// here it is the push term: total(s) alone says nothing about y. A broadcast proof fn is proved
// like any lemma; this one calls R1's.
pub broadcast proof fn r2_total_push(s: Seq<int>, y: int)
    ensures
        #[trigger] total(s.push(y)) == total(s) + y,
{
    r1_total_push_once(s, y);
}

proof fn r2_use(s: Seq<int>)
    ensures
        total(s.push(5)) == total(s) + 5,
{
    // ? assert(total(s.push(5)) == total(s) + 5);
    broadcast use r2_total_push;  // ◀ R2
}

// A plain call gives the fact at its arguments only: one level, not two.
proof fn r2_call(s: Seq<int>)
    ensures
        total(s.push(4)) == total(s) + 4,
{
    r2_total_push(s, 4);
    // ? assert(total(s.push(4).push(4)) == total(s) + 8);
}

// ==== Part W ==================================================================================

// W1 · R2 in a chain. The goal mentions total(s.push(1).push(2).push(3)); it matches the trigger
// with s := s.push(1).push(2), y := 3. The fact learned mentions total(s.push(1).push(2)), which
// matches again, and so on down to total(s). No call names the arguments; one `broadcast use`
// line does all three steps. Each firing makes the term shorter, so the chain stops.
proof fn w1_chain(s: Seq<int>)
    ensures
        total(s.push(1).push(2).push(3)) == total(s) + 6,
{
    broadcast use r2_total_push;  // ◀ W1
    // ? assert(total(s.push(1).push(2)) == total(s) + 3);
    // ? assert(total(s.push(3).push(2).push(1)) == total(s.push(1).push(2).push(3)));
}

} // verus!
