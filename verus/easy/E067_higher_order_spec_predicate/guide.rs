/* Guide for E067 (Higher-order spec predicate).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). Other probes are broken alternatives that show
    an error on purpose.
  - When a postcondition or precondition fails, the ✔/✘ tree under the error (--expand-errors)
    shows which part the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/easy/E067_higher_order_spec_predicate/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E067` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no "every element" predicate).
Assumed: Verus basics (spec fn, proof fn, requires/ensures, assert, forall), Seq, a recursive spec
fn with decreases, and a lemma that calls itself for induction.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// count(s, p): how many elements of s satisfy the predicate p. p has type spec_fn(int) -> bool,
// a mathematical function from int to bool, and the body applies it like a spec fn: p(s.last()).
// count peels off the LAST element, so facts about it need induction.
pub open spec fn count(s: Seq<int>, p: spec_fn(int) -> bool) -> nat
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { count(s.drop_last(), p) + if p(s.last()) { 1nat } else { 0nat } }
}

// Two lemmas for EVERY predicate p, proved once by induction (a call on s.drop_last()).
// count_le_len: at most s.len() elements satisfy p.
proof fn count_le_len(s: Seq<int>, p: spec_fn(int) -> bool)
    ensures
        count(s, p) <= s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        count_le_len(s.drop_last(), p);
    }
}

// count_mono: if f implies g at every y, then at most as many elements satisfy f as g.
proof fn count_mono(s: Seq<int>, f: spec_fn(int) -> bool, g: spec_fn(int) -> bool)
    requires
        forall|y: int| #[trigger] f(y) ==> g(y),
    ensures
        count(s, f) <= count(s, g),
    decreases s.len(),
{
    if s.len() > 0 {
        count_mono(s.drop_last(), f, g);
    }
}

// ==== Part R ==================================================================================

// R1 · a closure passed to a `spec_fn(int) -> bool` parameter changes the CONTEXT: `|x: int| x > k`
// is the function "x goes to x > k", with k taken from the surrounding code. Applied to a value
// it is that body with the value put in for x, which the verifier knows by itself (first probe).
// A lemma stated for every p, such as count_le_len, gives its fact for this closure when called
// with the closure as the argument. The parameter type `x: int` must be written.
proof fn r1_closure(s: Seq<int>, k: int)
    ensures
        count(s, |x: int| x > k) <= s.len(),
{
    // ? assert((|x: int| x > k)(k + 1));
    // ? assert(count(s, |x: int| x > k) <= s.len());
    count_le_len(s, |x: int| x > k);  // ◀ R1
    // ? assert(count(s, |x: int| k < x) <= s.len());
    // ? assert((|x: int| k < x) == (|x: int| x > k));
}

// ==== Part W ==================================================================================

// W1 · R1 + a quantified hypothesis over spec_fn parameters: count_mono requires
// `forall|y: int| f(y) ==> g(y)`. Called with two closures, that requirement becomes
// `forall|y: int| y > 5 ==> y > 0`, which the verifier proves by itself. With the closures
// swapped, it is false, and the call is rejected (probe).
proof fn w1_weaker(s: Seq<int>)
    ensures
        count(s, |x: int| x > 5) <= count(s, |x: int| x > 0),
{
    // ? count_mono(s, |x: int| x > 0, |x: int| x > 5);
    count_mono(s, |x: int| x > 5, |x: int| x > 0);  // ◀ W1
}

} // verus!
