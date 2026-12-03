/* Guide for M038 (Filter evens).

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
  - From a terminal: `tools/check-file verus/medium/03_vec_and_slice_algorithms/M038_filter_evens/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M038` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no evens, no filtered Vec).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, u32/u64/usize, Vec and v@,
Vec::new and push, spec fn, proof fn, assert and =~= on sequences).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// The guide filters with the predicate "x is below 100", written as the spec closure
// |x: u32| x < 100. s.filter(p) is vstd's Seq::filter: the elements of s on which p holds, in order.
// Seq notation: s.subrange(a, b) is s[a..b), the elements a to b-1 (a and b are int);
// s.last() is s[s.len()-1]; s.drop_last() is s without it; s.push(x) is s with x appended.

// ==== Part R ==================================================================================

// R1 · `reveal(Seq::filter);` changes the CONTEXT. vstd's Seq::filter is OPAQUE: outside a reveal
// the verifier knows only a few library facts about it (the filter of an empty sequence is empty,
// it is no longer than s), not its definition. After the reveal it may unfold the definition one
// level, which peels off the LAST element: s.filter(p) is s.drop_last().filter(p), with s.last()
// pushed on when p(s.last()). Closures are compared by their form after Verus's own
// simplification, not by meaning: renaming the bound variable gives the same closure, a
// different but equivalent body (x <= 99) does not. Copy the spec's closure.
proof fn r1_reveal_filter(s: Seq<u32>)
    requires
        s.len() > 0,
    ensures
        s.filter(|x: u32| x < 100) == if s.last() < 100 {
            s.drop_last().filter(|x: u32| x < 100).push(s.last())
        } else {
            s.drop_last().filter(|x: u32| x < 100)
        },
{
    // ? assert(s.filter(|x: u32| x < 100).len() <= s.len());
    // ? assert(s.filter(|x: u32| x < 100) == s.filter(|y: u32| y < 100));
    // ? assert(s.filter(|x: u32| x < 100) == s.filter(|x: u32| x <= 99));
    reveal(Seq::filter);  // ◀ R1
}

// R2 · `assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));` changes the CONTEXT. To
// unfold the filter of the prefix s[0..k+1) one level, the verifier needs "the longer prefix
// without its last element is the shorter prefix". Even with filter revealed it does not see that
// by itself: `=~=` makes it compare the two sequences element by element.
proof fn r2_unfold_prefix(s: Seq<u32>, k: int)
    requires
        0 <= k < s.len(),
    ensures
        s.subrange(0, k + 1).filter(|x: u32| x < 100) == if s[k] < 100 {
            s.subrange(0, k).filter(|x: u32| x < 100).push(s[k])
        } else {
            s.subrange(0, k).filter(|x: u32| x < 100)
        },
{
    reveal(Seq::filter);
    assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));  // ◀ R2
}

// R3 · a loop that walks v keeps an invariant about the PREFIX it has scanned,
// `r@ == F(v@.subrange(0, i as int))`, which changes the GOAL LIST (it must hold at i = 0 and be
// kept by each pass). After the loop it holds at i = v.len(), but about
// v@.subrange(0, v.len() as int). When the postcondition applies a function to v@ (here filter),
// the verifier does not replace that prefix by v@ by itself:
// `assert(v@.subrange(0, v.len() as int) =~= v@);` changes the CONTEXT and closes that gap.
fn r3_copy(v: &Vec<u32>) -> (r: Vec<u32>)
    ensures
        r@.filter(|x: u32| x < 100) == v@.filter(|x: u32| x < 100),
{
    let mut r: Vec<u32> = Vec::new();
    for i in 0..v.len()
        invariant
            r@ == v@.subrange(0, i as int),  // ◀ R3
    {
        r.push(v[i]);
    }
    // ? assert(r@ == v@.subrange(0, v.len() as int));
    // ? assert(r@.filter(|x: u32| x < 100) == v@.filter(|x: u32| x < 100));
    assert(v@.subrange(0, v.len() as int) =~= v@);  // ◀ R3
    r
}

// ==== Part W ==================================================================================

// W1 · R3 + R1 + R2: count the elements of v below 100, as the length of a filter.
//   invariant: c is the filter length of the scanned prefix (R3); no bound is needed for the
//   `+ 1`: the library fact "a filter is no longer than its sequence" gives c <= i;
//   in the body: reveal filter and unfold the prefix one element (R1, R2);
//   after the loop: the scanned prefix is all of v (R3).
//   The reveal must be INSIDE the loop body: a reveal above the loop does not reach the body
//   (inside a loop only the invariant and the loop's own facts are known).
fn w1_count_small(v: &Vec<u32>) -> (c: usize)
    ensures
        c == v@.filter(|x: u32| x < 100).len(),
{
    let mut c: usize = 0;
    proof { reveal(Seq::filter); }  // does not reach the loop body
    for i in 0..v.len()
        invariant
            c == v@.subrange(0, i as int).filter(|x: u32| x < 100).len(),  // ◀ W1
    {
        proof {
            reveal(Seq::filter);  // ◀ W1
            assert(v@.subrange(0, i + 1).drop_last() =~= v@.subrange(0, i as int));  // ◀ W1
        }
        if v[i] < 100 {
            c = c + 1;
        }
    }
    assert(v@.subrange(0, v.len() as int) =~= v@);  // ◀ W1
    // ? assert(c == v@.filter(|x: u32| x <= 99).len());
    c
}

} // verus!
