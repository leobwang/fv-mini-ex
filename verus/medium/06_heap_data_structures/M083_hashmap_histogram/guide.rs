/* Guide for M083 (Histogram in a HashMap).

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
  - From a terminal: `tools/check-file verus/medium/06_heap_data_structures/M083_hashmap_histogram/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M083` runs every experiment and
    prints what it says. tools/check-file accepts only problem.rs, solution.rs and guide.rs (a
    scratch copy gives "not a problem file"): to try a SKELETON checkpoint in problem.rs, edit
    problem.rs in place, save, and undo afterwards. Plain `./check verus M083` prints only the
    last 25 lines of a failing run; `./check -v verus M083` prints all of it.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a café, not a histogram).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, Vec and v@, spec fn,
proof fn, recursive spec fns with decreases), unfolding a last-element spec fn on a prefix (M033,
M037), and std HashMap with its view m@, insert and the entry API (E061, E096).
*/
use vstd::prelude::*;
use std::collections::HashMap;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A café. The till log is a sequence of customer numbers, one entry per visit. Every visit earns
// the customer 2 stamps on a loyalty card: stamps(s, c) is the number of stamps customer c has
// after the visits in s. Like most recursive spec fns on sequences it peels off the LAST visit.
// The café's tables are numbered; maps are HashMap<u32, u32> (customer or table to a number).
spec fn stamps(s: Seq<u32>, c: u32) -> nat
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { stamps(s.drop_last(), c) + if s.last() == c { 2nat } else { 0nat } }
}

// ==== Part R ==================================================================================

// R1 · `assert(s[j] == c);` changes the CONTEXT: it puts the term s[j] there. `s.contains(c)` is
// `exists|j: int| 0 <= j < s.len() && s[j] == c`, and the verifier proves an exists only when a
// term s[j] that works is already in the context; it does not search for the index. The other
// direction, using a known `contains` to learn about the elements, it does by itself.
proof fn r1_came_last(s: Seq<u32>, c: u32)
    ensures
        s.push(c).contains(c),
{
    // ? assert(s.push(c).contains(c));
    // ? assert(forall|d: u32| #[trigger] s.push(c).contains(d) ==> s.contains(d) || d == c);
    assert(s.push(c)[s.len() as int] == c);  // ◀ R1
}

// R2 · `assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));` changes the CONTEXT: with
// it, stamps on the prefix one longer unfolds one visit (M037's R6, here with a second argument).
proof fn r2_unfold(s: Seq<u32>, k: int, c: u32)
    requires
        0 <= k < s.len(),
    ensures
        stamps(s.subrange(0, k + 1), c) == stamps(s.subrange(0, k), c) + if s[k] == c { 2nat } else { 0nat },
{
    assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));  // ◀ R2
}

// R3 · a proof fn that calls itself on s.drop_last(), with `decreases s.len()`, is a proof by
// induction: the call's `ensures` is the fact for the shorter log. Its `requires` (c is not in the
// shorter log) is a goal at the call; the verifier proves it by itself, since an index of
// s.drop_last() is an index of s.
proof fn r3_never_came(s: Seq<u32>, c: u32)
    requires
        !s.contains(c),
    ensures
        stamps(s, c) == 0,
    decreases s.len(),
{
    if s.len() > 0 {
        // ? assert(!s.drop_last().contains(c));
        r3_never_came(s.drop_last(), c);  // ◀ R3
    }
}

// R4 · `proof { if b { lemma(..); } }` in an exec fn changes the CONTEXT after the block: the
// lemma's `ensures` is known under the condition b. Its `requires` is a goal at the call, so a
// lemma that applies in one case only is called inside an `if` on that case.
fn r4_new_card(v: &Vec<u32>, c: u32, seen: bool) -> (n: u32)
    requires
        seen == v@.contains(c),
    ensures
        !seen ==> n == stamps(v@, c),
{
    proof {
        if !seen {
            r3_never_came(v@, c);  // ◀ R4
        }
    }
    // ? proof { r3_never_came(v@, c); }
    0
}

// R5 · a loop invariant `forall|t: u32| #[trigger] m@.dom().contains(t) <==> P(t, i)` changes the
// GOAL LIST: it says which keys the map holds after i passes, and each pass must keep it. After
// `m.insert(k, e)` the verifier knows m@ == old m@.insert(k, e), so it sees by itself that the key
// set gained k and nothing else. Without the invariant, after the loop nothing is known about m@.
fn r5_open_tables(n: u32) -> (m: HashMap<u32, u32>)
    ensures
        forall|t: u32| #[trigger] m@.dom().contains(t) <==> t < n,
{
    let mut m: HashMap<u32, u32> = HashMap::new();
    for i in 0..n
        invariant
            forall|t: u32| #[trigger] m@.dom().contains(t) <==> t < i,  // ◀ R5
    {
        // ? assert(!m@.dom().contains(i));
        m.insert(i, 0);
    }
    m
}

// R6 · an invariant bounding every value in the map, `forall|t| m@.dom().contains(t) ==> m@[t] <= i`,
// changes the GOAL LIST: each pass must keep it, and in exchange the exec `*r + 1` on a stored value
// cannot overflow. Here one guest sits down per round, at table i % 4, so no table has more
// guests than rounds so far.
fn r6_guests(n: u32) -> (m: HashMap<u32, u32>)
    ensures
        forall|t: u32| #[trigger] m@.dom().contains(t) ==> m@[t] <= n,
{
    let mut m: HashMap<u32, u32> = HashMap::new();
    for i in 0..n
        invariant
            forall|t: u32| #[trigger] m@.dom().contains(t) ==> m@[t] <= i,  // ◀ R6
    {
        let r = m.entry(i % 4).or_insert(0);
        *r = *r + 1;
    }
    m
}

// ==== Part W ==================================================================================

// W1 · R5 + R1: the map from each customer to the number of their latest visit. Its keys are
// exactly the customers in the log. Invariant: the keys are the customers in the scanned part
// (R5). In the body: name the new visit as an entry of the longer part (R1). After the loop: the
// scanned part is the whole log.
fn w1_latest_visit(v: &Vec<u32>) -> (m: HashMap<u32, u32>)
    ensures
        forall|c: u32| #[trigger] m@.dom().contains(c) <==> v@.contains(c),
{
    let mut m: HashMap<u32, u32> = HashMap::new();
    for i in 0..v.len()
        invariant
            forall|c: u32| #[trigger] m@.dom().contains(c) <==> v@.subrange(0, i as int).contains(c),  // ◀ W1
    {
        assert(v@.subrange(0, i + 1)[i as int] == v[i as int]);  // ◀ W1
        m.insert(v[i], i as u32);
    }
    assert(v@.subrange(0, v.len() as int) =~= v@);  // ◀ W1
    m
}

} // verus!
