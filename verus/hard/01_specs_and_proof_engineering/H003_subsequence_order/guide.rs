/* Guide for H003 (Subsequence is a partial order).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). Other probes are broken alternatives that show
    an error on purpose.
  - When a postcondition or assertion fails, the ✔/✘ tree under the error (--expand-errors)
    shows which part the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/hard/01_specs_and_proof_engineering/H003_subsequence_order/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H003` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no subsequences, no embeddings).
Assumed: Verus basics (spec fn, proof fn, requires/ensures, assert, a lemma call), a recursive
proof fn with `decreases n` as an induction (M006, M007), `forall` with `#[trigger]` (E027),
`choose` (E028), and spec_fn values and spec closures as arguments (E067).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// below(s, t, w): the index map w sends every position of s to a position of t that holds a value
// at least as large. dominated(s, t): some such map exists. w is a spec_fn(int) -> int, a
// mathematical function used as a value.
pub open spec fn below(s: Seq<int>, t: Seq<int>, w: spec_fn(int) -> int) -> bool {
    forall|i: int| 0 <= i < s.len() ==> 0 <= #[trigger] w(i) < t.len() && s[i] <= t[w(i)]
}

pub open spec fn dominated(s: Seq<int>, t: Seq<int>) -> bool {
    exists|w: spec_fn(int) -> int| #[trigger] below(s, t, w)
}

// climbs(g, n): on [0, n) every later value of g is at least 2 above every earlier one. The
// trigger has TWO terms, g(i) and g(j): an instance needs both in the context.
pub open spec fn climbs(g: spec_fn(int) -> int, n: nat) -> bool {
    forall|i: int, j: int| 0 <= i < j < n ==> #[trigger] g(i) + 2 <= #[trigger] g(j)
}

// ==== Part R ==================================================================================

// R1 · `assert(P(x, |i: int| e));` proves the GOAL `exists|f: spec_fn(int) -> int| P(x, f)`.
// Verus never invents a function for an `exists`: it needs an instance of the trigger P(x, ·) at
// a function you write, here a closure. The assert checks P at that closure, and the `exists`
// then follows from it.
proof fn r1_witness(s: Seq<int>)
    ensures
        dominated(s, s + s),
{
    // ? assert(dominated(s, s + s));
    // ? assert(below(s, s + s, |i: int| i + 1));
    assert(below(s, s + s, |i: int| i + s.len()));  // ◀ R1
}

// R2 · `let w = choose|w: spec_fn(int) -> int| P(w);` changes the CONTEXT: when the `exists` is
// known (here from `requires`), P(w) is known for the chosen w. Write the predicate exactly as in
// the `exists`, with the type on the bound variable. Then w is an ordinary value: apply it,
// pass it to a lemma, or use it inside a new witness. A `choose` over a predicate whose `exists`
// is not known returns a function about which nothing is known.
proof fn r2_choose(s: Seq<int>, t: Seq<int>, x: int)
    requires
        dominated(s, t),
    ensures
        dominated(s, t.push(x)),
{
    let w = choose|w: spec_fn(int) -> int| below(s, t, w);
    // ? assert(below(s, t, w));
    // ? let v = choose|v: spec_fn(int) -> int| below(t, s, v); assert(below(s, t, v));
    // ? assert(dominated(s, t.push(x)));
    assert(below(s, t.push(x), w));  // ◀ R2
}

// R3 · a `forall` whose trigger has two terms, `#[trigger] g(i) … #[trigger] g(j)`, adds an
// instance to the CONTEXT only when both g(a) and g(b) occur. A goal that mentions g(0) and g(2)
// gets the pair (0, 2), never (0, 1) or (1, 2): assert the instance you need, and its terms bring
// the pair in.
proof fn r3_instance(g: spec_fn(int) -> int)
    requires
        climbs(g, 3),
    ensures
        g(0) + 4 <= g(2),
{
    // ? assert(g(0) + 2 <= g(2));
    assert(g(0) + 2 <= g(1));  // ◀ R3
}

// R4 · a fact for every i < n about one fixed function g, by recursion on n. The call at n - 1
// changes the CONTEXT with the fact for i < n - 1; its `requires` at n - 1 follow from those at n
// by themselves. The body adds the new position i = n - 1, here with an R3 instance.
proof fn r4_climb(g: spec_fn(int) -> int, n: nat)
    requires
        climbs(g, n),
    ensures
        forall|i: int| 0 <= i < n ==> g(0) + 2 * i <= #[trigger] g(i),
    decreases n,
{
    if n > 0 {
        r4_climb(g, (n - 1) as nat);  // ◀ R4
        // ? assert(g(0) + 2 * (n - 1) <= g(n - 1));
        if n >= 2 {
            assert(g(n - 2) + 2 <= g(n - 1));  // ◀ R4
        }
    }
}

// R5 · `assert forall|i: int| R(i) implies Q(i) by { … }` changes the CONTEXT with
// forall i. R(i) ==> Q(i), proved for an arbitrary i inside the block. Use it when Q(i) follows
// from a fact whose trigger term (w(i)) is not in Q(i): mention it inside the block. Sequence
// equality is extensional, so pointwise equality and equal lengths then give s == t.reverse().
proof fn r5_pointwise(s: Seq<int>, t: Seq<int>, w: spec_fn(int) -> int)
    requires
        s.len() == t.len(),
        forall|i: int| 0 <= i < s.len() ==> s[i] == t[#[trigger] w(i)],
        forall|i: int| 0 <= i < s.len() ==> #[trigger] w(i) == s.len() - 1 - i,
    ensures
        s == t.reverse(),
{
    // ? assert(s =~= t.reverse());
    assert forall|i: int| 0 <= i < s.len() implies s[i] == t.reverse()[i] by {
        assert(w(i) == s.len() - 1 - i);  // ◀ R5
    }
}

// ==== Part W ==================================================================================

// W1 · R2 + R1: a closure witness defined by cases, built on a chosen witness. The old positions
// keep w's target; the new last position of s.push(x) goes to the new last position of t.push(x).
proof fn w1_push_both(s: Seq<int>, t: Seq<int>, x: int)
    requires
        dominated(s, t),
    ensures
        dominated(s.push(x), t.push(x)),
{
    let w = choose|w: spec_fn(int) -> int| below(s, t, w);
    // ? assert(below(s.push(x), t.push(x), w));
    assert(below(s.push(x), t.push(x), |i: int| if i < s.len() { w(i) } else { t.len() as int }));  // ◀ W1
}

// W2 · R2 + R4 + R3: choose a function from an `exists`, pass it to the R4 lemma, then take the
// instance at the last position. room(n, m): some g climbs on [0, n) with values in [0, m).
pub open spec fn room(n: nat, m: int) -> bool {
    exists|g: spec_fn(int) -> int| #[trigger] climbs(g, n) && forall|i: int| 0 <= i < n ==> 0 <= #[trigger] g(i) < m
}

proof fn w2_room(n: nat, m: int)
    requires
        n >= 1,
        room(n, m),
    ensures
        2 * n - 2 < m,
{
    let g = choose|g: spec_fn(int) -> int| climbs(g, n) && forall|i: int| 0 <= i < n ==> 0 <= #[trigger] g(i) < m;
    r4_climb(g, n);  // ◀ W2
    // ? assert(2 * n - 2 < m);
    assert(g(0) + 2 * (n - 1) <= g(n - 1));  // ◀ W2
}

} // verus!
