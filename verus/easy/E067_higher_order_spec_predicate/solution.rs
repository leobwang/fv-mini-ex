// E067 | Higher-order spec predicate | 1-2 min | spec_fn parameters, spec closures as arguments
// GOAL
//   A spec fn can take a predicate as an argument: p: spec_fn(int) -> bool is a mathematical
//   function from int to bool, applied as p(x), and a closure such as |x: int| x >= k is one.
//   Write the body of all(s, p): "p holds for every element of the sequence s". The four lemmas
//   and their empty bodies are frozen: your all alone must make them verify. all_intro builds
//   all(s, p) from the fact at every element and all_elim reads one element's fact back out, so
//   together they fix what all means. all_weaken trades p for any weaker q, and all_above passes
//   the closure |x: int| x >= k, which uses the lemma's own parameter k.
//
// GUIDE
//   Entries R1 (the construct) and W1 (it with a quantified hypothesis), each an experiment
//   (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · all
  1. The body is one boolean: a forall over the positions i of s, with the guard
     0 <= i < s.len() on the left of ==>.
  2. On the right of ==>: apply p to the element at position i, as you would call a spec fn.  R1
  Checkpoints. With the stub (false): "postcondition not satisfied" on the ensures of all_intro
  and of all_above. Without the guard of step 1: the same two errors. With `true` (no step 2): on
  all_elim's ensures. With #[trigger] written on the application of step 2: on all_weaken's
  ensures (see Traps in cheatsheet.md).
*/
// BEGIN SPEC
spec fn all(s: Seq<int>, p: spec_fn(int) -> bool) -> bool
// END SPEC
{
    forall|i: int| 0 <= i < s.len() ==> p(s[i])
}

// BEGIN SPEC
proof fn all_intro(s: Seq<int>, p: spec_fn(int) -> bool)
    requires
        forall|i: int| 0 <= i < s.len() ==> p(#[trigger] s[i]),
    ensures
        all(s, p),
{
}

proof fn all_elim(s: Seq<int>, p: spec_fn(int) -> bool, i: int)
    requires
        all(s, p),
        0 <= i < s.len(),
    ensures
        p(s[i]),
{
}

proof fn all_weaken(s: Seq<int>, p: spec_fn(int) -> bool, q: spec_fn(int) -> bool)
    requires
        all(s, p),
        forall|x: int| #[trigger] p(x) ==> q(x),
    ensures
        all(s, q),
{
}

proof fn all_above(s: Seq<int>, k: int)
    requires
        forall|i: int| 0 <= i < s.len() ==> #[trigger] s[i] > k,
    ensures
        all(s, |x: int| x >= k),
{
}
// END SPEC

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. all(s, p) is a forall over the positions of s, and p is applied like any spec fn: p(x) (R1).
H2. The guard 0 <= i < s.len() keeps i inside s; on the right of ==> goes p of the element at i.
    The lemmas then verify by themselves: when all_above passes |x: int| x >= k, Verus puts s[i]
    in for x (R1's probe), and all_weaken's hypothesis is the W1 pattern.
H3. forall|i: int| 0 <= i < s.len() ==> p(s[i])
    (let Verus choose the trigger s[i]; do not write #[trigger] on p(s[i]).)
*/
