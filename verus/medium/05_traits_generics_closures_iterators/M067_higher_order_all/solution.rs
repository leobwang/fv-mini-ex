// M067 | Higher-order all-satisfy | 10-15 min | closures, f.requires, f.ensures, closure contracts
// GOAL
//   all_satisfy(v, f) calls f on the elements of v, stopping at the first false, and reports
//   whether all returned true.
//   Its spec talks about f only through f.requires / f.ensures. Then use it with a closure.
//   The check does not see the calls of f, only the result: a body that calls f once more after the
//   first false passes too.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · all_satisfy
  1. One loop over the positions: for i in 0..v.len(), with an early `return false`.
  2. Invariants. Inside the loop the `requires` are not known, so restate what you need (R3):
       f may be called on every u64        restated from `requires`, with its #[trigger]     R3
       f said true on every earlier element:  forall|j: int| 0 <= j < i ==> f.ensures(…)    R2
         (the first postcondition, with the bound v.len() replaced by i)
  3. In the body: call f on v[i] (R1: the call needs f.requires((v[i],)), which the restated
     invariant gives). If it returned false, return false: the call left f.ensures((v[i],), false)
     in the context, and that is the witness the `exists` postcondition needs (R2).
  4. After the loop return true: the invariant at i = v.len() is the first postcondition.
  Checkpoints. Without the restated `requires`: "Call to non-static function fails to satisfy
  `callee.requires(args)`" on the call f(v[i]). Without the "said true" invariant: "postcondition
  not satisfied" on the `b ==> forall …` clause. Returning true instead of false inside the loop:
  "postcondition not satisfied" on the same clause, "at this exit".
*/
// BEGIN SPEC
fn all_satisfy<F: Fn(u64) -> bool>(v: &Vec<u64>, f: F) -> (b: bool)
    requires forall|x: u64| #[trigger] f.requires((x,)),
    ensures
        b ==> forall|i: int| 0 <= i < v.len() ==> f.ensures((v[i],), true),
        !b ==> exists|i: int| 0 <= i < v.len() && f.ensures((v[i],), false),
// END SPEC
{
    for i in 0..v.len()
        invariant
            forall|x: u64| #[trigger] f.requires((x,)),
            forall|j: int| 0 <= j < i ==> #[trigger] f.ensures((v[j],), true),
    {
        if !f(v[i]) {
            return false;
        }
    }
    true
}

/* SKELETON · all_small
  1. One call: all_satisfy(v, a closure literal for "x < 10").                              R4
     The closure has no `requires`, so all_satisfy's requirement on f holds for every x; its
     `ensures` pins the result, so f.ensures((v[i],), r) becomes r == (v[i] < 10) (W2).
  Checkpoints. A closure without an `ensures` (|x: u64| x < 10): "postcondition not satisfied" on
  all_small's `ensures`. A closure with `requires x < 100`: "precondition not satisfied" at the
  call, pointing at all_satisfy's `requires forall|x: u64| …`.
*/
// BEGIN SPEC
fn all_small(v: &Vec<u64>) -> (b: bool)
    ensures b <==> forall|i: int| 0 <= i < v.len() ==> v[i] < 10,
// END SPEC
{
    all_satisfy(v, |x: u64| -> (r: bool) ensures r == (x < 10) { x < 10 })
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. all_satisfy is a plain loop with an early `return false` (R1, R2): after `let r = f(x);` Verus
    knows f.ensures((x,), r). all_small is one call to all_satisfy with a closure (R4).
H2. The loop invariant restates the requires about f (R3; loops don't see it otherwise) and says
    that f returned true on all earlier elements (R2, like W1's "every entry pushed so far"). For
    all_small, pass a closure with no requires whose own ensures pins its result (R4, W2), so
    f.ensures((x,), r) becomes r == (x < 10).
H3. invariant forall|x: u64| #[trigger] f.requires((x,)),
              forall|j: int| 0 <= j < i ==> #[trigger] f.ensures((v[j],), true),
    all_small:  all_satisfy(v, |x: u64| -> (r: bool) ensures r == (x < 10) { x < 10 })
*/
