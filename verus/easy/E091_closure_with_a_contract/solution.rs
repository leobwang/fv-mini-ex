// E091 | Closure with a contract | 2-3 min | closure literal with requires/ensures, f.requires, f.ensures, higher-order fn
// GOAL
//   p is a price in integer cents (p <= 1_000_000). Return p plus 10% tax, rounded down:
//   r == p + p / 10 (`/` on integers rounds down). Compute it by passing a closure literal that
//   carries its own requires and ensures to the given apply(f, x), which calls f once on x.
//   apply's contract mentions f only through f.requires((x,)), "f may be called on x", and
//   f.ensures((x,), r), "r is a result f may return on x"; (x,) is the one-element argument tuple.
//   The verifier cannot force the call: `p + p / 10` alone also passes, and teaches nothing.
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
fn apply<F: Fn(u64) -> u64>(f: F, x: u64) -> (r: u64)
    requires
        f.requires((x,)),
    ensures
        f.ensures((x,), r),
{
    f(x)
}
// END SPEC

/* SKELETON · add_tax
  1. A closure literal on one price, |x: u64| -> (y: u64), whose body computes x + x / 10.
  2. Its `requires`: the bound that keeps that body from overflowing, the same bound as
     add_tax's own, with x for p.                                                              R2
  3. Its `ensures`: what its result is, in the words of add_tax's `ensures`, with x for p and
     y for r.                                                                                  R1
  4. Return apply(that closure, p). apply's `requires` is the closure's `requires` at p, which
     add_tax's `requires` gives (R2); its `ensures` is the closure's `ensures` at p, which is
     add_tax's postcondition (R1).
  Checkpoints. Without step 3 (no `ensures` on the closure): "postcondition not satisfied" on
  add_tax's `ensures`. Without step 2: "possible arithmetic underflow/overflow" on x + x / 10
  inside the closure. A tighter bound in step 2 (x <= 1000): "precondition not satisfied" at the
  call to apply, pointing at apply's `requires`.
*/
// BEGIN SPEC
fn add_tax(p: u64) -> (r: u64)
    requires
        p <= 1_000_000,
    ensures
        r == p + p / 10,
// END SPEC
{
    let tax = |x: u64| -> (y: u64)
        requires x <= 1_000_000,
        ensures y == x + x / 10,
    {
        x + x / 10
    };
    apply(tax, p)
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. apply tells you nothing about its result except what the closure's own contract says, so
    the closure needs an `ensures` (R1) and, for its arithmetic, a `requires` (R2).
H2. Write the closure like W1's: `|x: u64| -> (y: u64) requires … ensures … { … }`, with the
    requires restating add_tax's bound and the ensures restating add_tax's postcondition, both
    with x for p. Then pass it to apply together with p.
H3. let tax = |x: u64| -> (y: u64) requires x <= 1_000_000, ensures y == x + x / 10, { … };
    then return apply(tax, p).
*/
