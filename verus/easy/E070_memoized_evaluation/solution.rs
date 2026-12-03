// E070 | Memoized evaluation | 1-2 min | #[verifier::memoize], by (compute_only)
// GOAL
//   Prove fib(80) == 23416728348467685, where fib is the naive Fibonacci spec fn: fib(0) == 0,
//   fib(1) == 1, fib(n) == fib(n - 1) + fib(n - 2). Evaluated as written, fib(80) makes about
//   10^17 calls. Mark fib #[verifier::memoize] on the free line directly above its BEGIN SPEC
//   marker (the frozen region itself stays unchanged), then evaluate the goal by computation.
// BANNED: rlimit
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The lemma below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// Free line: an attribute written directly above the BEGIN SPEC marker below applies to fib.
#[verifier::memoize]
// BEGIN SPEC
spec fn fib(n: nat) -> nat
    decreases n,
{
    if n < 2 { n } else { fib((n - 1) as nat) + fib((n - 2) as nat) }
}
// END SPEC

/* SKELETON · fib80
  1. Memoize fib: #[verifier::memoize] on its own line directly above fib's BEGIN SPEC marker.
     Written inside the region, it would change the frozen spec.                               R1
  2. One line in the body: assert the ensures clause by (compute_only).                         R2
  Checkpoints. Without step 2: "postcondition not satisfied" on the ensures. Without step 1:
  "assert_by_compute timed out", an error that stops Verus before any results line.
*/
// BEGIN SPEC
proof fn fib80()
    ensures fib(80) == 23416728348467685,
// END SPEC
{
    assert(fib(80) == 23416728348467685) by (compute_only);
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. fib(80) is a closed term, so Verus's interpreter can evaluate it (E035), but not naively:
    each call makes two more. The interpreter must remember the calls it has evaluated (R1).
H2. The attribute goes on fib, whose definition is frozen: put it on the free line above fib's
    BEGIN SPEC marker. Then evaluate the ensures clause with the interpreter alone (R2).
H3. #[verifier::memoize] on the line above fib's `// BEGIN SPEC`, and in the body
    assert(fib(80) == 23416728348467685) by (compute_only);
*/
