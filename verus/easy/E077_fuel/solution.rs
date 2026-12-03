// E077 | Fuel | 2-3 min | reveal_with_fuel
// GOAL
//   Recursive spec fns unfold only one level per use ("fuel 1"). Prove three facts that need
//   several unfoldings, each with one reveal_with_fuel line instead of the chain of asserts that
//   E009 (Unfold pow2 by hand) wrote out. The skill is counting how much fuel each goal needs.
// BANNED: compute, compute_only, rlimit
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each lemma below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · pow2_plus3
  1. Count the unfoldings from pow2(n + 3) down to pow2(n), the term on the right side.         R2
  2. One line: reveal_with_fuel(pow2, k) with k at least that count.                           R1
  Checkpoints. Without the step: "postcondition not satisfied" on the ensures. With k one less
  than the count: the same error.
*/
// BEGIN SPEC
spec fn pow2(n: nat) -> nat
    decreases n,
{
    if n == 0 { 1 } else { 2 * pow2((n - 1) as nat) }
}

spec fn fib(n: nat) -> nat
    decreases n,
{
    if n < 2 { n } else { fib((n - 1) as nat) + fib((n - 2) as nat) }
}

proof fn pow2_plus3(n: nat)
    ensures pow2(n + 3) == 8 * pow2(n),
// END SPEC
{
    reveal_with_fuel(pow2, 3);
}

/* SKELETON · fib_plus4
  1. Count the levels. fib has two recursive calls: follow both branches until only fib(n + 1)
     and fib(n) are left. A term reached by a short path needs only that path's fuel.           R3
  2. One line: reveal_with_fuel(fib, k) with k at least that count.                            R1
  Checkpoints. Without the step: "postcondition not satisfied" on the ensures.
*/
// BEGIN SPEC
proof fn fib_plus4(n: nat)
    ensures fib(n + 4) == 3 * fib(n + 1) + 2 * fib(n),
// END SPEC
{
    reveal_with_fuel(fib, 2);
}

/* SKELETON · pow2_12
  1. Count the unfoldings from pow2(12) down to pow2(0), plus one to unfold pow2(0) itself.    R2
  2. One line: reveal_with_fuel(pow2, k) with k at least that count.                           R1
  Checkpoints. Without the step: "postcondition not satisfied" on the ensures. With k = 12
  (down to pow2(0) but not its value): the same error.
*/
// BEGIN SPEC
proof fn pow2_12()
    ensures pow2(12) == 4096,
// END SPEC
{
    reveal_with_fuel(pow2, 13);
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Count how many unfoldings each goal needs before it becomes plain arithmetic (R2).
H2. pow2(n + 3) -> pow2(n + 2) -> pow2(n + 1) -> pow2(n): three levels (R2). fib(n + 4): follow
    both calls; fib(n + 1) and fib(n) are both reached by level 2 (R3). pow2(12): twelve levels
    down plus one to unfold pow2(0) (R2). Fuel above the count is harmless for these three.
H3. reveal_with_fuel(pow2, 3); proves pow2_plus3. The other two have the same form, with fuel 2
    for fib and 13 for pow2(12).
*/
