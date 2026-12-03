// E040 | Ghost argument | 2-3 min | Ghost<T> parameters
// GOAL
//   Implement double_pow, which takes the exponent only as a ghost argument,
//   then use it twice in quad.
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · double_pow
  1. Return x doubled, computed from x alone. k is a ghost parameter: the requires use it to say
     what x is, and the ensures to say what r must be, but exec code cannot read it.             R1
  Checkpoints. Reading k in the body (`let e = k;`): "cannot access spec-mode place in
  executable context", a compile error. With the stub's 0: "postcondition not satisfied".
*/
// BEGIN SPEC
spec fn pow2(n: nat) -> nat
    decreases n,
{
    if n == 0 { 1 } else { 2 * pow2((n - 1) as nat) }
}

fn double_pow(x: u64, Ghost(k): Ghost<nat>) -> (r: u64)
    requires
        x == pow2(k),
        x <= 0x4000_0000_0000_0000,
    ensures r == pow2(k + 1),
// END SPEC
{
    x * 2
}

/* SKELETON · quad
  1. Double x with double_pow. Its Ghost(..) argument is the exponent of the value you pass:
     double_pow's requires at that exponent become goals here, its ensures are known after.      R2
  2. Double the result again. That value has a different exponent: pass, as a spec expression
     inside Ghost(..), the exponent the first call's ensures gave it.                            R2
  Checkpoints. Without step 2 (returning the first result): "postcondition not satisfied" on
  the ensures. With Ghost(k) again in the second call: "precondition not satisfied" pointing at
  x == pow2(k) in double_pow's requires (✘ y == pow2(k)), and "postcondition not satisfied".
  Without step 1 (one call on x, with Ghost(k + 1)): "precondition not satisfied" at that call.
*/
// BEGIN SPEC
fn quad(x: u64, Ghost(k): Ghost<nat>) -> (r: u64)
    requires
        x == pow2(k),
        x <= 0x2000_0000_0000_0000,
    ensures r == pow2(k + 2),
// END SPEC
{
    let y = double_pow(x, Ghost(k));
    double_pow(y, Ghost(k + 1))
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. double_pow is one multiplication on x; the ghost k only appears in the contract (R1).
H2. In quad, call double_pow twice (R2). Each call's Ghost(..) argument is the exponent of the
    value passed: k for x, and for the first result the exponent its ensures gives, k + 1.
H3. let y = double_pow(x, Ghost(k)); double_pow(y, Ghost(k + 1))
*/
