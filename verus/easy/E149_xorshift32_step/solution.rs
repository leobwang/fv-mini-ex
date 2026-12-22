// E149 | xorshift32: exec step equals the spec | 2-3 min | xorshift PRNG, exec and spec ^ << >>, by (bit_vector) requires, induction over an iterate
// GOAL
//   A simulation run can be replayed only if its randomness can: the pseudo-random number generator
//   (PRNG) must be a fixed function of the seed. xorshift32 (Marsaglia) keeps one u32 state x and
//   steps it by  x ^= x << 13;  x ^= x >> 17;  x ^= x << 5;  the new state is also the random
//   number drawn. (^ is bitwise XOR; << and >> shift the 32 bits, dropping those pushed out and
//   filling with 0.) xs(x) is that step in the spec, and stream(seed, k) is the state after k steps
//   from seed.
//   (a) Implement the step: next(x) returns exactly xs(x).
//   (b) Prove that a nonzero state steps to a nonzero state. The state 0 steps to 0, so a generator
//       that ever reached 0 would return 0 forever.
//   (c) Prove that a stream with a nonzero seed therefore never reaches 0.
//
// GUIDE
//   Entries R1–R3 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function and the two lemmas below have SKELETONs: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · next
  1. Compute the three xor-shifts in the order of xs, each from the result of the one before, and
     return the last. The verifier matches the exec operators with the spec's: no proof.       R1
  Checkpoints (try them on a copy, with `tools/check-file <copy>`). A step left out, or the second
  shift taken from x instead of the first result: "postcondition not satisfied" on `r == xs(x)`.
*/
// BEGIN SPEC
// one xorshift32 step
spec fn xs(x: u32) -> u32 {
    let a = x ^ (x << 13);
    let b = a ^ (a >> 17);
    b ^ (b << 5)
}

// the state after k steps from seed
spec fn stream(seed: u32, k: nat) -> u32
    decreases k,
{
    if k == 0 { seed } else { xs(stream(seed, (k - 1) as nat)) }
}

fn next(x: u32) -> (r: u32)
    ensures
        r == xs(x),
// END SPEC
{
    let a = x ^ (x << 13);
    let b = a ^ (a >> 17);
    b ^ (b << 5)
}

/* SKELETON · nonzero_stays_nonzero
  1. One bit-vector assert of the postcondition, handing it the precondition with `requires`.  R2
  Checkpoints. With an empty body: "postcondition not satisfied". Without `by (bit_vector)`:
  "assertion failed". Without the assert's own `requires`: "bitvector assertion not satisfied".
*/
// BEGIN SPEC
proof fn nonzero_stays_nonzero(x: u32)
    requires
        x != 0,
    ensures
        xs(x) != 0,
// END SPEC
{
    assert(xs(x) != 0) by (bit_vector) requires x != 0;
}

/* SKELETON · stream_never_zero
  1. Split on k. For k == 0 the stream is the seed: nothing to do.
  2. For k > 0, call this lemma for k - 1: the state one step earlier is nonzero.              R3
  3. Call nonzero_stays_nonzero on that earlier state.                                         W1
  Checkpoints. Without step 2: "precondition not satisfied" at the call of step 3. Without
  step 3: "postcondition not satisfied". Without the split on k: "could not prove termination".
*/
// BEGIN SPEC
proof fn stream_never_zero(seed: u32, k: nat)
    requires
        seed != 0,
    ensures
        stream(seed, k) != 0,
    decreases k,
// END SPEC
{
    if k > 0 {
        stream_never_zero(seed, (k - 1) as nat);
        nonzero_stays_nonzero(stream(seed, (k - 1) as nat));
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. next needs only code, in the order of xs (R1). The first lemma is about bits, so it needs the
    bit-vector solver (R2). The second is about k steps, so it needs induction on k (R3).
H2. next: name the two intermediate values as xs does. nonzero_stays_nonzero: one assert of the
    ensures by (bit_vector), with x != 0 as its requires (R2). stream_never_zero: if k > 0, the
    recursive call for k - 1, then the first lemma at the state stream(seed, k - 1) (R3, W1).
H3. let a = x ^ (x << 13);  let b = a ^ (a >> 17);  b ^ (b << 5)
    assert(xs(x) != 0) by (bit_vector) requires x != 0;
    stream_never_zero(seed, (k - 1) as nat); nonzero_stays_nonzero(stream(seed, (k - 1) as nat));
*/
