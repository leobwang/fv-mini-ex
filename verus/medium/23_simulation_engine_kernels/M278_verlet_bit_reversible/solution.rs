// M278 | Bit-reversible Verlet integration | 15-20 min | wrapping_add and wrapping_sub in specs, recursion that peels the first step, last-step lemma by induction, spec_fn parameter, explicit unfolding, exists witness, Verlet integration [R65]
// GOAL
//   Molecular dynamics runs a particle forward in small time steps. With floats, rounding errors mean
//   that running back does not, in general, reach the exact start. Levesque and Verlet (1993) used
//   integers instead, and then the way back is exact, to the last bit. This problem is their method
//   for one particle.
//   A position is a u32: a site on a ring of 2^32 sites, so all arithmetic wraps around modulo 2^32.
//   The state is the pair (prev, cur) of the last two positions; no velocity is stored, cur - prev
//   plays its part. One step of position Verlet computes, for a force field f (the push at a position),
//     vstep(f, prev, cur) = cur + cur - prev + f(cur)          (modulo 2^32)
//   and the pair becomes (cur, vstep(f, prev, cur)). run(f, prev, cur, k) is the pair after k steps.
//     simulate             n steps in exec code with the force `spring`, which pulls toward site 0:
//                          with x read as a signed number, spring(x) = -(x / 8), x / 8 rounded down.
//     verlet_reversible    for EVERY force f, start (p, c) and k: run k steps, swap the pair (this
//                          reverses the velocity), run k more steps. You are at the swapped start.
//     damp_not_reversible  friction destroys this. damp is one step of integer drag on a speed v: it
//                          loses v / 4, rounded down. Two different speeds become the same, so no
//                          function can undo the step.
//   Example: prev = 1000, cur = 1010: spring(1010) = -126, so next = 1010 + 1010 - 1000 - 126 = 894.
//   Back from the swapped pair (894, 1010): 1010 + 1010 - 894 - 126 = 1000.
//
// GUIDE
//   Entries R1–R7 and worked combinations W1–W2, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The functions below have SKELETONs: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
// The force of a spring toward site 0: x is read as a signed number, and `>> 3` divides it by 8,
// rounding down.
spec fn spring(x: u32) -> u32 {
    0u32.wrapping_sub(((x as i32) >> 3) as u32)
}

// The same force in exec code. It is given: call it.
fn force(x: u32) -> (r: u32)
    ensures
        r == spring(x),
{
    0u32.wrapping_sub(((x as i32) >> 3) as u32)
}

// The next position: cur + cur - prev + f(cur), modulo 2^32.
spec fn vstep(f: spec_fn(u32) -> u32, prev: u32, cur: u32) -> u32 {
    cur.wrapping_add(cur).wrapping_sub(prev).wrapping_add(f(cur))
}

// The last two positions after k steps from (prev, cur). The recursion does the FIRST step, then
// the other k - 1.
spec fn run(f: spec_fn(u32) -> u32, prev: u32, cur: u32, k: nat) -> (u32, u32)
    decreases k,
{
    if k == 0 { (prev, cur) } else { run(f, cur, vstep(f, prev, cur), (k - 1) as nat) }
}

// One step of integer drag on a speed v.
spec fn damp(v: u32) -> u32 {
    v.wrapping_sub(v / 4)
}
// END SPEC

// WHY: run peels off its first step, but the loop and the way back need the last one.
proof fn run_last(f: spec_fn(u32) -> u32, p: u32, c: u32, k: nat)
    ensures
        ({
            let (a, b) = run(f, p, c, k);
            run(f, p, c, k + 1) == (b, vstep(f, a, b))
        }),
    decreases k,
{
    if k == 0 {
        assert(run(f, c, vstep(f, p, c), 0) == (c, vstep(f, p, c)));
    } else {
        run_last(f, c, vstep(f, p, c), (k - 1) as nat);
    }
}

/* SKELETON · simulate
  1. Two variables hold the pair, and one loop, for i in 0..n, does one step per pass: compute the
     new position from both variables and force(…), then move the pair along. Every + and - is a
     wrapping one.                                                                          R1, R5
  2. Invariant: the pair is the spec's pair after i steps. The force argument of run is the closure
     written in the ensures clause.                                                         R5, R6
  3. The gap: a pass adds one step at the END of the run, but run peels off its FIRST step. State
     the missing fact as a proof fn of your own, outside the spec regions (above this skeleton, say),
     for any force: how do you get the pair after k + 1 steps from the pair after k steps?  R2, W1
  4. Prove it by induction on k. For k > 0 the induction hypothesis is about the run that starts one
     step later.                                                                                R4
     For k == 0 the verifier needs to see that a run of 0 steps changes nothing.                R3
  5. In the loop body, call your lemma in a proof block.                                        R6
  Checkpoints.
  - Without the invariant: "postcondition not satisfied" on the ensures clause of simulate.
  - Without step 5: "invariant not satisfied at end of loop body". The same error when the first
    variable is overwritten before the new position is computed from it.
  - With a plain + or - in place of a wrapping one: "possible arithmetic underflow/overflow".
  - Without the k == 0 part of step 4: "postcondition not satisfied" on your lemma's ensures.
  (Try a checkpoint on a copy of this file: tools/check-file <copy>.)
*/
// BEGIN SPEC
fn simulate(p: u32, c: u32, n: u64) -> (r: (u32, u32))
    ensures
        r == run(|x: u32| spring(x), p, c, n as nat),
// END SPEC
{
    let mut a = p;
    let mut b = c;
    for i in 0..n
        invariant
            (a, b) == run(|x: u32| spring(x), p, c, i as nat),
    {
        proof { run_last(|x: u32| spring(x), p, c, i as nat); }
        let next = b.wrapping_add(b).wrapping_sub(a).wrapping_add(force(b));
        a = b;
        b = next;
    }
    (a, b)
}

/* SKELETON · verlet_reversible
  1. One step first, on paper: vstep(f, vstep(f, p, c), c) is p, because both calls of f are at c and
     cancel. The verifier finds this by itself, for any f: nothing to write.                R1, R2
  2. Induction on k, so the rest is under if k > 0. Draw the way out and the way back as one line of
     2 * k steps. The outermost two steps, the first one out and the last one back, undo each other.
     Between them lies a round trip of k - 1 steps: from which pair does it start? That is the
     induction hypothesis.                                                                      R4
  3. The way back is a run from the swapped end pair. Step 2 needs its LAST step split off: your
     lemma from simulate, at that pair.                                                         W2
  Checkpoints. Each of these gives "postcondition not satisfied" on the ensures clause.
  - The empty body (the stub), step 2 without step 3, and step 3 without step 2.
  - The induction hypothesis at the pair (p, c) itself.
  - Your lemma at (p, c), the start of the way out, in place of the swapped end pair.
  Without the if around the calls: "could not prove termination".
  (Try a checkpoint on a copy of this file: tools/check-file <copy>.)
*/
// BEGIN SPEC
proof fn verlet_reversible(f: spec_fn(u32) -> u32, p: u32, c: u32, k: nat)
    ensures
        ({
            let (a, b) = run(f, p, c, k);
            run(f, b, a, k) == (c, p)
        }),
    decreases k,
// END SPEC
{
    if k > 0 {
        let (a, b) = run(f, p, c, k);
        verlet_reversible(f, c, vstep(f, p, c), (k - 1) as nat);
        run_last(f, b, a, (k - 1) as nat);
    }
}

/* SKELETON · damp_not_reversible
  1. Find the two speeds by hand: write down v - v / 4 for v = 0, 1, 2, 3, … Which value comes
     twice?                                                                                     R7
  2. Assert that damp gives the same result for them. That they differ needs nothing written.   R7
  Checkpoints.
  - The empty body (the stub), or the two speeds only named with let: "postcondition not satisfied"
    on the exists clause.
  - The assert at the speeds 4 and 5: "assertion failed".
  (Try a checkpoint on a copy of this file: tools/check-file <copy>.)
*/
// BEGIN SPEC
proof fn damp_not_reversible()
    ensures
        exists|a: u32, b: u32| a != b && #[trigger] damp(a) == #[trigger] damp(b),
// END SPEC
{
    assert(damp(3) == damp(4));
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. simulate: the loop is R5 with your vstep in the body, but run peels the wrong end, so the body
    needs a lemma: W1 with "one more step of the pair" in place of "one more term". The same lemma
    then serves verlet_reversible, where the last step of the way back must be split off (W2).
    damp_not_reversible: rounding down squeezes two speeds into one (R7).
H2. The lemma: the pair after k + 1 steps is (b, vstep(f, a, b)), where (a, b) is the pair after k
    steps. Induction on k with the hypothesis at (c, vstep(f, p, c)); for k == 0 assert what run
    gives for 0 steps from that pair (R3). In verlet_reversible the hypothesis is at the same pair,
    (c, vstep(f, p, c)), and the lemma at (b, a), both with k - 1. The speeds are 3 and 4.
H3. proof fn run_last(f: spec_fn(u32) -> u32, p: u32, c: u32, k: nat)
        ensures ({ let (a, b) = run(f, p, c, k); run(f, p, c, k + 1) == (b, vstep(f, a, b)) }),
        decreases k,
    base case: assert(run(f, c, vstep(f, p, c), 0) == (c, vstep(f, p, c)));
    simulate: invariant (a, b) == run(|x: u32| spring(x), p, c, i as nat), and in the body
        proof { run_last(|x: u32| spring(x), p, c, i as nat); }
    verlet_reversible: let (a, b) = run(f, p, c, k);, then run_last at (b, a) and the hypothesis.
*/
