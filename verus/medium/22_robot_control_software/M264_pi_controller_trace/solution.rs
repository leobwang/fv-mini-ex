// M264 | Fixed-point PI controller over a trace: saturation, slew and anti-windup | 15-20 min | &mut self with a frozen wf, runtime-gain products (nonlinear_arith), truncating signed division, opaque spec fn, recursive state spec, lemma about the spec
// GOAL
//   One axis of a drone's rate controller, after RateControl::update and updateIntegral in PX4 (an
//   open-source autopilot). Time is discrete: errs[k] is the rate error at control step k, the wanted
//   turn rate minus the measured one. At each step the controller turns the error err into a motor
//   command u, from two terms:
//     P (proportional)   kp * err, where the constant kp >= 0 is the proportional gain.
//     I (integral)       integ, a running sum of ki * err over the steps, where the constant ki >= 0
//                        is the integral gain. It removes an error that P alone would leave.
//   Three limits: the output stays in -U_MAX ..= U_MAX (saturation), it moves by at most SLEW per
//   step (slew), and integ stays in -I_MAX ..= I_MAX.
//   Windup: while u is held at a limit, the error persists and integ would keep growing, and later
//   that large sum drives u too far. Anti-windup: do not add to integ in that situation.
//   All numbers are Q16.16 fixed point: the integer n stands for n / 0x1_0000. The product of two
//   such numbers is divided by 0x1_0000 again, and Rust's `/` rounds toward zero.
//   Left out: PX4's derivative (D) and feed-forward terms, the time step (taken to be inside ki) and
//   its reduction of ki at large errors. Added here: the limits on u itself. PX4 is told about
//   saturation by flags from the motor mixer; here the controller compares u before and after limiting.
//   Implement two methods, each exactly as its spec says:
//     step   one control step, `next`:
//              raw = kp * err + integ is the output before limiting. u is raw limited to the slew
//              range around the last output u_prev, cut to -U_MAX ..= U_MAX.
//              Anti-windup: when u was limited and err pushes further into the limit (raw > u with
//              err > 0, or raw < u with err < 0), integ stays. Otherwise it grows by ki * err and is
//              limited to -I_MAX ..= I_MAX.
//     run    one step per entry of errs, with all outputs in out. Prove also that the outputs
//            respect both limits on u over the whole trace, that is, all of errs (limits_ok).
//   Example: kp = 0x8000 (0.5), ki = 0x4000 (0.25), integ = 0, u_prev = 0; SLEW is 0x800 (1/32).
//     err = -5:       kp * err / 0x1_0000 = -2.5, so raw = -2 and u = -2. Not limited, so integ
//                     grows by -1.25, rounded to -1.
//     err = 0x1_0000: raw = 0x8000, but the slew range is -0x800 ..= 0x800, so u = 0x800. raw > u
//                     and err > 0: integ stays 0.
//
// GUIDE
//   Entries R1–R6: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The methods below have SKELETONs: the order in which those entries are used.

use vstd::prelude::*;

verus! {

fn q16_mul(k: i64, e: i32) -> (r: i64)
    requires
        0 <= k <= 0x10_0000,
    ensures
        r == q_mul(k, e),
        -0x8_0000_0000 <= r <= 0x8_0000_0000,
{
    assert(-0x8_0000_0000_0000 <= k * e <= 0x8_0000_0000_0000) by (nonlinear_arith)
        requires 0 <= k <= 0x10_0000;
    k * e as i64 / 0x1_0000
}

proof fn next_slew(kp: i64, ki: i64, s: State, err: i32)
    requires
        -U_MAX <= s.u <= U_MAX,
    ensures
        -SLEW <= next(kp, ki, s, err).u - s.u <= SLEW,
{
    reveal(next);
}

// BEGIN SPEC
// Limits, in Q16.16: one unit is 1/0x1_0000.
const U_MAX: i32 = 0x1_0000;  // largest |u|: full torque, 1.0
const SLEW: i32 = 0x0800;     // largest change of u in one control step: 1/32
const I_MAX: i64 = 0x5000;    // largest |integ|: 0.3125

// a / b rounded toward zero, which is what Rust's `/` does on signed integers (b > 0).
spec fn tdiv(a: int, b: int) -> int {
    if a >= 0 { a / b } else { -((-a) / b) }
}

// Gain k times error e, both Q16.16, rescaled to Q16.16.
spec fn q_mul(k: i64, e: i32) -> int {
    tdiv(k * e, 0x1_0000)
}

spec fn max(a: int, b: int) -> int {
    if a >= b { a } else { b }
}

spec fn min(a: int, b: int) -> int {
    if a <= b { a } else { b }
}

// x, or the nearer end of lo ..= hi when x lies outside it.
spec fn clamp(x: int, lo: int, hi: int) -> int {
    if x < lo { lo } else if x > hi { hi } else { x }
}

// The controller: its two gains, then what it remembers between steps.
struct Pi {
    kp: i64,
    ki: i64,
    integ: i64,
    u_prev: i32,
}

// The remembered part, as unbounded integers: the integral and the last output.
struct State {
    integ: int,
    u: int,
}

impl Pi {
    spec fn wf(self) -> bool {
        &&& 0 <= self.kp <= 0x10_0000  // gains 0 to 16.0
        &&& 0 <= self.ki <= 0x10_0000
        &&& -I_MAX <= self.integ <= I_MAX
        &&& -U_MAX <= self.u_prev <= U_MAX
    }

    spec fn state(self) -> State {
        State { integ: self.integ as int, u: self.u_prev as int }
    }
}

// One control step with gains kp and ki, from state s, with error err.
#[verifier::opaque]
spec fn next(kp: i64, ki: i64, s: State, err: i32) -> State {
    let raw = q_mul(kp, err) + s.integ;
    let u = clamp(raw, max(-U_MAX, s.u - SLEW), min(U_MAX as int, s.u + SLEW));
    let windup = (raw > u && err > 0) || (raw < u && err < 0);
    State {
        integ: if windup { s.integ } else { clamp(s.integ + q_mul(ki, err), -I_MAX, I_MAX as int) },
        u,
    }
}

// The state after k control steps that start at p and see the errors errs[0], ..., errs[k - 1].
spec fn state_at(p: Pi, errs: Seq<i32>, k: int) -> State
    decreases k,
{
    if k <= 0 { p.state() } else { next(p.kp, p.ki, state_at(p, errs, k - 1), errs[k - 1]) }
}

// What the motor sees when u0 is followed by the outputs out: torque in range, and no jumps.
spec fn limits_ok(u0: i32, out: Seq<i32>) -> bool {
    &&& forall|k: int| 0 <= k < out.len() ==> -U_MAX <= #[trigger] out[k] <= U_MAX
    &&& out.len() > 0 ==> -SLEW <= out[0] - u0 <= SLEW
    &&& forall|j: int, k: int| 0 <= j && k == j + 1 && k < out.len()
            ==> -SLEW <= #[trigger] out[k] - #[trigger] out[j] <= SLEW
}
// END SPEC

impl Pi {
    /* SKELETON · step
      1. Write a helper fn directly under `verus! {`: a gain (i64, in the range wf gives) and an
         error (i32); it returns their rescaled product as an i64. Contract: the result is what
         q_mul says, and it lies in a two-sided literal range (needed by the caller's `+`).      R1
         Body: bound the full product first (gain at most 2^20, |error| at most 2^31), multiply in
         i64, divide by 0x1_0000. The division needs no proof.                                R1, R2
      2. `next` is opaque: open its body before anything else.                                    R3
      3. Follow `next`: raw from the OLD integral, in i64; the two ends of the allowed range; u.
         Turn u into an i32 only after limiting it. wf keeps u_prev - SLEW and u_prev + SLEW
         in range.                                                                                W1
      4. Decide with raw, u and err whether the integral stays; otherwise update and limit it.
      5. Store u as the last output and return it. Every ensures clause is then known.            R4
      Checkpoints.
      - Helper without the product bound: "possible arithmetic underflow/overflow" on the product and
        "postcondition not satisfied" on the range clause. Helper without the range clause: "possible
        arithmetic underflow/overflow" on both additions to integ in step.
      - Without step 2: "postcondition not satisfied" on the final(self).state() clause, with ✘ on both
        halves (.integ and .u) in the tree.
      - raw turned into an i32 before it is limited: the same clause and again ✘ on both halves, but
        now with a note at the cast, "value may be out of range of the target type". (✘ on .u only if
        the anti-windup test still uses the i64 raw.)
      - u not stored in step 5: the same clause, ✘ on .u only, and "postcondition not satisfied" on
        u == final(self).u_prev.
      - No anti-windup test, or one that asks whether raw passed U_MAX (not whether it passed u): the
        same clause, ✘ on .integ only.
      (Try a checkpoint on a copy of this file: tools/check-file <copy>.)
    */
// BEGIN SPEC
    fn step(&mut self, err: i32) -> (u: i32)
        requires
            old(self).wf(),
        ensures
            final(self).state() == next(old(self).kp, old(self).ki, old(self).state(), err),
            u == final(self).u_prev,
            final(self).kp == old(self).kp,
            final(self).ki == old(self).ki,
            final(self).wf(),
// END SPEC
    {
        proof { reveal(next); }
        let raw = q16_mul(self.kp, err) + self.integ;
        let lo = if self.u_prev - SLEW < -U_MAX { -U_MAX } else { self.u_prev - SLEW };
        let hi = if self.u_prev + SLEW > U_MAX { U_MAX } else { self.u_prev + SLEW };
        let u = if raw < lo as i64 { lo } else if raw > hi as i64 { hi } else { raw as i32 };
        let windup = (raw > u as i64 && err > 0) || (raw < u as i64 && err < 0);
        if !windup {
            let i = self.integ + q16_mul(self.ki, err);
            self.integ = if i < -I_MAX { -I_MAX } else if i > I_MAX { I_MAX } else { i };
        }
        self.u_prev = u;
        u
    }

    /* SKELETON · run
      1. An empty Vec, and one loop over the errors, for i in 0..errs.len(): step, then push.      W2
      2. Invariants:
           self.wf()                    step needs it, and keeps it                                W2
           self.kp == …, self.ki == …   the gains never change (two lines)                     R4, W2
           self.state() == …            where the controller is after i steps                       W2
           out.len() == …               where the next push lands                                   R6
           forall|k: int| 0 <= k < i ==> out[k] == …     the entries so far                        W2
           limits_ok(…, …)              the last postcondition, for the entries so far              R6
      3. One fact is still missing in the body: limits_ok also compares the new output with the one
         before it. step says which value u has (`next`), but `next` is opaque here, so nothing is
         known about how far u moved. State what you need as a property of `next` alone, prove it once
         above the spec, and use it at the right state.                                            R5
      4. After the loop, return out. Nothing more to add.
      Checkpoints.
      - Without step 3, or with its fact taken at the state after the step: "invariant not satisfied at
        end of loop body" on limits_ok, and no other error.
      - Without self.wf(): "precondition not satisfied" at the call of step (and where step 3's fact is
        used, if it has a requires), and "postcondition not satisfied" on final(self).wf().
      - Without self.kp == …: "invariant not satisfied at end of loop body" on the state invariant and
        on the entries invariant, and "postcondition not satisfied" on the kp clause. The same for ki.
      - Without the state invariant: "invariant not satisfied at end of loop body" on the entries
        invariant and on limits_ok, and "postcondition not satisfied" on the final(self).state() clause.
      (Try a checkpoint on a copy of this file: tools/check-file <copy>.)
    */
// BEGIN SPEC
    fn run(&mut self, errs: &Vec<i32>) -> (out: Vec<i32>)
        requires
            old(self).wf(),
        ensures
            out.len() == errs.len(),
            forall|k: int| 0 <= k < errs.len() ==> out[k] == state_at(*old(self), errs@, k + 1).u,
            final(self).state() == state_at(*old(self), errs@, errs.len() as int),
            final(self).kp == old(self).kp,
            final(self).ki == old(self).ki,
            final(self).wf(),
            limits_ok(old(self).u_prev, out@),
// END SPEC
    {
        let mut out: Vec<i32> = Vec::new();
        for i in 0..errs.len()
            invariant
                self.wf(),
                self.kp == old(self).kp,
                self.ki == old(self).ki,
                self.state() == state_at(*old(self), errs@, i as int),
                out.len() == i,
                forall|k: int| 0 <= k < i ==> out[k] == state_at(*old(self), errs@, k + 1).u,
                limits_ok(old(self).u_prev, out@),
        {
            proof { next_slew(self.kp, self.ki, self.state(), errs[i as int]); }
            let u = self.step(errs[i]);
            out.push(u);
        }
        out
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. step is a transcription of `next` into i64. What it needs beyond that is a bound on each product
    of a gain and an error (R1), and the body of `next` (R3). run is W2 with one push per step.
H2. Helper: requires the gain in 0 ..= 0x10_0000; the full product lies within ±2^51 and the rescaled
    one within ±2^35. In run, limits_ok needs that `next` moves the output by at most SLEW. That is
    true of the spec itself when the old output is within ±U_MAX: prove it in a proof fn that
    reveals `next` (R5), and call it in the loop before step, at self.state().
H3. Helper: assert(-0x8_0000_0000_0000 <= k * e <= 0x8_0000_0000_0000) by (nonlinear_arith)
                requires 0 <= k <= 0x10_0000;
    Lemma: requires -U_MAX <= s.u <= U_MAX, ensures -SLEW <= next(kp, ki, s, err).u - s.u <= SLEW.
    Loop: invariant self.wf(), self.kp == old(self).kp, self.ki == old(self).ki,
        self.state() == state_at(*old(self), errs@, i as int), out.len() == i,
        forall|k: int| 0 <= k < i ==> out[k] == state_at(*old(self), errs@, k + 1).u,
        limits_ok(old(self).u_prev, out@),
*/
