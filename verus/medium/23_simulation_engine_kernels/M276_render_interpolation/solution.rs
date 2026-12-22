// M276 | Render interpolation between two physics states | 10-15 min | game loop, Q16.16 fixed point, i64 widening, product bounds by sign (nonlinear_arith), signed >> as floor division (bit_vector), narrowing cast
// GOAL
//   A game advances its physics in equal steps of DT nanoseconds (ns; DT is 1/60 s, rounded), but
//   draws frames at an uneven rate. The Clock below is the one of a fixed-timestep loop: acc is the
//   real time that has passed but is not simulated yet, and wf() ("well formed") includes that it is
//   less than one step. That line, acc < DT, is all you need of wf(): MAX_FRAME, clamped, steps and the
//   ghost (proof-only) field consumed belong to the function that advances the clock.
//   A frame is therefore drawn between two physics steps. Drawing the last state as it is looks jerky,
//   so the renderer keeps the last two states and draws a point between them, at the fraction acc / DT
//   of the way from the older one to the newer one. The picture is then smooth, and always exactly one
//   step late.
//   Numbers are Q16.16 fixed point: the integer n stands for n / 0x1_0000, so 0x1_0000 (2^16) is 1.
//   `/` in spec code rounds down: -1 / 4 == -1. Implement two functions, without any overflow:
//     alpha   the fraction al = acc / DT as a Q16.16 number, rounded down. It is always below 1.
//     lerp    "linear interpolation" of one coordinate: a is the older value, b the newer one, and
//             the result is a + (b - a) * al, rounded down. It must also lie between a and b, so the
//             drawn object never leaves the segment. a and b may be any two i32 values.
//   Example: acc = 4_166_667 ns is a quarter of a step: al = 0x4000 (0.25). From a = 0x1_0000 (1 m)
//   to b = 0x3_0000 (3 m), lerp gives 0x1_8000 (1.5 m). Rounding: from a = 0 to b = -1 it gives -1.
//
// GUIDE
//   Entries R1–R6 and a worked combination W1, each an experiment (toggle its step, see the error it
//   fixes; R3 has only a probe, a line to uncomment).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
const DT: u64 = 16_666_667;            // ns per physics step
const MAX_FRAME: u64 = 250_000_000;    // the most ns one frame may count for

struct Clock {
    acc: u64,               // ns not simulated yet
    steps: u64,             // physics steps run so far
    consumed: Ghost<int>,   // ns taken in so far, after clamping
}

// The part of a frame's duration that counts.
spec fn clamped(frame_ns: u64) -> int {
    if frame_ns <= MAX_FRAME { frame_ns as int } else { MAX_FRAME as int }
}

impl Clock {
    spec fn wf(&self) -> bool {
        &&& self.acc < DT
        &&& self.steps < 0x100_0000_0000    // 2^40
        &&& self.consumed@ == self.steps * DT + self.acc
    }
}
// END SPEC

impl Clock {
    /* SKELETON · alpha
      1. Scale acc by 0x1_0000 first, then divide by DT. The other order loses the fraction.    R1
         The product fits in the u64: wf() bounds acc.                                          R1
      2. Only now go down to u32. The quotient is below 0x1_0000, so the cast keeps it.         R2
      No assert is needed.
      Checkpoints.
      - With the division first, or with the cast to u32 before the division: "postcondition not
        satisfied" on the first clause (al == …).
      - With acc cast to u32 before the multiplication: "possible arithmetic underflow/overflow" on the
        multiplication.
      Try them on a copy of this file: `tools/check-file <copy>`.
    */
// BEGIN SPEC
    fn alpha(&self) -> (al: u32)
        requires
            self.wf(),
        ensures
            al == (self.acc * 0x1_0000) / DT as int,
            al < 0x1_0000,
// END SPEC
    {
        (self.acc * 0x1_0000 / DT) as u32
    }
}

/* SKELETON · lerp
  1. The difference d = b - a, in i64: it may need 33 bits.                                     R3
  2. The product d * al must fit in an i64, and the result must stay between a and b. Both follow
     from bounds on the product, which the verifier does not find by itself: it lies between 0 and
     d * 0x1_0000. State that before you compute the product.                                   R4
     Which of the two ends is the smaller one depends on the sign of d.                         R5
  3. Divide the product by 0x1_0000, rounding down: shift, and tell the verifier what the shift
     means.                                                                                     R6
  4. Add a, still in i64, and only then go back to i32.                                     R2, W1
  Nothing more: the bounds of step 2 also show that the cast keeps the value and that the result lies
  between a and b.
  Checkpoints.
  - With the difference computed in i32: "possible arithmetic underflow/overflow" on b - a.
  - Without step 2, or with it for one sign of d only: "possible arithmetic underflow/overflow" on the
    product, and "postcondition not satisfied" on the first clause (r == …).
  - With the `d >= 0` assert of step 2 alone, outside any `if`: only "requires not satisfied", on d >= 0.
  - Without the shift fact of step 3: "possible arithmetic underflow/overflow" on the addition of a, and
    "postcondition not satisfied" on the first clause.
  - With `/ 0x1_0000` in place of the shift: only "postcondition not satisfied" on the first clause.
  - With the cast of step 4 on the shifted product, before a is added: "possible arithmetic
    underflow/overflow" on the addition, and "postcondition not satisfied" on the first clause.
  - With b in place of a in step 4: "postcondition not satisfied" on both clauses.
  Try them on a copy of this file: `tools/check-file <copy>`.
*/
// BEGIN SPEC
fn lerp(a: i32, b: i32, al: u32) -> (r: i32)
    requires
        al <= 0x1_0000,
    ensures
        r == a + ((b - a) * al) / 0x1_0000,
        a <= r <= b || b <= r <= a,
// END SPEC
{
    let d = b as i64 - a as i64;
    if d >= 0 {
        assert(0 <= d * al <= d * 0x1_0000) by (nonlinear_arith) requires al <= 0x1_0000, d >= 0;
    } else {
        // WHY: a negative factor turns the inequalities around.
        assert(d * 0x1_0000 <= d * al <= 0) by (nonlinear_arith) requires al <= 0x1_0000, d < 0;
    }
    let p = d * al as i64;
    assert((p >> 16) == p / 0x1_0000) by (bit_vector);
    (a as i64 + (p >> 16)) as i32
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. alpha is one line: multiply, divide, cast (R1, R2). For lerp, take b = a + 100 and al = 0x8000 by
    hand, then b = a - 100. Between which two numbers does (b - a) * al lie in each case?
H2. lerp works in i64: the difference d (R3), the product, the shift by 16 (R6), then + a, then the
    cast (R2). Before the product, write `if d >= 0 { … } else { … }` with one nonlinear_arith assert in
    each branch (R4, R5): the product lies between 0 and d * 0x1_0000, and for d < 0 the ends swap.
H3. let d = b as i64 - a as i64;
    in the branch d < 0:
        assert(d * 0x1_0000 <= d * al <= 0) by (nonlinear_arith) requires al <= 0x1_0000, d < 0;
    after `let p = d * al as i64;`:
        assert((p >> 16) == p / 0x1_0000) by (bit_vector);
*/
