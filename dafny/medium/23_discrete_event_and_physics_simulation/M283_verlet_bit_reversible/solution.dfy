// M283 | Integer position Verlet is bit-exactly time-reversible | 12-18 min | commuting lemma, induction on the number of steps, function-typed parameter, exists witness, integer division, Verlet integration [R65]
// GOAL
//   A physics engine moves a particle on a line in fixed time steps. Position Verlet is a step
//   rule that stores no velocity: the state S(prev, cur) holds the last two positions, and
//   cur - prev plays the part of the velocity. Fwd(f, s) is one step. It computes
//   next = 2 * cur - prev + f(cur), where the force field f gives the push at a position, and
//   keeps the two newest positions. All numbers are integers, read as fixed point (an int counts
//   tiny units of length), and Fwd only adds, subtracts and doubles, so it never rounds. f is any
//   function from int to int.
//   Run(f, s, n) is the state after n steps. Flip(s) swaps the two positions, which reverses the
//   velocity.
//   Reversible: run n steps, flip, run n more steps with the same f. You are back at the start,
//   flipped, exactly: not one bit is lost, for every f, every start and every n. This is why an
//   integer engine can rewind without storing its past.
//   DampNotReversible: integer drag destroys this, because it rounds. The state PV(x, v) holds a
//   position and a velocity. Damp(p) is one step: a quarter of the velocity is taken away,
//   v' = v - v / 4 (Dafny's / rounds down when the divisor is positive), and x moves by v'.
//   Prove that two different states have the same successor. So no function can undo the step: it
//   cannot know which of the two to return.
//
// GUIDE
//   Entries R1–R4, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The two lemmas below each have a SKELETON: the order in which those entries are used.

// BEGIN SPEC
// The last two positions of the particle.
datatype S = S(prev: int, cur: int)

// One step of position Verlet in the force field f.
function Fwd(f: int -> int, s: S): S { S(s.cur, 2 * s.cur - s.prev + f(s.cur)) }

// Swap the two positions: back at the previous one, moving the other way.
function Flip(s: S): S { S(s.cur, s.prev) }

// n steps. The recursion peels off the LAST step.
function Run(f: int -> int, s: S, n: nat): S
{
  if n == 0 then s else Fwd(f, Run(f, s, n - 1))
}

// A position and a velocity.
datatype PV = PV(x: int, v: int)

// One step with integer drag: v loses a quarter, then x moves by the new velocity.
function Damp(p: PV): PV
{
  var v' := p.v - p.v / 4;
  PV(p.x + v', v')
}
// END SPEC

/* SKELETON · Reversible
  1. One step first. Flip the state after a step, take one more step, and you have the flipped
     state from before: the two calls of f see the same position and cancel. The verifier finds
     this by itself, for any f: nothing to write.                                              R1
  2. Now n steps, by induction on n. Take n > 0 and let r be the state after n - 1 steps. The way
     back starts with the step that undoes the last step out, and that leads to Flip(r). The
     induction hypothesis speaks about the n - 1 steps that follow.                            W1
  3. The gap: Run is defined by its LAST step, and step 2 needs the FIRST step of the way back.
     State the missing fact as a lemma of your own, outside the spec regions (after Reversible's
     body, say): a run of n steps that starts one step later is a run of how many steps from the
     start? Its proof is an induction on n that Dafny does by itself: leave the body empty.    R2
  4. In Reversible, under if n > 0, call your lemma at the state where the way back starts, for
     the n - 1 steps that follow the first one.                                            R3, W1
  5. Then the induction hypothesis: call Reversible itself.                                    W1
  Checkpoints. Each of these gives one error. The empty body (the stub), step 5 without step 4,
  step 4 without step 5, and your lemma called at s (the start of the way out) in step 4: "a
  postcondition could not be proved on this return path". No if around the calls: "value does
  not satisfy the subset constraints of 'nat'", at n - 1.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
lemma Reversible(f: int -> int, s: S, n: nat)
  ensures Run(f, Flip(Run(f, s, n)), n) == Flip(s)
// END SPEC
{
  if n > 0 {
    // WHY: Run peels off its last step; the way back must cancel its first one.
    RunFront(f, Flip(Run(f, s, n)), n - 1);
    Reversible(f, s, n - 1);
  }
}

// One step, then n steps, is n + 1 steps.
lemma RunFront(f: int -> int, s: S, n: nat)
  ensures Run(f, Fwd(f, s), n) == Run(f, s, n + 1)
{
}

/* SKELETON · DampNotReversible
  1. Find two states by hand. The two new velocities must agree, so look at v - v / 4 for
     v = 0, 1, 2, 3, ...: which value comes twice? Then choose the positions.                  R4
  2. Assert that the two states have the same successor. The exists follows; that the states
     are different needs nothing written.                                                      R4
  Checkpoints. Each of these gives one error. The empty body (the stub), and naming the two
  states without the assert: "a postcondition could not be proved on this return path". The
  assert at velocities 4 and 5, whose successors differ: "assertion might not hold".
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
lemma DampNotReversible()
  ensures exists a: PV, b: PV :: a != b && Damp(a) == Damp(b)
// END SPEC
{
  assert Damp(PV(0, 3)) == Damp(PV(0, 4));
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Reversible: write the 2 * n steps on paper for n = 2. Which two steps in the middle cancel
    (R1)? What is left around them? The verifier can peel a run only at its last step, and the
    one you want to cancel is the first step of the way back (R2). DampNotReversible: taking a
    quarter away and rounding down squeezes two velocities into one (R4).
H2. Reversible: prove that a run that starts from Fwd(f, s) is a run from s with one more step.
    Call that lemma at the flipped end state with n - 1 (R3), then call Reversible at n - 1, as
    W1 does for a sequence reversed twice. DampNotReversible: the same position, and two
    neighbouring small positive velocities, around the first multiple of 4 (R4).
H3. lemma RunFront(f: int -> int, s: S, n: nat)
      ensures Run(f, Fwd(f, s), n) == Run(f, s, n + 1)
    has an empty body. In Reversible, under if n > 0, call it at the state Flip(Run(f, s, n)) and
    n - 1; the induction hypothesis is about the same f and s.
    DampNotReversible: one assert, Damp(…) == Damp(…), at PV(0, 3) and PV(0, 4).
*/
