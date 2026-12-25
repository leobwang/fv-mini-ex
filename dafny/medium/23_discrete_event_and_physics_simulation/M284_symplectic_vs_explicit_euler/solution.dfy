// M284 | Semi-implicit Euler keeps a shadow energy; explicit Euler blows up | 15-20 min | induction on steps, conserved quantity, completing the square, exists witness, nonlinear arithmetic, physics simulation
// GOAL
//   A unit mass on a spring of integer stiffness k (the force at position x is -k*x) is simulated
//   with time step 1. A state PV(x, v) holds the position x and the velocity v, both integers.
//   Explicit Euler, Exp, moves with the OLD velocity: x' = x + v, v' = v - k*x. Semi-implicit
//   Euler, Sym, updates the velocity first and moves with the NEW one: v' = v - k*x, x' = x + v'.
//   (It is also called symplectic Euler; games and molecular dynamics use it.) SymN(k, s, n) and
//   ExpN(k, s, n) are the states after n steps from s. E(k, s) = k*x*x + v*v is twice the energy.
//   The true spring keeps E; neither integrator does. Pow(b, n) is b to the power n.
//   Prove four lemmas:
//     ShadowConserved   Sym keeps another quantity exactly, the "shadow energy"
//                       Q(k, s) = k*x*x - k*x*v + v*v.
//     Bounded           so for k = 1 the energy E never exceeds 2*Q(1, s), however many steps.
//     ExplicitGrows     every step of Exp multiplies E by 1 + k.
//     ExplicitBlowsUp   so for k >= 1, from any state but rest PV(0, 0), E exceeds every bound B.
//   ShadowConserved and ExplicitGrows carry {:induction false}: it turns off Dafny's automatic
//   induction, which would prove both with an empty body. You write the induction step yourself.
//
// GUIDE
//   Entries R1–R4, W1–W3: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The four lemmas below each have a SKELETON: the order in which those entries are used.

/* SKELETON · ShadowConserved
  1. Induction on the number of steps n. For n == 0 both sides are Q(k, s): nothing to write.    R1
  2. Under if n > 0, call the lemma itself for the rest of the run. SymN takes its first step at
     the front, so the rest of the run starts at the state after one step and has n - 1 steps.   R1
  3. That one step keeps Q is an identity between polynomials: nothing to write.                 R1
  Checkpoints. The empty body (the stub), and a call at s instead of the state after one step: one
  error, "a postcondition could not be proved on this return path". The call without the
  if n > 0: "value does not satisfy the subset constraints of 'nat'", at n - 1. The call with n
  instead of n - 1: "decreases clause might not decrease".
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
// Position and velocity of the unit mass.
datatype PV = PV(x: int, v: int)

// One step of semi-implicit Euler: the velocity first, then the position with the new velocity.
function Sym(k: int, s: PV): PV
{
  var v' := s.v - k * s.x;
  PV(s.x + v', v')
}

// One step of explicit Euler: both updates read the old state.
function Exp(k: int, s: PV): PV
{
  PV(s.x + s.v, s.v - k * s.x)
}

// n steps from s.
function SymN(k: int, s: PV, n: nat): PV
  decreases n
{
  if n == 0 then s else SymN(k, Sym(k, s), n - 1)
}

function ExpN(k: int, s: PV, n: nat): PV
  decreases n
{
  if n == 0 then s else ExpN(k, Exp(k, s), n - 1)
}

// Twice the energy of the spring, and the shadow energy.
ghost function E(k: int, s: PV): int { k * s.x * s.x + s.v * s.v }

ghost function Q(k: int, s: PV): int { k * s.x * s.x - k * s.x * s.v + s.v * s.v }

ghost function Pow(b: int, n: nat): int { if n == 0 then 1 else b * Pow(b, n - 1) }

lemma {:induction false} ShadowConserved(k: int, s: PV, n: nat)
  ensures Q(k, SymN(k, s, n)) == Q(k, s)
  decreases n
// END SPEC
{
  if n > 0 {
    ShadowConserved(k, Sym(k, s), n - 1);
  }
}

/* SKELETON · Bounded
  1. Name the final state, t := SymN(1, s, n). What a run of n steps keeps is known from the
     lemma above: call it for this run. It turns the bound into one about t alone.               W1
  2. What is left is E(1, t) <= 2 * Q(1, t). Expand the difference 2 * Q(1, t) - E(1, t) on
     paper: it is a perfect square. The verifier does not find that square by itself: name
     the number d under the square and assert d * d >= 0.                                    R2, W1
  Checkpoints. The empty body (the stub), step 2 without step 1, step 1 without step 2, and the
  square of another number (t.x + t.v): each time one error, "Verification out of resource
  (Bounded)", at the lemma's name. Only var t := SymN(1, s, n); and also step 1 followed by
  assert E(1, t) <= 2 * Q(1, t); instead of step 2: one error at the same place, "Verification of
  'Bounded' timed out after 30 seconds". For nonlinear arithmetic both are the usual way to say
  "a fact is missing": do not raise the limit.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
lemma Bounded(s: PV, n: nat)
  ensures E(1, SymN(1, s, n)) <= 2 * Q(1, s)
// END SPEC
{
  ShadowConserved(1, s, n);
  var t := SymN(1, s, n);
  // WHY: 2 * Q(1, t) - E(1, t) is d * d; the verifier does not find that square by itself.
  var d := t.x - t.v;
  assert d * d >= 0;
}

/* SKELETON · ExplicitGrows
  1. The same induction as in ShadowConserved, along ExpN.                                       R1
  2. One step multiplies E by 1 + k, the rest of the run by Pow(1 + k, n - 1), and Pow unfolds
     once: nothing to write.                                                                     W2
  Checkpoints (a body with these steps only, without the solution's extra lemmas for speed).
  The empty body (the stub), and the recursive call at Sym(k, s) instead of the
  state after one Exp step: one error, "a postcondition could not be proved on this return path".
  The call at s itself: "Verification out of resource (ExplicitGrows)".
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
lemma {:induction false} ExplicitGrows(k: int, s: PV, n: nat)
  ensures E(k, ExpN(k, s, n)) == Pow(1 + k, n) * E(k, s)
  decreases n
// END SPEC
{
  if n > 0 {
    ExplicitGrows(k, Exp(k, s), n - 1);
    // WHY: only for speed. The verifier can find both facts by itself, but products of several
    // unknowns can use up its resources: each lemma below proves one such fact alone.
    GrowsOnce(k, s);
    Regroup(1 + k, Pow(1 + k, n - 1), E(k, s));
  }
}

lemma Regroup(a: int, b: int, c: int)
  ensures b * (a * c) == (a * b) * c
{
}

lemma GrowsOnce(k: int, s: PV)
  ensures E(k, Exp(k, s)) == (1 + k) * E(k, s)
{
}

/* SKELETON · ExplicitBlowsUp
  1. How large is Pow(b, n) for b >= 2? You need a simple lower bound that grows with n. Write it
     as a lemma of your own, outside the spec regions. Dafny proves it by automatic induction:
     an empty body is enough.                                                                    R3
  2. In the body, name the number of steps n, computed from B. n must be a nat, and B may be
     negative.                                                                                   R3
  3. Call ExplicitGrows for these n steps, and your lemma for the factor.                        W3
  4. The product is at least its first factor only if the second one, the start energy E(k, s),
     is at least 1. State that: s is not the rest state and k >= 1.                              R4
  Checkpoints (a body with these steps only; the solution's extra lemmas for speed change some
  of them). The empty body (the stub), step 2 alone, and all steps but the ExplicitGrows call:
  one error, "a postcondition could not be proved on this return path". All steps but the call of
  your lemma, or all but step 4: "Verification out of resource (ExplicitBlowsUp)", or a time-out
  after 30 seconds. All steps, with step 2 written as var n: nat := B; "value
  does not satisfy the subset constraints of 'nat'".
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
lemma ExplicitBlowsUp(k: int, s: PV, B: int)
  requires k >= 1 && s != PV(0, 0)
  ensures exists n: nat :: E(k, ExpN(k, s, n)) > B
// END SPEC
{
  var n: nat := if B < 0 then 0 else B;
  ExplicitGrows(k, s, n);
  PowBig(1 + k, n);
  StartEnergy(k, s);
  // WHY: only for speed: the product, as a fact about three numbers.
  AtLeastFirst(Pow(1 + k, n), E(k, s));
}

lemma StartEnergy(k: int, s: PV)
  requires k >= 1 && s != PV(0, 0)
  ensures E(k, s) >= 1
{
}

lemma AtLeastFirst(p: int, e: int)
  requires p >= 0 && e >= 1
  ensures p * e >= p
{
}

lemma PowBig(b: int, n: nat)
  requires b >= 2
  ensures Pow(b, n) > n
{
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Two of the lemmas are inductions on n whose recursive call follows the run (R1). The other two
    use them: Bounded adds an inequality about one state (R2, W1), ExplicitBlowsUp a choice of n
    (R3, W3).
H2. The rest of a run starts at Sym(k, s), or at Exp(k, s). For Bounded, expand
    2*(x*x - x*v + v*v) - (x*x + v*v) and recognize the square. For ExplicitBlowsUp, b >= 2 gives
    Pow(b, n) > n, so n = B steps are enough when B >= 0; and E(k, s) >= 1 (R4).
H3. ShadowConserved: if n > 0 { ShadowConserved(k, Sym(k, s), n - 1); }
    Bounded: ShadowConserved(1, s, n); then, for the final state t, var d := t.x - t.v; and
    assert d * d >= 0;
    ExplicitGrows: if n > 0 { ExplicitGrows(k, Exp(k, s), n - 1); }
    ExplicitBlowsUp: lemma PowBig(b: int, n: nat) requires b >= 2 ensures Pow(b, n) > n
    var n: nat := if B < 0 then 0 else B; then the two lemma calls at n and R4's assert for
    E(k, s).
*/
