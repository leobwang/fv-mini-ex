// M270 | Interval reachability for a 2-D integer linear plant | 12-18 min | lemma call, nonlinear arithmetic, out of resource, {:induction false}, induction on a fold, forall statement, interval arithmetic, reachability, robotics
// GOAL
//   A supervisor over-approximates every state a robot's plant can reach. Time is discrete: once
//   per tick the plant, in state St(x1, x2) (two integers), takes an integer input u and moves
//   to StepX(P, x, u) = M x + b u. The plant P = Plant(m11, m12, m21, m22, b1, b2, U) holds the
//   integer matrix M = [[m11, m12], [m21, m22]], the input vector b = (b1, b2) and the input
//   interval U that every input lies in. I(lo, hi) is the closed integer interval lo .. hi, and
//   In(x, a) says x lies in a. Add(a, a') is the interval sum; Scale(c, a) is the smallest
//   interval that contains c * x for every x in a (its ends are c times the ends of a, swapped
//   when c < 0; it can hold integers that are no c * x, so ScaleSound proves containment only).
//   A Box(i1, i2) holds one interval per coordinate, and InBox(x, B) says each coordinate lies in
//   its interval. StepB(P, B) is the box image of B
//   under one step, Tube(P, B0, n) applies StepB n times to the start box B0, and
//   Traj(P, x0, us, n) is the state after the first n inputs of us, starting from x0. Prove
//   StepSound (one step from a state in B lands in StepB(P, B)), ReachSound (the state after n
//   inputs lies in Tube(P, B0, n)) and TubeSafe (if every box of the tube keeps x1 at most xmax,
//   so does every state of the run). Soundness only: the boxes may be far larger than the true
//   reachable set. ScaleSound is given (the verifier proves it as it stands). ReachSound carries
//   {:induction false}, which turns off Dafny's automatic induction, so you write the recursive
//   call yourself.
//
// GUIDE
//   Entries R1–R3, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemmas below have SKELETONs: the order in which those entries are used.

// BEGIN SPEC
// A closed integer interval: the integers lo .. hi.
datatype I = I(lo: int, hi: int)

predicate In(x: int, a: I) { a.lo <= x <= a.hi }

// Interval sum: x in a and y in b give x + y in Add(a, b).
function Add(a: I, b: I): I { I(a.lo + b.lo, a.hi + b.hi) }

// The smallest interval containing c * x for every x in a, split on the sign of c.
function Scale(c: int, a: I): I
{
  if c >= 0 then I(c * a.lo, c * a.hi) else I(c * a.hi, c * a.lo)
}

// Given: one product. The verifier proves it as it stands.
lemma ScaleSound(c: int, x: int, a: I)
  requires In(x, a)
  ensures In(c * x, Scale(c, a))
{
}

// A plant state, and a box: one interval per coordinate.
datatype St = St(x1: int, x2: int)
datatype Box = Box(i1: I, i2: I)

predicate InBox(x: St, B: Box) { In(x.x1, B.i1) && In(x.x2, B.i2) }

// x' = M x + b u with M = [[m11, m12], [m21, m22]], b = (b1, b2), every input u in U.
datatype Plant = Plant(m11: int, m12: int, m21: int, m22: int, b1: int, b2: int, U: I)

// One tick of the plant.
function StepX(P: Plant, x: St, u: int): St
{
  St(P.m11 * x.x1 + P.m12 * x.x2 + P.b1 * u,
     P.m21 * x.x1 + P.m22 * x.x2 + P.b2 * u)
}

// One tick of the plant on boxes: the same formula in interval arithmetic.
function StepB(P: Plant, B: Box): Box
{
  Box(Add(Add(Scale(P.m11, B.i1), Scale(P.m12, B.i2)), Scale(P.b1, P.U)),
      Add(Add(Scale(P.m21, B.i1), Scale(P.m22, B.i2)), Scale(P.b2, P.U)))
}

// The reach tube: StepB applied n times to the start box B0.
function Tube(P: Plant, B0: Box, n: nat): Box
{
  if n == 0 then B0 else StepB(P, Tube(P, B0, n - 1))
}

// The run: the state after the first n inputs of us, starting from x0.
function Traj(P: Plant, x0: St, us: seq<int>, n: nat): St
  requires n <= |us|
{
  if n == 0 then x0 else StepX(P, Traj(P, x0, us, n - 1), us[n - 1])
}
// END SPEC

/* SKELETON · StepSound
  One tick is six products c * v: each matrix entry times a coordinate, and each entry of b
  times the input. ScaleSound bounds one product, and the verifier proves that one alone; all
  six at once (each Scale a sign split, inside sums) is more than it can do by itself.
  1. Call ScaleSound once per product, each with its coefficient, its value and the interval
     the value lies in: m11 with x.x1 in B.i1, m12 with x.x2 in B.i2, b1 with u in P.U; then
     the same three for the second row (m21, m22, b2).                                        R1
  2. Nothing more: Add is linear, and the verifier adds up the six bounds by itself.           R1
  Checkpoints. The stub's empty body: "Verification out of resource". Without the first call
  (m11), the third (b1) or the sixth (b2): the same. Without the second (m12), the fourth (m21)
  or the fifth (m22) the lemma still verifies: the verifier happens to find that product's sign
  split on its own. That is luck in its search, not a property of the proof: several calls
  missing can run out again, and adding a call to a smaller passing set can break it (it is not
  monotone). One call per product is the proof that does not depend on that luck. A call with
  the wrong interval, ScaleSound(P.m11, x.x1, B.i2): "a precondition for this call could not be
  proved" twice on that call (related locations: `requires In(x, a)` and the two halves of In).
  Try a checkpoint on a copy of this file: tools/check-file <copy>.
*/

// BEGIN SPEC
lemma StepSound(P: Plant, x: St, B: Box, u: int)
  requires InBox(x, B) && In(u, P.U)
  ensures InBox(StepX(P, x, u), StepB(P, B))
// END SPEC
{
  // WHY: each call alone is easy; without them the six sign splits run out of resources.
  ScaleSound(P.m11, x.x1, B.i1);
  ScaleSound(P.m12, x.x2, B.i2);
  ScaleSound(P.b1, u, P.U);
  ScaleSound(P.m21, x.x1, B.i1);
  ScaleSound(P.m22, x.x2, B.i2);
  ScaleSound(P.b2, u, P.U);
}

/* SKELETON · ReachSound
  Induction on n, along the definitions of Traj and Tube: both take n - 1 ticks, then one more.
  1. if n > 0 { … }. For n = 0 nothing is needed: Traj and Tube are x0 and B0.                R2
  2. Inside, the recursive call at n - 1: the induction hypothesis, "the state after n - 1
     inputs lies in Tube(P, B0, n - 1)".                                                  R2, W1
  3. Then one call of StepSound for the last tick, with that state, that box and the input
     us[n - 1]. Its requires are step 2's ensures and the input requires at k = n - 1.     R1, W1
  Checkpoints. The stub's empty body: "a postcondition could not be proved on this return
  path". Without step 2: "a precondition for this call could not be proved" on the StepSound
  call, three times, one per interval bound of InBox that it reports (related locations: x1's
  lower and upper bound and x2's lower bound, the halves of In). Without step 3:
  "Verification out of resource". Without the `if` around steps 2 and 3: "value does not
  satisfy the subset constraints of 'nat'" at the n - 1 of the recursive call (n may be 0).
  Try a checkpoint on a copy of this file: tools/check-file <copy>.
*/

// BEGIN SPEC
lemma {:induction false} ReachSound(P: Plant, x0: St, B0: Box, us: seq<int>, n: nat)
  requires InBox(x0, B0)
  requires forall k :: 0 <= k < |us| ==> In(us[k], P.U)
  requires n <= |us|
  ensures InBox(Traj(P, x0, us, n), Tube(P, B0, n))
// END SPEC
{
  if n > 0 {
    ReachSound(P, x0, B0, us, n - 1);
    StepSound(P, Traj(P, x0, us, n - 1), Tube(P, B0, n - 1), us[n - 1]);
  }
}

/* SKELETON · TubeSafe
  1. A forall statement over 0 <= n <= |us| whose ensures is the postcondition's body,
     Traj(P, x0, us, n).x1 <= xmax.                                                            R3
  2. In its body, one call of ReachSound at that n. The state then lies in the tube's box, so
     its x1 is at most that box's i1.hi, which the third requires bounds by xmax: the verifier
     chains these by itself.                                                                   R3
  Checkpoints. The stub's empty body: "a postcondition could not be proved on this return
  path". The forall statement with an empty body: "possible violation of postcondition of
  forall statement". One call ReachSound(P, x0, B0, us, |us|) in place of the forall
  statement: the same error as the empty body (it covers n = |us| only).
  Try a checkpoint on a copy of this file: tools/check-file <copy>.
*/

// BEGIN SPEC
lemma TubeSafe(P: Plant, x0: St, B0: Box, us: seq<int>, xmax: int)
  requires InBox(x0, B0)
  requires forall k :: 0 <= k < |us| ==> In(us[k], P.U)
  requires forall n :: 0 <= n <= |us| ==> Tube(P, B0, n).i1.hi <= xmax
  ensures forall n :: 0 <= n <= |us| ==> Traj(P, x0, us, n).x1 <= xmax
// END SPEC
{
  forall n | 0 <= n <= |us|
    ensures Traj(P, x0, us, n).x1 <= xmax
  {
    ReachSound(P, x0, B0, us, n);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Three lemmas, three entries: StepSound is lemma calls only (R1), ReachSound is W1's shape
    (a recursive call, then the one-tick lemma: R2, W1), and TubeSafe is a forall statement
    around ReachSound (R3).
H2. StepSound: one ScaleSound call per product of StepX, six in all, each naming the interval
    its value lies in. ReachSound: inside `if n > 0`, first ReachSound at n - 1, then StepSound
    at Traj(P, x0, us, n - 1), Tube(P, B0, n - 1) and us[n - 1].
H3. StepSound starts
      ScaleSound(P.m11, x.x1, B.i1); ScaleSound(P.m12, x.x2, B.i2); ScaleSound(P.b1, u, P.U);
    and repeats this with m21, m22, b2. TubeSafe:
      forall n | 0 <= n <= |us| ensures Traj(P, x0, us, n).x1 <= xmax
      { ReachSound(P, x0, B0, us, n); }
*/
