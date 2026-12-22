// M269 | Simplex monitor: recoverable set by braking | 20 min | recursive function, decreases, automatic induction, generalised induction statement, forall statement, quantifier instances, iff lemma, induction on a sequence prefix, {:induction false}, simplex architecture, runtime assurance, robotics [R68]
// GOAL
//   A simplex monitor (runtime assurance) lets an untrusted agent drive a 1-D vehicle toward a
//   wall at position wall, in discrete time. A state Car(x, v) is a position x (cells) and a
//   speed v >= 0 (cells per tick). Step(s, a) is one tick under acceleration a, with
//   -A <= a <= A and A = 2: the car moves by v, then its speed becomes v + a, but never below 0.
//   The trusted safety controller brakes fully, Brake() = -A, and Iter(s, n) is the state after
//   n ticks of braking from s. The recoverable set is BrakeSafe(s, wall): braking from s keeps
//   x <= wall at every tick n, forever. It quantifies over all n, so it is ghost (specs and
//   lemmas only). (1) Write Ok(s, wall), a compiled test that decides BrakeSafe exactly, and
//   prove OkIff. (2) Monitor(s, a, wall) passes the agent's proposal a when Ok holds after it,
//   and brakes otherwise. Prove MonitorSafe: from a recoverable state the monitored step stays
//   recoverable, and the monitor interferes minimally (it passes a whenever the state after a
//   is recoverable). (3) Run(s, props, wall) is the closed loop: the agent proposes props[0],
//   props[1], … and each proposal goes through the monitor. Prove NeverPasses: from a
//   recoverable start, every run stays recoverable and never passes the wall. NeverPasses
//   carries {:induction false}, which turns off Dafny's automatic induction on it, so its proof
//   makes its own recursive call; helper lemmas you write keep automatic induction.
//
// GUIDE
//   Entries R1–R6 and W1–W2: one per construct, each an experiment (toggle its step, see the
//   error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each function and lemma below with a hole has a SKELETON: the order in which those entries
//   are used.

/* SKELETON · Ok
  The finite test for an infinite-horizon property. Braking never moves the car backwards,
  and once v is 0 it stays put, so the farthest point of the whole braking run is where the
  car stops. Ok asks whether that point is at most wall.
  1. Outside the spec regions, a compiled recursive function of the speed: the distance the
     car still covers while braking from speed v. At speed 0 or 1 that is v (one last move);
     otherwise one tick's move v, plus the same distance from speed v - 2. Split the cases in
     the function's own branches (if v <= 1 then … else …), so v - 2 is a nat where it is
     used. It decreases v by itself; no decreases clause is needed. Test it in a scratch
     lemma with asserts on literals (5 gives 9): the verifier computes it to the end while
     each recursive call's argument is plain arithmetic on v.                                R1
  2. Ok compares s.x plus that distance with wall. Ok is compiled: it may call your function
     (and Step or Iter), not the ghost BrakeSafe.
  Checkpoints. Ok written as BrakeSafe(s, wall): rejected before verification, "a call to a
  ghost predicate is allowed only in specification contexts". The distance with the base
  case v == 0 only (if v == 0 then 0 else v + StopDist(v - 2), StopDist your function):
  "value does not satisfy the subset constraints of 'nat'" at v - 2 (and the attainment
  helper of the next SKELETON fails too).
  The one-tick test s.x + s.v <= wall in place of the distance: OkIff can no longer be proved;
  with the helpers of the next SKELETON the error is "possible violation of postcondition of
  forall statement" at its forall statement.
  Try a checkpoint on a copy of this file: tools/check-file <copy>.
*/

// BEGIN SPEC
// The largest braking and accelerating rate (cells per tick per tick).
const A: int := 2

// The vehicle: position x (cells) and speed v (cells per tick).
datatype Car = Car(x: int, v: nat)

// One tick under acceleration a: move by the speed, then change the speed (never below 0).
function Step(s: Car, a: int): Car
  requires -A <= a <= A
{
  Car(s.x + s.v, if s.v + a < 0 then 0 else s.v + a)
}

// The safety controller: full braking.
function Brake(): int
{
  -A
}

// The state after n ticks of full braking from s.
function Iter(s: Car, n: nat): Car
  decreases n
{
  if n == 0 then s else Iter(Step(s, Brake()), n - 1)
}

// The recoverable set: braking from s never carries the car past the wall.
ghost predicate BrakeSafe(s: Car, wall: int)
{
  forall n: nat :: Iter(s, n).x <= wall
}

// The compiled recoverability test.
function Ok(s: Car, wall: int): bool
{
// END SPEC
  s.x + StopDist(s.v) <= wall
}

// The distance the car still covers while braking from speed v.
function StopDist(v: nat): nat
{
  if v <= 1 then v else v + StopDist(v - 2)
}

/* SKELETON · OkIff
  Two helper lemmas about your stopping distance StopDist (outside the spec regions), then
  one `if` per direction of the iff, as in W1. Each helper unfolds one braking tick: Iter(s, n) is
  Iter(Step(s, Brake()), n - 1). With decreases n and no attribute, automatic induction proves
  each one with an empty body.
  1. Upper bound: for every n, Iter(s, n).x <= s.x + StopDist(s.v).                     R1, R2
  2. Attainment: once the car has stopped, it is exactly at s.x + StopDist(s.v). The car has
     surely stopped after s.v ticks; state it for every n >= s.v, not only n == s.v, or the
     induction hypothesis does not fit (the speed drops by 2 per tick, n by 1).          R2, R3
  3. Ok ==> BrakeSafe: a forall statement over n: nat, with the upper-bound lemma at n.  R4, W1
  4. BrakeSafe ==> Ok: the attainment lemma at n = s.v. Calling it puts Iter(s, s.v) into
     the proof, so BrakeSafe(s, wall) is instantiated there and gives the test.           R5, W1
  Checkpoints, with the helpers stated as in HINTS H3. A helper without decreases n: "a
  postcondition could not be proved on this return path" on that helper's ensures. The
  attainment lemma for n == s.v only: the same error on its ensures. In OkIff, without the
  forall statement, or without the attainment call: one error, "a postcondition could not be
  proved on this return path" on the ensures Ok(s, wall) <==> BrakeSafe(s, wall).
*/

// Braking from s never goes beyond the stopping point.
lemma Upper(s: Car, n: nat)
  ensures Iter(s, n).x <= s.x + StopDist(s.v)
  decreases n  // WHY: Step(s, Brake()) is not smaller than s; n is what shrinks.
{
}

// After n >= s.v ticks the car has stopped exactly at the stopping point.
lemma Reach(s: Car, n: nat)
  requires n >= s.v  // WHY: n == s.v alone does not survive one tick (v drops by 2, n by 1).
  ensures Iter(s, n).x == s.x + StopDist(s.v)
  decreases n
{
}

// BEGIN SPEC
lemma OkIff(s: Car, wall: int)
  ensures Ok(s, wall) <==> BrakeSafe(s, wall)
{
// END SPEC
  if Ok(s, wall) {
    forall n: nat ensures Iter(s, n).x <= wall { Upper(s, n); }
  }
  if BrakeSafe(s, wall) {
    Reach(s, s.v);
  }
}

/* SKELETON · MonitorSafe
  1. Call OkIff at the state after the proposal, Step(s, a). It turns Monitor's test into
     BrakeSafe(Step(s, a), wall): that gives the minimal-interference ensures, and the first
     ensures when the proposal passes.
  2. When the monitor brakes (not Ok(Step(s, a), wall)), BrakeSafe(Step(s, Brake()), wall) is
     needed from BrakeSafe(s, wall). It is the same braking run, one tick later: a forall
     statement over n: nat whose body asserts the instance of BrakeSafe(s, wall) at n + 1.
                                                                                          R4, R5
  Checkpoints. Without the OkIff call: two errors, "a postcondition could not be proved on
  this return path", one for each ensures. Without the forall statement: one such error, on
  the first ensures, with a related location in BrakeSafe's body. With the forall statement
  but no assert in its body: "possible violation of postcondition of forall statement".
*/

// BEGIN SPEC
// The simplex monitor: pass the proposal a if the state after it is recoverable, else brake.
function Monitor(s: Car, a: int, wall: int): int
  requires -A <= a <= A
{
  if Ok(Step(s, a), wall) then a else Brake()
}

lemma MonitorSafe(s: Car, a: int, wall: int)
  requires BrakeSafe(s, wall) && -A <= a <= A
  ensures BrakeSafe(Step(s, Monitor(s, a, wall)), wall)
  ensures BrakeSafe(Step(s, a), wall) ==> Monitor(s, a, wall) == a
{
// END SPEC
  OkIff(Step(s, a), wall);
  if !Ok(Step(s, a), wall) {
    forall n: nat ensures Iter(Step(s, Brake()), n).x <= wall {
      assert Iter(s, n + 1).x <= wall;
    }
  }
}

/* SKELETON · NeverPasses
  1. When props is nonempty: the recursive call on the prefix props[..|props| - 1], the
     induction hypothesis for the state before the last proposal.                         R6, W2
  2. Name that state, r := Run(s, props[..|props| - 1], wall), and call MonitorSafe at r with
     the last proposal: Run's last tick is exactly the monitored step from r.              W2
  3. After the `if`, the second ensures: the instance of BrakeSafe at n = 0 (Iter(…, 0) is
     the state itself). Assert it.                                                        R5, W1
  Checkpoints. Without the recursive call: "a precondition for this call could not be proved"
  at the MonitorSafe call (its requires BrakeSafe). Without the MonitorSafe call: "a
  postcondition could not be proved on this return path" on the BrakeSafe ensures, and
  "assertion might not hold" at the step-3 assert. Without the step-3 assert: "a
  postcondition could not be proved on this return path" on the ensures … .x <= wall.
*/

// BEGIN SPEC
// The closed loop: each proposal of props, in order, goes through the monitor.
function Run(s: Car, props: seq<int>, wall: int): Car
  requires forall i :: 0 <= i < |props| ==> -A <= props[i] <= A
{
  if |props| == 0 then s
  else
    var r := Run(s, props[..|props| - 1], wall);
    Step(r, Monitor(r, props[|props| - 1], wall))
}

lemma {:induction false} NeverPasses(s: Car, props: seq<int>, wall: int)
  requires BrakeSafe(s, wall)
  requires forall i :: 0 <= i < |props| ==> -A <= props[i] <= A
  ensures BrakeSafe(Run(s, props, wall), wall)
  ensures Run(s, props, wall).x <= wall
{
// END SPEC
  if |props| > 0 {
    NeverPasses(s, props[..|props| - 1], wall);
    var r := Run(s, props[..|props| - 1], wall);
    MonitorSafe(r, props[|props| - 1], wall);
  }
  assert Iter(Run(s, props, wall), 0).x <= wall;
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Braking only moves the car forward, so the worst point of the braking run is where it stops.
    Ok is "x plus the stopping distance is at most wall", with the distance a recursive function
    of v that you write (R1). OkIff is W1's shape: one direction by a forall statement over an
    upper-bound lemma (R4), the other by one instance of BrakeSafe (R5).
H2. Two helpers, both with decreases n and an empty body (R2): Iter never goes beyond
    s.x + StopDist(s.v), and for n >= s.v it is exactly there (R3: n >= s.v, not n == s.v).
    MonitorSafe: OkIff at Step(s, a), plus R5's shift for the braking case. NeverPasses is W2:
    the recursive call on the prefix, MonitorSafe at the last state, then the instance n = 0.
H3. function StopDist(v: nat): nat
      { if v <= 1 then v else v + StopDist(v - 2) }
    Ok body: s.x + StopDist(s.v) <= wall
    lemma Upper(s: Car, n: nat) ensures Iter(s, n).x <= s.x + StopDist(s.v) decreases n { }
    lemma Reach(s: Car, n: nat) requires n >= s.v
      ensures Iter(s, n).x == s.x + StopDist(s.v) decreases n { }
    MonitorSafe braking case: forall n: nat ensures Iter(Step(s, Brake()), n).x <= wall
      { assert Iter(s, n + 1).x <= wall; }
*/
