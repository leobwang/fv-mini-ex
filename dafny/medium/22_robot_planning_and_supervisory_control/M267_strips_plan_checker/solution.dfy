// M267 | STRIPS plan validator | 10-15 min | sets, last-element recursion, slice extensionality, early return, datatype result, prefix induction, robotics
// GOAL
//   A task planner hands the robot a STRIPS plan; a supervisor validates it before the robot
//   runs it. A state is a set of facts s: set<Fact>, where a Fact is a number naming a
//   proposition ("gripper empty", "door 3 open") and s holds the true ones. An action a has three
//   fact sets: a.pre (must all be true before a runs), a.del (become false) and a.add (become
//   true). Apply(s, a) = (s - a.del) + a.add: delete first, then add, as in PDDL. For a plan:
//   seq<Action>, Final(s, plan) is the state after running all of plan from s, Executable(s, plan)
//   says every action's pre is a subset (<=) of the state it runs in, and Valid(s, plan, goal)
//   says plan is Executable and every fact in goal is true at the end. Write Check: it returns
//   Pass exactly when plan is Valid from s0; otherwise StepFails(k) when action k (plan[k],
//   counting from 0) is the first one whose pre fails (the actions before it run fine), or
//   GoalUnmet when every action runs but the goal is not reached. Final, Executable and Valid are ghost (specs, invariants and
//   asserts may use them, code may not), so the code runs the plan itself with Apply. You may
//   add a helper lemma outside the spec region.
//
// GUIDE
//   Entries R1–R4, W1–W2: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · Check
  1. A state variable s := s0 and one loop, for i := 0 to |plan|, with two invariants about the
     part already run (each a postcondition's fact about plan[..k], with k replaced by i):
       s is the state after plan[..i]:      s == Final(s0, plan[..i])                       W1
       plan[..i] runs:                      Executable(s0, plan[..i])                       W1
  2. First in the body, the extensionality step that unfolds Final and Executable on
     plan[..i + 1], as in W1 with plan for ds.                                              R2, W1
  3. If plan[i].pre is not a subset of s, return StepFails(i). The two diagnostic facts need
     no step: the invariants and the failed test give them. "plan is not Valid" needs the
     lemma of step 5, called just before the return, as W2 calls R4.                        R3, W2
     Otherwise s := Apply(s, plan[i]).                                                      R1
  4. After the loop, turn plan[..|plan|] into plan (as in W2), then return Pass if goal <= s
     and GoalUnmet otherwise.                                                               W2
  5. The lemma (anywhere outside the spec region): every prefix of a plan that runs also
     runs. Take k: nat with requires k <= |p| and an ensures Executable(s, p) ==>
     Executable(s, p[..k]), and prove it by induction on p, as R4 does for AllPos.          R4
  Checkpoints. Without the extensionality step of step 2: "this invariant could not be proved
  to be maintained by the loop" on both invariants, and "a postcondition could not be proved
  on this return path" at `return StepFails(i)`, related location the first postcondition
  (v.Pass? <==> …). Without the lemma call: only that last error. Without the Final
  invariant: "this invariant could not be proved to be maintained by the loop" on the
  Executable invariant, and two postcondition errors at `return StepFails(i)` (the first
  postcondition and the StepFails one). Without the Executable invariant: three postcondition
  errors, at `return StepFails(i)` (the StepFails postcondition), `return Pass` (the first)
  and `return GoalUnmet` (the GoalUnmet one). Without the pre test of step 3: "this invariant
  could not be proved to be maintained by the loop" on the Executable invariant. Without the
  extensionality step of step 4: two postcondition errors, at `return Pass` and at
  `return GoalUnmet`. In the lemma, without the slice step `p[..|p| - 1][..k] == p[..k]`: "a
  postcondition could not be proved on this return path" at `if k < |p|`; without
  `p[..k] == p`: the same error at the `else`. Without the recursive call the lemma still
  verifies: Dafny inducts by itself on a lemma that has no {:induction false}, but it does
  not bridge the slices, so both slice steps stay necessary.
  Try a checkpoint on a copy of this file: tools/check-file <copy>.
*/

// BEGIN SPEC
// A fact: a number naming a proposition about the world.
type Fact = nat

// A STRIPS action: it may run when every fact in pre is true; it makes del false and add true.
datatype Action = Action(pre: set<Fact>, add: set<Fact>, del: set<Fact>)

// The state after running a in state s: delete first, then add (as in PDDL).
function Apply(s: set<Fact>, a: Action): set<Fact>
{
  (s - a.del) + a.add
}

// The state after running all of plan from s.
ghost function Final(s: set<Fact>, plan: seq<Action>): set<Fact>
{
  if |plan| == 0 then s else Apply(Final(s, plan[..|plan| - 1]), plan[|plan| - 1])
}

// Every action's precondition holds in the state it runs in.
ghost predicate Executable(s: set<Fact>, plan: seq<Action>)
{
  |plan| == 0 ||
  (Executable(s, plan[..|plan| - 1]) && plan[|plan| - 1].pre <= Final(s, plan[..|plan| - 1]))
}

// plan runs from s and every goal fact is true at the end.
ghost predicate Valid(s: set<Fact>, plan: seq<Action>, goal: set<Fact>)
{
  Executable(s, plan) && goal <= Final(s, plan)
}

// The validator's answer.
datatype Verdict = Pass | StepFails(k: nat) | GoalUnmet

method Check(s0: set<Fact>, plan: seq<Action>, goal: set<Fact>) returns (v: Verdict)
  ensures v.Pass? <==> Valid(s0, plan, goal)
  ensures v.StepFails? ==>
            v.k < |plan| && Executable(s0, plan[..v.k]) &&
            !(plan[v.k].pre <= Final(s0, plan[..v.k]))
  ensures v.GoalUnmet? ==> Executable(s0, plan) && !(goal <= Final(s0, plan))
// END SPEC
{
  var s := s0;
  for i := 0 to |plan|
    invariant s == Final(s0, plan[..i])
    invariant Executable(s0, plan[..i])
  {
    assert plan[..i + 1][..i] == plan[..i];
    if !(plan[i].pre <= s) {
      // WHY: if plan ran, so would plan[..i + 1]; the failed test says it does not.
      PrefixRuns(s0, plan, i + 1);
      return StepFails(i);
    }
    s := Apply(s, plan[i]);
  }
  assert plan[..|plan|] == plan;
  if goal <= s { return Pass; }
  return GoalUnmet;
}

// Every prefix of a plan that runs also runs.
lemma PrefixRuns(s: set<Fact>, p: seq<Action>, k: nat)
  requires k <= |p|
  ensures Executable(s, p) ==> Executable(s, p[..k])
{
  if k < |p| {
    assert p[..|p| - 1][..k] == p[..k];
    PrefixRuns(s, p[..|p| - 1], k);
  } else {
    assert p[..k] == p;
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Final and Executable are ghost, so the code keeps the current state in a variable and runs
    the plan with Apply, returning at the first action whose pre is not <= the state (W1).
H2. Two invariants, s == Final(…) and Executable(…) on plan[..i], plus the R2 step first in
    the body. At the early return, "not Valid" needs a lemma: every prefix of a plan that runs
    also runs, proved by induction as R4 is, and called at k = i + 1 (W2).
H3. invariant s == Final(s0, plan[..i])  invariant Executable(s0, plan[..i])
    lemma PrefixRuns(s: set<Fact>, p: seq<Action>, k: nat)
      requires k <= |p|  ensures Executable(s, p) ==> Executable(s, p[..k])
    Its proof is R4's with Executable for AllPos. Call PrefixRuns(s0, plan, i + 1) just before
    return StepFails(i).
*/
