// H152 | Solve a safety game, then shield an agent | 40-75 min | set comprehension, bounded exists, while true, decreases on a set, maximality invariant, round counter, set cardinality, induction on a set, assign such that, recursive search function, function requires, loop in a lemma, trigger, milestones, safety game, controlled invariant, greatest fixpoint, shield, minimal interference, runtime assurance, safe RL, robotics
// GOAL
//   A safety game in discrete time between a robot's controller and its environment (the
//   disturbance). The states are 0 .. n - 1 and the actions 0 .. m - 1. In state s the controller
//   plays an action a; then the disturbance picks the next state, which may be ANY member of the
//   set succ[s][a] (adversarial: no probabilities). WF(n, m, succ) says succ has n rows of m sets.
//   safe is the set of states the robot is allowed to be in (all of them states of the game).
//   CanStay(m, succ, s, W) says that in state s some action has every successor in W. A
//   controlled invariant C (CtrlInv) is a set of states, each of which can stay in C: started in
//   C, the controller can keep the robot in C forever, whatever the disturbance does. The winning
//   region is the LARGEST controlled invariant inside safe. Pre(m, succ, W) is one round of
//   deleting: the states of W that can stay in W. Iter(m, succ, W, k) is Pre applied k times.
//   Write Solve, which returns the winning region W and a count rounds: W <= safe, CtrlInv(W),
//   every controlled invariant C <= safe is a subset of W, W is Iter(…, safe, rounds), and
//   rounds <= |safe| (|S| is the number of members of S): the iteration from safe reaches the
//   winning region within |safe| rounds, because every round before that deletes a state.
//   Then write the shield of shielded RL (Alshiekh et al. 2018): Shield(m, succ, W, s, a) takes
//   the action a that a learning agent proposes in state s and returns an action whose every
//   successor is in W, equal to a whenever a already is one (minimal interference). Finally prove
//   ShieldedRun: a run states[0], states[1], … that starts in W, where each step goes to a
//   successor of the shielded version of the agent's proposal props[i], stays inside safe. Its
//   last requires describes the steps only from states in W (the guard `states[i] in W`):
//   Shield may be applied only where its requires holds.
//
// GUIDE
//   Entries R1–R7, W1–W2: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each method, function and lemma with a hole below has a SKELETON: the order in which those
//   entries are used. Each MILESTONE has its own short SKELETON.

// BEGIN SPEC
// A finite safety game: succ[s][a] is the set of states the disturbance may move to from state s
// under action a.
ghost predicate WF(n: nat, m: nat, succ: seq<seq<set<nat>>>)
{
  |succ| == n && forall s :: 0 <= s < n ==> |succ[s]| == m
}

// In state s, some action keeps every successor inside W.
ghost predicate CanStay(m: nat, succ: seq<seq<set<nat>>>, s: nat, W: set<nat>)
{
  s < |succ| && |succ[s]| == m && exists a :: 0 <= a < m && succ[s][a] <= W
}

// C is a controlled invariant: from each of its states the controller can stay inside C.
ghost predicate CtrlInv(n: nat, m: nat, succ: seq<seq<set<nat>>>, C: set<nat>)
{
  forall s :: s in C ==> s < n && CanStay(m, succ, s, C)
}

// One round of deleting: the states of W that can stay in W for one more step.
ghost function Pre(m: nat, succ: seq<seq<set<nat>>>, W: set<nat>): set<nat>
{
  set s | s in W && CanStay(m, succ, s, W)
}

// Pre applied k times to W.
ghost function Iter(m: nat, succ: seq<seq<set<nat>>>, W: set<nat>, k: nat): set<nat>
{
  if k == 0 then W else Pre(m, succ, Iter(m, succ, W, k - 1))
}
// END SPEC

// MILESTONE (optional: change or delete)
// Step(W): one round, computed (Pre is ghost, so code cannot call it).
/* SKELETON · Step (milestone)
  1. One set comprehension over the members of W, with a bounded exists over the actions inside
     its condition. Dafny can compute it: s ranges over W, and a over 0 .. m - 1.            R1
  2. The given requires says every member of W indexes succ: it is what makes succ[s] in the
     comprehension in range (R1's step).                                                     R1
  Checkpoints. The stub's body {}: "a postcondition could not be proved on this return path",
  related location the ensures. The comprehension without its exists (set s | s in W): the same.
*/
function Step(m: nat, succ: seq<seq<set<nat>>>, W: set<nat>): (P: set<nat>)
  requires forall s :: s in W ==> s < |succ| && |succ[s]| == m
  ensures P == Pre(m, succ, W)
{
  set s | s in W && exists a :: 0 <= a < m && succ[s][a] <= W
}

// MILESTONE (optional: change or delete)
// A subset is no larger than the set.
/* SKELETON · SubLe (milestone)
  1. Induction on A. If A is empty there is nothing to do. Otherwise name one member x of A
     (`var x :| …;`, it exists because A is not empty) and call SubLe on two smaller sets:
     choose them so that the requires still holds and their sizes are |A| - 1 and |B| - 1.  R6
  Checkpoints. The stub's empty body: "a postcondition could not be proved on this return
  path", related location the ensures. The member named but no recursive call: the same error,
  at the `if` branch.
  Try a checkpoint on a copy of this file: tools/check-file <copy>.
*/
lemma SubLe(A: set<nat>, B: set<nat>)
  requires A <= B
  ensures |A| <= |B|
{
  if A != {} {
    var x :| x in A;
    SubLe(A - {x}, B - {x});
  }
}

// MILESTONE (optional: change or delete)
// A proper subset is strictly smaller.
/* SKELETON · CardLt (milestone)
  1. A proper subset misses some member of B: name it with `var x :| …;`, written with `in`
     and `!in` (see Traps for the form that fails).                                          R6
  2. A is a subset of B with that member removed, a set of size |B| - 1: SubLe.              R6
  Checkpoints. The stub's empty body: "a postcondition could not be proved on this return
  path", related location the ensures. The member named, SubLe not called: the same. Naming it
  with `var x :| x in B - A;`: "cannot establish the existence of LHS values that satisfy the
  such-that predicate", at the `:|`.
*/
lemma CardLt(A: set<nat>, B: set<nat>)
  requires A < B
  ensures |A| < |B|
{
  var x :| x in B && x !in A;
  SubLe(A, B - {x});
}

/* SKELETON · Solve
  1. Start W at safe (the requires makes every member a state of the game, which is what Step
     requires) and rounds at 0.
  2. A `while true` loop. Each pass computes one round with the milestone Step, returns at a
     fixpoint (the round removed nothing), and otherwise moves W to the new set and counts the
     round. The loop needs a measure that goes down when W loses a state.               R2, W1
  3. Three invariants, for the ensures that neither the measure nor the fixpoint gives:
       W is the iterate after `rounds` rounds (shape: W equals a ghost function of rounds); R7
       the rounds are paid for by deleted states (shape: a size plus the counter, bounded); R7
       maximality, a statement about every set C (shape: R3's).                       R3, W1
  4. On a pass that does not return, the new set is a proper subset of W, so the size
     invariant needs it to be strictly smaller: the milestone CardLt. At the return, CtrlInv(W)
     follows from the fixpoint with no step (as in W1).                                  R6, W1
  Checkpoints (one piece removed from a working solution).
    Without the decreases: one error, "cannot prove termination; try supplying a decreases
    clause for the loop", at the while.
    Without the iterate invariant: "a postcondition could not be proved on this return path"
    at the return, related location the ensures with Iter.
    Without the size invariant: the same, related location the ensures rounds <= |safe|.
    Without the maximality invariant: the same, related location the maximality ensures.
    Without the CardLt call: "this invariant could not be proved to be maintained by the
    loop", at the size invariant.
  Try a checkpoint on a copy of this file: tools/check-file <copy>.
*/

// BEGIN SPEC
method Solve(n: nat, m: nat, succ: seq<seq<set<nat>>>, safe: set<nat>) returns (W: set<nat>, rounds: nat)
  requires WF(n, m, succ)
  requires forall s :: s in safe ==> s < n
  ensures W <= safe
  ensures CtrlInv(n, m, succ, W)
  ensures forall C :: C <= safe && CtrlInv(n, m, succ, C) ==> C <= W
  ensures W == Iter(m, succ, safe, rounds)
  ensures rounds <= |safe|
// END SPEC
{
  W, rounds := safe, 0;
  while true
    invariant W == Iter(m, succ, safe, rounds)
    invariant |W| + rounds <= |safe|
    invariant forall C :: C <= safe && CtrlInv(n, m, succ, C) ==> C <= W
    decreases W  // WHY: shrinks by proper subset, and gives W <= safe at the loop head for free
  {
    var W' := Step(m, succ, W);
    if W' == W { return; }
    CardLt(W', W);
    W, rounds := W', rounds + 1;
  }
}

// MILESTONE (optional: change or delete)
// Search(…, k): the first action from k on whose every successor is in W.
/* SKELETON · Search (milestone)
  1. If action k stays in W, return k; otherwise recurse at k + 1. The requires holds there:
     the action the exists promises is not k (k does not stay), so it is at least k + 1.     R4
  2. k goes up, so tell Dafny what goes down: add a decreases clause after the ensures.      R4
  Checkpoints. The stub's body 0: two errors "a postcondition could not be proved on this return
  path", related locations k <= b < m and succ[s][b] <= W. The recursion without the
  decreases: "cannot prove termination; try supplying a decreases clause", at the recursive
  call.
*/
function Search(m: nat, succ: seq<seq<set<nat>>>, W: set<nat>, s: nat, k: nat): (b: nat)
  requires s < |succ| && |succ[s]| == m && k <= m
  requires exists a :: k <= a < m && succ[s][a] <= W
  ensures k <= b < m && succ[s][b] <= W
  decreases m - k
{
  if succ[s][k] <= W then k else Search(m, succ, W, s, k + 1)
}

/* SKELETON · Shield
  1. One if-then-else expression. If the proposal a keeps every successor in W, return a
     (minimal interference).
  2. Otherwise return the first action that does: Search from k = 0. Search's requires is
     CanStay(m, succ, s, W) with 0 for k, and Shield's requires gives CanStay; the verifier
     sees this by itself.                                                                    W2
  Checkpoints. A body that is the Search call alone: "a postcondition could not be proved on
  this return path", related location the minimal-interference ensures (succ[s][a] <= W ==> …).
  A body that is a alone: the same error at the first ensures.
  Try a checkpoint on a copy of this file: tools/check-file <copy>.
*/

// BEGIN SPEC
function Shield(m: nat, succ: seq<seq<set<nat>>>, W: set<nat>, s: nat, a: nat): nat
  requires s < |succ| && |succ[s]| == m && a < m && CanStay(m, succ, s, W)
  ensures Shield(m, succ, W, s, a) < m && succ[s][Shield(m, succ, W, s, a)] <= W
  ensures succ[s][a] <= W ==> Shield(m, succ, W, s, a) == a
// END SPEC
{
  if succ[s][a] <= W then a else Search(m, succ, W, s, 0)
}

// MILESTONE (optional: change or delete)
// A shielded run that starts in W never leaves W.
/* SKELETON · RunInW (milestone)
  1. A for loop over the steps i, inside the lemma, with one invariant in index form: every
     state up to index i is in W.                                                            R5
  2. In the body, one assert: states[i] in W. It is already known (the invariant at j = i),
     but writing it puts the term into the proof, and that term is what makes the verifier use
     the requires about step i. Shield's ensures then puts states[i + 1] in W.               R5
  Checkpoints. Without the assert: "this invariant could not be proved to be maintained by the
  loop", at the invariant. Without the invariant (the assert kept): two errors, "a postcondition
  could not be proved on this return path" at the for, related location the ensures, and
  "assertion might not hold" at the assert.
  Try a checkpoint on a copy of this file: tools/check-file <copy>.
*/
lemma RunInW(n: nat, m: nat, succ: seq<seq<set<nat>>>, W: set<nat>, states: seq<nat>, props: seq<nat>)
  requires WF(n, m, succ) && CtrlInv(n, m, succ, W)
  requires |states| == |props| + 1 && states[0] in W
  requires forall i :: 0 <= i < |props| ==> props[i] < m
  requires forall i :: 0 <= i < |props| && states[i] in W ==>
             states[i + 1] in succ[states[i]][Shield(m, succ, W, states[i], props[i])]
  ensures forall i :: 0 <= i < |states| ==> states[i] in W
{
  for i := 0 to |props|
    invariant forall j :: 0 <= j <= i ==> states[j] in W
  {
    assert states[i] in W;  // WHY: mentions the term that triggers the requires about step i
  }
}

/* SKELETON · ShieldedRun
  1. The run stays in W (the milestone RunInW, or its loop written here), and W <= safe.     R5
  Checkpoint. Empty body: "a postcondition could not be proved on this return path", related
  location the ensures.
*/

// BEGIN SPEC
lemma ShieldedRun(n: nat, m: nat, succ: seq<seq<set<nat>>>, safe: set<nat>, W: set<nat>,
                  states: seq<nat>, props: seq<nat>)
  requires WF(n, m, succ) && W <= safe && CtrlInv(n, m, succ, W)
  requires |states| == |props| + 1 && states[0] in W
  requires forall i :: 0 <= i < |props| ==> props[i] < m
  requires forall i :: 0 <= i < |props| && states[i] in W ==>
             states[i + 1] in succ[states[i]][Shield(m, succ, W, states[i], props[i])]
  ensures forall i :: 0 <= i < |states| ==> states[i] in safe
// END SPEC
{
  RunInW(n, m, succ, W, states, props);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Solve is a greatest-fixpoint iteration: start from safe and keep deleting the states that
    cannot stay, until nothing changes (W1 is this loop with one successor set per element),
    while counting the rounds (R7). Every round that is not the last deletes at least one state,
    and that is why rounds <= |safe|; the verifier needs a step for this size fact (R6). Shield is
    E141's shape with the fallback replaced by a search over the actions (W2). The run lemma is
    a loop inside the lemma (R5).
H2. Solve's invariants: W is the iterate of safe after `rounds` rounds; |W| plus rounds is at
    most |safe| (both R7); every controlled invariant inside safe is still inside W (R3). The
    loop's measure is W itself (R2). On a pass that does not return, Step(W) < W: call CardLt.
    SubLe: induction on A that removes the same member x from A and from B (R6). CardLt: name a
    member of B outside A, then SubLe on A and B without it. Step is one comprehension with an
    exists inside (R1). Search recurses on k with decreases m - k (R4). RunInW: invariant
    "states up to i are in W", and an assert that mentions states[i] in W (R5).
H3. W, rounds := safe, 0;
    while true
      invariant W == Iter(m, succ, safe, rounds)
      invariant |W| + rounds <= |safe|
      invariant forall C :: C <= safe && CtrlInv(n, m, succ, C) ==> C <= W
      decreases W
    { var W' := Step(m, succ, W); if W' == W { return; } CardLt(W', W); W, rounds := W', rounds + 1; }
    Step: set s | s in W && exists a :: 0 <= a < m && succ[s][a] <= W
    SubLe: if A != {} { var x :| x in A; SubLe(A - {x}, B - {x}); }
    CardLt: var x :| x in B && x !in A; SubLe(A, B - {x});
    Shield: if succ[s][a] <= W then a else Search(m, succ, W, s, 0)
    RunInW: for i := 0 to |props| invariant forall j :: 0 <= j <= i ==> states[j] in W
              { assert states[i] in W; }
*/
