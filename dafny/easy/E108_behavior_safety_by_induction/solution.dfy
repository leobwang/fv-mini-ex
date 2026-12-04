// E108 | Safe on every behavior | 2-3 min | state machine, behavior, induction on an index, forall statement, opaque, distributed protocols
// GOAL
//   A lock server for N = 3 clients is a state machine. A Node is a client id 0, 1 or 2. A State
//   has free (the server still has the lock) and held[i] (client i has it). Init: free, and no
//   client holds. Two steps: Acquire(i), enabled when free, gives the lock to i; Release(i),
//   enabled when held[i], gives it back. Next(s, s') holds when s' follows s by one step of some
//   client. There are no messages here: a step reads and writes the server's state directly.
//   Safety(s): at most one client holds. A behavior is a run b: seq<State> with IsBehavior(b):
//   b[0] satisfies Init, and Next(b[k], b[k + 1]) for every k. Prove BehaviorSafe: every state of
//   every behavior is safe. Safety alone is not preserved by Next, so an invariant Inv is given,
//   with its three facts already proved: InitInv (Init ⇒ Inv), InvStep (Inv and Next ⇒ Inv of the
//   next state) and InvSafe (Inv ⇒ Safety). Inv is opaque: its body is hidden outside those three
//   lemmas, so your proof uses only them.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used.

/* SKELETON · BehaviorSafe
  1. Inv holds at every index of a behavior. Write a helper lemma for that, outside the spec
     (below BehaviorSafe, say): InvAt(b, k) requires IsBehavior(b) and 0 <= k < |b|, and
     ensures Inv(b[k]). Prove it by induction on k, with an if on k == 0.                  R1, W1
       k == 0: b[0] satisfies Init, and one given lemma turns that into Inv(b[0]).         R2
       k > 0:  InvAt at k - 1 (the induction hypothesis) gives Inv(b[k - 1]); IsBehavior
               already gives Next(b[k - 1], b[k]); one given lemma at that pair gives
               Inv(b[k]).                                                                  R1, R2
  2. BehaviorSafe's body: one forall statement over the indices 0 <= k < |b|, with
     `ensures Safety(b[k])`. In its body, InvAt at k, then the given lemma that turns Inv(b[k])
     into Safety(b[k]).                                                                    R3, R2
  Checkpoints. Without the call of InvAt at k - 1: one error, "a precondition for this call
  could not be proved", at the InvStep call (related location: requires Inv(s) && Next(s, s')).
  Without the InitInv call: "a postcondition could not be proved on this return path" at the
  if (related location: ensures Inv(b[k])); without the InvStep call, the same error at the
  else. Without the InvSafe call: two errors "possible violation of postcondition of forall
  statement", at the forall's ensures. The forall without its ensures: two warnings ("the
  conclusion of the body of this forall statement will not be known outside the forall
  statement", and "Could not find a trigger"), which fail the check, and the postcondition error
  of BehaviorSafe.
*/

// BEGIN SPEC
const N := 3
type Node = i: int | 0 <= i < N

datatype State = State(free: bool, held: seq<bool>)

ghost predicate WF(s: State) { |s.held| == N }

ghost predicate Init(s: State) {
  WF(s) && s.free && forall i: Node :: !s.held[i]
}

ghost predicate Acquire(s: State, s': State, i: Node) {
  WF(s) && s.free && s' == State(false, s.held[i := true])
}

ghost predicate Release(s: State, s': State, i: Node) {
  WF(s) && s.held[i] && s' == State(true, s.held[i := false])
}

ghost predicate Next(s: State, s': State) {
  (exists i: Node :: Acquire(s, s', i)) || (exists i: Node :: Release(s, s', i))
}

ghost predicate Safety(s: State) {
  WF(s) && forall i: Node, j: Node :: s.held[i] && s.held[j] ==> i == j
}

ghost predicate IsBehavior(b: seq<State>) {
  |b| >= 1 && Init(b[0]) && forall k :: 0 <= k < |b| - 1 ==> Next(b[k], b[k + 1])
}

// Given: the invariant and its three facts, already proved.
opaque ghost predicate Inv(s: State) {
  Safety(s) && (s.free <==> forall i: Node :: !s.held[i])
}

lemma InitInv(s: State)
  requires Init(s)
  ensures Inv(s)
{
  reveal Inv();
}

lemma InvStep(s: State, s': State)
  requires Inv(s) && Next(s, s')
  ensures Inv(s')
{
  reveal Inv();
  if exists i: Node :: Acquire(s, s', i) {
    var i: Node :| Acquire(s, s', i);
    assert s'.held[i];
  }
}

lemma InvSafe(s: State)
  requires Inv(s)
  ensures Safety(s)
{
  reveal Inv();
}

lemma BehaviorSafe(b: seq<State>)
  requires IsBehavior(b)
  ensures forall k :: 0 <= k < |b| ==> Safety(b[k])
// END SPEC
{
  forall k | 0 <= k < |b| ensures Safety(b[k]) {
    InvAt(b, k);
    InvSafe(b[k]);
  }
}

// WHY: Safety alone is not preserved by Next; the induction carries Inv, and InvSafe converts.
lemma InvAt(b: seq<State>, k: int)
  requires IsBehavior(b) && 0 <= k < |b|
  ensures Inv(b[k])
{
  if k == 0 {
    InitInv(b[0]);
  } else {
    InvAt(b, k - 1);
    InvStep(b[k - 1], b[k]);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Calling BehaviorSafe on b without its last state does not work: Safety of one state says
    nothing about the next. Prove Inv at every index first, with a helper lemma (W1).
H2. InvAt(b, k) by induction on k (R1): InitInv at k == 0, else InvAt at k - 1 and then InvStep
    (R2). BehaviorSafe is then one forall statement with an ensures, calling InvAt and InvSafe (R3).
H3. lemma InvAt(b: seq<State>, k: int) requires IsBehavior(b) && 0 <= k < |b| ensures Inv(b[k])
    { if k == 0 { InitInv(b[0]); } else { InvAt(b, k - 1); InvStep(b[k - 1], b[k]); } }
*/
