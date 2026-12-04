// E109 | Safety is not inductive | 3 min | state machine, datatype literal, exists witness, counterexample to induction, distributed protocols
// GOAL
//   An epoch lock server: 3 nodes (Node = 0, 1, 2) pass one lock around. A State holds held[i]
//   (node i holds the lock), epoch[i] (the highest epoch node i has accepted) and net, the set of
//   every message Grant(dst, e) ever sent. Channel model: sending adds a message to net;
//   receiving needs m in net and never removes it, so messages may be lost, duplicated or
//   reordered. WF(s): each sequence has one entry per node. A step (Next) is Release(i, j): a
//   holder i lets go and sends Grant(j, epoch[i] + 1); or Accept(m): if m.epoch > epoch[m.dst],
//   node m.dst takes the lock and records m.epoch. Safety(s): WF(s) and at most one node holds
//   the lock. Prove Safety is NOT inductive: find a state s and a step from s to s' with
//   Safety(s) and not Safety(s'), a counterexample to induction (CTI). s need not be reachable
//   from Init.
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used.

/* SKELETON · SafetyNotInductive
  1. Choose the pair. Release never adds a holder, so the bad step is an Accept. In s, one node
     holds the lock while net holds a Grant to ANOTHER node with an epoch above that node's.
     Name the message, s and s' with `var`, as datatype literals; every sequence has 3
     entries (WF). s' is s after that Accept.                                                W1
  2. Name Next's step: assert the Accept predicate at s, s' and the message.                 R1
  3. Show two holders in s': assert the two held entries that break Safety(s').              R2
  4. Assert the ensures' body at s and s': the witness for the exists.                       R1
  Checkpoints. Without step 2: two errors "assertion might not hold" on the step-4 assert,
  at Next(s, s') and at !Safety(s'). Without step 3: one such error, at !Safety(s').
  Without step 4: "a postcondition could not be proved on this return path".
*/

// BEGIN SPEC
const N := 3
type Node = i: int | 0 <= i < N

datatype Msg = Grant(dst: Node, epoch: nat)
datatype State = State(held: seq<bool>, epoch: seq<nat>, net: set<Msg>)

ghost predicate WF(s: State) { |s.held| == N && |s.epoch| == N }

ghost predicate Init(s: State) {
  s.held == [true, false, false] && s.epoch == [1, 0, 0] && s.net == {}
}

ghost predicate Release(s: State, s': State, i: Node, j: Node) {
  WF(s) && s.held[i]
  && s' == s.(held := s.held[i := false], net := s.net + {Grant(j, s.epoch[i] + 1)})
}

ghost predicate Accept(s: State, s': State, m: Msg) {
  WF(s) && m in s.net && m.epoch > s.epoch[m.dst]
  && s' == s.(held := s.held[m.dst := true], epoch := s.epoch[m.dst := m.epoch])
}

ghost predicate Next(s: State, s': State) {
  (exists i: Node, j: Node :: Release(s, s', i, j)) || (exists m: Msg :: Accept(s, s', m))
}

ghost predicate Safety(s: State) {
  WF(s) && forall i: Node, j: Node :: s.held[i] && s.held[j] ==> i == j
}

lemma SafetyNotInductive()
  ensures exists s, s' :: Safety(s) && Next(s, s') && !Safety(s')
// END SPEC
{
  // WHY: s is safe but unreachable: in a real run, while a node holds the lock, no Grant in
  // net has an epoch above the holder's. Safety alone does not say so; that is the CTI.
  var m := Grant(1, 5);
  var s := State([true, false, false], [1, 0, 0], {m});
  var s' := State([true, true, false], [1, 5, 0], {m});
  assert Accept(s, s', m);
  assert s'.held[0] && s'.held[1];
  assert Safety(s) && Next(s, s') && !Safety(s');
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Release only takes the lock away, so the second holder must come from an Accept. s may
    contain a message no real run could have sent, like W1's stale id.
H2. s: node 0 holds with epoch 1, and net holds a stray Grant to node 1 whose epoch is above
    epoch[1]. s' is s after Accept of that Grant. Then R1 for Next, R2 for the two holders, and
    R1 again for the exists, as in W1.
H3. var m := Grant(1, 5);  var s := State([true, false, false], [1, 0, 0], {m});
    var s' := State([true, true, false], [1, 5, 0], {m});
    assert Accept(s, s', m);  assert s'.held[0] && s'.held[1];  then the step-4 assert.
*/
