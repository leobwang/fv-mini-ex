// M128 | The channel model decides safety | 15-20 min | state machine, multiset channel, set channel, counting function, induction on a sequence, behavior witness, distributed protocols
// GOAL
//   A token-passing lock on 3 nodes (Node = 0, 1, 2), no epochs. held[i]: node i holds the lock.
//   Init: node 0 holds, the network net is empty. Pass(i, j): holder i lets go and sends Token(j).
//   Receive(m): a Token(m.dst) in net makes m.dst a holder. Next is one step of either kind.
//   Safety: held has 3 entries, at most one true (MutualExclusion). The steps are frozen twice.
//   (A) Consume-on-receive channel: net is a multiset (a bag that counts copies; |net| is the
//   number of copies), and a receive removes one copy, so a token is received at most once. Inv
//   is frozen: CountTrue(held) (its number of true entries) + |net| == 1. Prove CountTrueUpdate
//   ({:induction false} turns off Dafny's automatic induction: the inductive step is yours) and
//   the three obligations InitInv (Init ==> Inv), InvSafe (Inv ==> Safety) and InvStep (Inv and
//   a Next step ==> Inv after it).
//   (B) Set channel: net is the set of every message ever sent: a send adds to it and a receive
//   never removes, so messages may be lost (never received), duplicated (received again) or
//   reordered. Prove SetChannelUnsafe: some behavior (a run b that starts in SetInit and takes one
//   SetNext step between neighbours) ends with two holders.
//
// GUIDE
//   Entries R1–R5, W1–W2: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each lemma below with a hole has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
const N := 3
type Node = i: int | 0 <= i < N

datatype Msg = Token(dst: Node)

ghost predicate MutualExclusion(held: seq<bool>)
{
  && |held| == N
  && forall i: Node, j: Node :: held[i] && held[j] ==> i == j
}

ghost function CountTrue(h: seq<bool>): nat
{
  if |h| == 0 then 0 else (if h[0] then 1 else 0) + CountTrue(h[1..])
}

// ---- (A) the consume-on-receive channel: a multiset, receive removes one copy ----

datatype State = State(held: seq<bool>, net: multiset<Msg>)

ghost predicate WF(s: State)
{
  |s.held| == N
}

ghost predicate Init(s: State)
{
  s.held == [true, false, false] && s.net == multiset{}
}

ghost predicate Pass(s: State, s': State, i: Node, j: Node)
{
  && WF(s)
  && s.held[i]
  && s' == s.(held := s.held[i := false], net := s.net + multiset{Token(j)})
}

ghost predicate Receive(s: State, s': State, m: Msg)
{
  && WF(s)
  && m in s.net
  && s' == s.(held := s.held[m.dst := true], net := s.net - multiset{m})
}

ghost predicate Next(s: State, s': State)
{
  || (exists i: Node, j: Node :: Pass(s, s', i, j))
  || (exists m: Msg :: Receive(s, s', m))
}

ghost predicate Safety(s: State)
{
  && WF(s)
  && MutualExclusion(s.held)
}

ghost predicate Inv(s: State)
{
  // one entry per node
  && WF(s)
  // exactly one token: either a holder or a message in flight, never both, never two
  && CountTrue(s.held) + |s.net| == 1
}
// END SPEC

/* SKELETON · CountTrueUpdate
  1. Induction on h through its tail h[1..], the way CountTrue peels off h[0]. Split on
     whether the update is at the head (i == 0) or in the tail (i > 0).                        R1
  2. i == 0: nothing to add; one unfolding of CountTrue on each side does it.                   R1
  3. i > 0: call the lemma itself on the tail. In h[1..], the updated entry is at which index?
     That call is the induction hypothesis.                                                 R1, W1
  Checkpoints. Without step 3's call: "a postcondition could not be proved on this return
  path", reported at the if line, related location the ensures. Calling it at i instead of
  i - 1: two errors, that one and "a precondition for this call could not be proved" at the
  call, related location requires 0 <= i < |h| (i is out of range in h[1..] at the last index).
*/

// BEGIN SPEC
lemma {:induction false} CountTrueUpdate(h: seq<bool>, i: int, v: bool)
  requires 0 <= i < |h|
  ensures CountTrue(h[i := v]) == CountTrue(h) - (if h[i] then 1 else 0) + (if v then 1 else 0)
// END SPEC
{
  if i > 0 {
    // WHY: the induction hypothesis on the tail, at the index the update has there.
    CountTrueUpdate(h[1..], i - 1, v);
  }
}

/* SKELETON · InitInv
  1. Init fixes held to a literal sequence, but the verifier does not evaluate CountTrue on
     s.held. Assert the value of CountTrue on the literal itself.                              R2
  Checkpoints. Empty body: "a postcondition could not be proved on this return path", related
  location the CountTrue conjunct of Inv. Asserting CountTrue(s.held) == 1 instead: "assertion
  might not hold" on that assert.
*/

// BEGIN SPEC
lemma InitInv(s: State)
  requires Init(s)
  ensures Inv(s)
// END SPEC
{
  assert CountTrue([true, false, false]) == 1;
}

/* SKELETON · InvSafe
  1. Take any two holders with a forall statement, and give it an ensures (E024):
     forall i: Node, j: Node | s.held[i] && s.held[j] ensures i == j { … }
  2. Inside, for i != j: two holders would mean CountTrue(s.held) >= 2, but the verifier needs
     an equation to see it. Clear i, then clear j in the result: two calls of CountTrueUpdate.
     What is left is CountTrue(s.held) - 2, a nat.                                            R4
  Checkpoints. Empty body: "a postcondition could not be proved on this return path" at the
  opening brace, related locations the ensures, Safety's MutualExclusion conjunct and its
  forall. With only one of the two calls (either one): one error, "possible violation of
  postcondition of forall statement", on the forall line. Without the ensures: the warning "the
  conclusion of the body of this forall statement will not be known outside the forall
  statement", plus the empty-body error.
*/

// BEGIN SPEC
lemma InvSafe(s: State)
  requires Inv(s)
  ensures Safety(s)
// END SPEC
{
  forall i: Node, j: Node | s.held[i] && s.held[j] ensures i == j {
    if i != j {
      // WHY: two equations whose result is a nat: CountTrue(s.held) - 2 >= 0.
      CountTrueUpdate(s.held, i, false);
      CountTrueUpdate(s.held[i := false], j, false);
    }
  }
}

/* SKELETON · InvStep
  1. Split Next into its two steps, and name each step's parameters with :| (as in M127):
     if exists i: Node, j: Node :: Pass(…) { var i: Node, j: Node :| …; } else { var m: Msg :| … }
     The sizes |net + multiset{…}| and |net - multiset{m}| need no help.                       R3
  2. Pass(i, j): one call of CountTrueUpdate at i gives CountTrue of the new held.             R4
  3. Receive(m): could m.dst already hold? Inv says no (m is in flight, so CountTrue is 0),
     but the verifier needs a lower bound on CountTrue(s.held) when s.held[m.dst] is true:
     InvSafe's trick, with one call. Then CountTrueUpdate at m.dst for the new held.           R4
  Checkpoints. Without step 2's call: "a postcondition could not be proved on this return
  path", reported at the if line, related location the CountTrue conjunct of Inv. Without
  either call of step 3: the same error, reported at the "} else {" line. With
  assert !s.held[m.dst]; in place of step 3's first call: "assertion might not hold" on it.
*/

// BEGIN SPEC
lemma InvStep(s: State, s': State)
  requires Inv(s) && Next(s, s')
  ensures Inv(s')
// END SPEC
{
  if exists i: Node, j: Node :: Pass(s, s', i, j) {
    var i: Node, j: Node :| Pass(s, s', i, j);
    CountTrueUpdate(s.held, i, false);
  } else {
    var m: Msg :| Receive(s, s', m);
    // WHY: m.dst cannot hold already, but only a lower bound on CountTrue shows it: clearing
    // m.dst would give CountTrue(s.held) - 1, a nat.
    CountTrueUpdate(s.held, m.dst, false);
    CountTrueUpdate(s.held, m.dst, true);
  }
}

// BEGIN SPEC
// ---- (B) the set channel: every message ever sent, receive never removes ----

datatype SetState = SetState(held: seq<bool>, net: set<Msg>)

ghost predicate SetWF(s: SetState)
{
  |s.held| == N
}

ghost predicate SetInit(s: SetState)
{
  s.held == [true, false, false] && s.net == {}
}

ghost predicate SetPass(s: SetState, s': SetState, i: Node, j: Node)
{
  && SetWF(s)
  && s.held[i]
  && s' == s.(held := s.held[i := false], net := s.net + {Token(j)})
}

ghost predicate SetReceive(s: SetState, s': SetState, m: Msg)
{
  && SetWF(s)
  && m in s.net
  && s' == s.(held := s.held[m.dst := true])
}

ghost predicate SetNext(s: SetState, s': SetState)
{
  || (exists i: Node, j: Node :: SetPass(s, s', i, j))
  || (exists m: Msg :: SetReceive(s, s', m))
}

ghost predicate IsBehavior(b: seq<SetState>)
{
  && |b| >= 1
  && SetInit(b[0])
  && forall k :: 0 <= k < |b| - 1 ==> SetNext(b[k], b[k + 1])
}
// END SPEC

/* SKELETON · SetChannelUnsafe
  1. The trace, five steps: 0 passes to 1; 1 receives its token; 1 passes to 2; 2 receives
     its token; 1 receives its OLD token again (the set never forgot it). Write the six states
     as datatype literals in one sequence b (every held has 3 entries).                      R5
  2. One assert per step: the step predicate at the two neighbouring states of b and the
     step's parameters (two nodes for a pass, the message for a receive).                 R5, W2
  3. Show the last state breaks MutualExclusion: assert the two held entries that are true.   W2
  Checkpoints. Without any one assert of step 2, or without step 3: one error, "a
  postcondition could not be proved on this return path" at the lemma's opening brace,
  related location the ensures. A wrong step, such as receiving Token(2) instead of Token(1)
  at the end: "assertion might not hold" on that step's assert, related location the
  s' == s.(…) line of the step predicate.
*/

// BEGIN SPEC
lemma SetChannelUnsafe()
  ensures exists b: seq<SetState> :: IsBehavior(b) && !MutualExclusion(b[|b| - 1].held)
// END SPEC
{
  var t1, t2 := Token(1), Token(2);
  var b := [
    SetState([true, false, false], {}),
    SetState([false, false, false], {t1}),
    SetState([false, true, false], {t1}),
    SetState([false, false, false], {t1, t2}),
    SetState([false, false, true], {t1, t2}),
    SetState([false, true, true], {t1, t2})
  ];
  assert SetPass(b[0], b[1], 0, 1);
  assert SetReceive(b[1], b[2], t1);
  assert SetPass(b[2], b[3], 1, 2);
  assert SetReceive(b[3], b[4], t2);
  // WHY: the duplicate delivery. Under the multiset channel t1 was removed at step 2.
  assert SetReceive(b[4], b[5], t1);
  assert b[5].held[1] && b[5].held[2];
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. CountTrueUpdate is an induction on h through its tail h[1..] (R1, as in W1). InitInv is
    one literal evaluation (R2). InvSafe and InvStep use CountTrueUpdate as an equation whose
    result is a nat (R4); InvStep is M127's split. SetChannelUnsafe is a run witness (R5, W2).
H2. CountTrueUpdate: i == 0 needs nothing; for i > 0, h[i] is entry i - 1 of h[1..].
    InvSafe: two holders i != j; clear i, then j: CountTrue(s.held) - 2 is a nat.
    InvStep Receive: call CountTrueUpdate(s.held, m.dst, false) first, for the lower bound
    that rules out s.held[m.dst]; then at true. SetChannelUnsafe: 0 -> 1, 1 gets it, 1 -> 2,
    2 gets it, 1 gets Token(1) again.
H3. CountTrueUpdate:  if i > 0 { CountTrueUpdate(h[1..], i - 1, v); }
    InitInv:  assert CountTrue([true, false, false]) == 1;
    InvSafe:  inside the forall, if i != j { CountTrueUpdate(s.held, i, false);
              CountTrueUpdate(s.held[i := false], j, false); }
    InvStep:  Pass branch CountTrueUpdate(s.held, i, false); Receive branch the two calls.
    SetChannelUnsafe:  b[1] == SetState([false, false, false], {Token(1)}), …,
                       assert SetPass(b[0], b[1], 0, 1); … assert b[5].held[1] && b[5].held[2];
*/
