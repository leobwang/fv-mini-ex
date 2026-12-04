// H075 | 2PC with timeouts, any n | 45-75 min | state machine, set network, general n, inductive invariant design, timeouts, forall statement, trigger, Option case split, behavior induction, milestones
// GOAL
//   A coordinator and n participants (ids 0 .. n - 1, n >= 1) run two-phase commit with timeouts.
//   The constants c hold n and prefs (prefs[i], Yes or No, is the vote participant i would cast;
//   nothing changes it). Participant i has a decision partDec[i], a flag voted[i] (it has cast its
//   vote) and a ghost flag timedOut[i] (it gave up waiting; no step reads it). The coordinator has
//   the map coordVotes (participant -> the vote it recorded) and a decision coordDec. A decision is
//   an Option<Decision> (defined below, as Dafny here has no standard library): None (not decided
//   yet), Some(Commit) or Some(Abort). The network net is the set of every message ever sent: a
//   send adds to it and a receive never removes, so messages may be lost (never received),
//   duplicated (received again) or reordered. Init: nothing recorded, nobody decided, voted or
//   timed out, net empty. Steps: CoordStart sends VoteReq. PartVote(i): an undecided participant
//   that sees VoteReq votes, sending VoteMsg(i, prefs[i]); a No voter also aborts on its own.
//   ParticipantTimeout(i): an undecided participant that has NOT voted gives up: it aborts, sets
//   timedOut[i] and sends VoteMsg(i, No). A participant that voted Yes has no such step: it must
//   wait for the coordinator. CoordRecv(m): the coordinator records a VoteMsg. CoordCommit: an
//   undecided coordinator that recorded Yes from all n commits and sends DecisionMsg(Commit).
//   CoordTimeout: an undecided coordinator may abort at any time and sends DecisionMsg(Abort).
//   PartLearn(i, m): participant i adopts the decision in a DecisionMsg. Next is one step of any
//   kind; crash-stop means a crashed node just takes no steps. Safety: all decisions agree; any
//   Commit means every preference is Yes and nobody timed out; and a participant that aborted
//   while the coordinator has not aborted never sent a Yes. A behavior b (a seq of states) has
//   IsBehavior(c, b): Init at b[0] and Next between neighbours. Prove BehaviorSafe: every state of
//   every behavior is safe. Safety is not inductive: you design the inductive invariant Inv (its
//   body is the hole) and prove the three obligations InitInv (Init ==> Inv), InvStep (Inv before
//   a Next step ==> Inv after it) and InvSafe (Inv ==> Safety), given as milestones.
//
// GUIDE
//   Entries R1–R5, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each declaration below with a hole has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
datatype Option<T> = None | Some(val: T)

datatype Vote = Yes | No
datatype Decision = Commit | Abort

datatype Constants = Constants(n: nat, prefs: seq<Vote>)

datatype Msg = VoteReq | VoteMsg(src: int, vote: Vote) | DecisionMsg(dec: Decision)

datatype State = State(coordVotes: map<int, Vote>, coordDec: Option<Decision>,
                       partDec: seq<Option<Decision>>, voted: seq<bool>,
                       timedOut: seq<bool>, net: set<Msg>)

ghost predicate WF(c: Constants, s: State)
{
  && c.n >= 1
  && |c.prefs| == c.n
  && |s.partDec| == c.n
  && |s.voted| == c.n
  && |s.timedOut| == c.n
}

ghost predicate Init(c: Constants, s: State)
{
  && WF(c, s)
  && s.coordVotes == map[]
  && s.coordDec == None
  && (forall i :: 0 <= i < c.n ==> s.partDec[i] == None && !s.voted[i] && !s.timedOut[i])
  && s.net == {}
}

ghost predicate CoordStart(c: Constants, s: State, s': State)
{
  && WF(c, s)
  && s' == s.(net := s.net + {VoteReq})
}

ghost predicate PartVote(c: Constants, s: State, s': State, i: int)
{
  && WF(c, s)
  && 0 <= i < c.n
  && VoteReq in s.net
  && s.partDec[i] == None
  && s' == s.(partDec := if c.prefs[i] == No then s.partDec[i := Some(Abort)] else s.partDec,
              voted := s.voted[i := true],
              net := s.net + {VoteMsg(i, c.prefs[i])})
}

ghost predicate ParticipantTimeout(c: Constants, s: State, s': State, i: int)
{
  && WF(c, s)
  && 0 <= i < c.n
  && !s.voted[i]
  && s.partDec[i] == None
  && s' == s.(partDec := s.partDec[i := Some(Abort)],
              timedOut := s.timedOut[i := true],
              net := s.net + {VoteMsg(i, No)})
}

ghost predicate CoordRecv(c: Constants, s: State, s': State, m: Msg)
{
  && WF(c, s)
  && m in s.net
  && m.VoteMsg?
  && s' == s.(coordVotes := s.coordVotes[m.src := m.vote])
}

ghost predicate AllRecordedYes(c: Constants, s: State)
{
  forall i :: 0 <= i < c.n ==> i in s.coordVotes && s.coordVotes[i] == Yes
}

ghost predicate CoordCommit(c: Constants, s: State, s': State)
{
  && WF(c, s)
  && s.coordDec == None
  && AllRecordedYes(c, s)
  && s' == s.(coordDec := Some(Commit), net := s.net + {DecisionMsg(Commit)})
}

ghost predicate CoordTimeout(c: Constants, s: State, s': State)
{
  && WF(c, s)
  && s.coordDec == None
  && s' == s.(coordDec := Some(Abort), net := s.net + {DecisionMsg(Abort)})
}

ghost predicate PartLearn(c: Constants, s: State, s': State, i: int, m: Msg)
{
  && WF(c, s)
  && 0 <= i < c.n
  && m in s.net
  && m.DecisionMsg?
  && s' == s.(partDec := s.partDec[i := Some(m.dec)])
}

ghost predicate Next(c: Constants, s: State, s': State)
{
  || CoordStart(c, s, s')
  || (exists i: int :: PartVote(c, s, s', i))
  || (exists i: int :: ParticipantTimeout(c, s, s', i))
  || (exists m: Msg :: CoordRecv(c, s, s', m))
  || CoordCommit(c, s, s')
  || CoordTimeout(c, s, s')
  || (exists i: int, m: Msg :: PartLearn(c, s, s', i, m))
}

ghost predicate Safety(c: Constants, s: State)
{
  && WF(c, s)
  // a participant's decision agrees with the coordinator's
  && (forall i :: 0 <= i < c.n && s.partDec[i] != None && s.coordDec != None ==> s.partDec[i] == s.coordDec)
  // two participants' decisions agree
  && (forall i, j :: 0 <= i < c.n && 0 <= j < c.n && s.partDec[i] != None && s.partDec[j] != None
        ==> s.partDec[i] == s.partDec[j])
  // a Commit (by the coordinator or by any participant) means every preference is Yes and
  // nobody timed out
  && (s.coordDec == Some(Commit) ==> forall i :: 0 <= i < c.n ==> c.prefs[i] == Yes && !s.timedOut[i])
  && (forall j :: 0 <= j < c.n && s.partDec[j] == Some(Commit)
        ==> forall i :: 0 <= i < c.n ==> c.prefs[i] == Yes && !s.timedOut[i])
  // a participant that aborted while the coordinator has not aborted never sent a Yes
  && (forall i :: 0 <= i < c.n && s.partDec[i] == Some(Abort) && s.coordDec != Some(Abort)
        ==> VoteMsg(i, Yes) !in s.net)
}

ghost predicate IsBehavior(c: Constants, b: seq<State>)
{
  && |b| >= 1
  && Init(c, b[0])
  && forall k :: 0 <= k < |b| - 1 ==> Next(c, b[k], b[k + 1])
}
// END SPEC

/* SKELETON · Inv
  Inv is yours. Write one conjunct per line, with a comment naming its role, so that an error's
  related location points at the one that fails. Find the conjuncts by counterexamples to
  induction (R1): start from WF and Safety's own facts, run InvStep, and read each error's
  related location. It names a conjunct that some step breaks from a state your Inv allows but
  no run reaches. Ask which step, and what fact about the old state rules that state out; add
  that fact as a new conjunct, and repeat. The solution has these roles (the formulas are yours;
  H3 gives the subtle ones):
    1. the lengths (WF);
    2. a vote the coordinator recorded was really sent, as a vote message with that vote;
    3. a Yes vote message is truthful: its sender prefers Yes, has voted, and never timed out;
    4. a participant that timed out has decided;
    5. every decision message carries the coordinator's decision;
    6. a participant's Commit is the coordinator's;
    7. a participant's Abort, while the coordinator has not aborted, is its own: it sent no Yes;
    8. a coordinator Commit has a Yes vote message from every participant.
  Each role must hold at Init (nothing sent, nobody decided): then the milestone InitInv needs
  no body.
  Checkpoints, with every other body from the solution. The first guess Inv = Safety(c, s): five
  errors in InvStep (Dafny's limit per lemma), four "a postcondition could not be proved on this
  return path" at the if line (related locations: Safety's two agreement conjuncts and its two
  Commit conjuncts) and one "possible violation of postcondition of forall statement". Without
  role 4: one error in InvStep, related location role 3. Without role 2: one error, "possible
  violation of postcondition of forall statement", in InvStep's CoordCommit branch. Without
  role 8: two errors in InvSafe (related locations: the agreement with the coordinator, and a
  coordinator Commit means every preference is Yes).
*/

ghost predicate Inv(c: Constants, s: State)
{
  && WF(c, s)
  // a recorded vote was sent
  && (forall i :: i in s.coordVotes ==> VoteMsg(i, s.coordVotes[i]) in s.net)
  // a Yes vote is truthful, and its sender voted and never timed out
  && (forall i :: 0 <= i < c.n && VoteMsg(i, Yes) in s.net ==> c.prefs[i] == Yes && s.voted[i] && !s.timedOut[i])
  // a participant that timed out has decided
  && (forall i :: 0 <= i < c.n && s.timedOut[i] ==> s.partDec[i] != None)
  // a decision message carries the coordinator's decision
  && (forall m :: m in s.net && m.DecisionMsg? ==> s.coordDec == Some(m.dec))
  // a participant's Commit is the coordinator's
  && (forall i :: 0 <= i < c.n && s.partDec[i] == Some(Commit) ==> s.coordDec == Some(Commit))
  // a participant's Abort, while the coordinator has not aborted, is its own: it sent no Yes
  && (forall i :: 0 <= i < c.n && s.partDec[i] == Some(Abort) && s.coordDec != Some(Abort)
        ==> VoteMsg(i, Yes) !in s.net)
  // a coordinator Commit has a Yes from every participant
  && (s.coordDec == Some(Commit) ==> forall i :: 0 <= i < c.n ==> VoteMsg(i, Yes) in s.net)
}

// MILESTONE (optional: change or delete)
lemma InitInv(c: Constants, s: State)
  requires Init(c, s)
  ensures Inv(c, s)
{
}

/* SKELETON · InvStep
  1. With a good Inv, most steps need no help: Next is in the requires, so the verifier names
     each step's parameters by itself and checks every conjunct.
  2. One step does need help: the coordinator's Commit. Branch on it: if CoordCommit(c, s, s').
     The new Commit needs a Yes vote message from every participant (role 8). AllRecordedYes
     gives i in s.coordVotes and the recorded vote Yes for each i, but a forall fact is used
     only at terms that match its trigger, and the goal "the Yes message from i is in net" has
     no coordVotes term. Prove it by a forall statement over 0 <= i < c.n with that ensures,
     whose body mentions i in s.coordVotes in an assert.                                     R2, W1
  Checkpoints. Without the branch: "a postcondition could not be proved on this return path" at
  the lemma's `{` (related location: role 8). Without the assert in the forall statement:
  "possible violation of postcondition of forall statement" at its ensures. A Yes voter allowed
  to time out (drop !s.voted[i] from ParticipantTimeout in a scratch copy): one error at the
  branch's if line, related location role 3. That is the blocking lesson: a Yes voter must wait.
*/

// MILESTONE (optional: change or delete)
lemma InvStep(c: Constants, s: State, s': State)
  requires Inv(c, s) && Next(c, s, s')
  ensures Inv(c, s')
{
  if CoordCommit(c, s, s') {
    forall i | 0 <= i < c.n ensures VoteMsg(i, Yes) in s.net {
      // WHY: AllRecordedYes's forall fires only on a coordVotes term at i.
      assert i in s.coordVotes;
    }
  }
}

/* SKELETON · InvSafe
  1. DecisionCases: an Option<Decision> is None, Some(Commit) or Some(Abort). The verifier
     splits a Decision only for a term o.val that it sees: one assert through the destructor.  R3
  2. InvSafe: Safety's agreement conjuncts compare two decisions, which needs that split for
     each. Call DecisionCases on the coordinator's decision, and on every participant's with a
     forall statement whose body is the one call.                                            R4, W1
  Checkpoints. DecisionCases with an empty body: "a postcondition could not be proved on this
  return path" there. InvSafe with an empty body: two errors (related locations: the two
  agreement conjuncts). Without the forall statement: the same two. Without the call on the
  coordinator's decision: one, at the agreement with the coordinator.
*/

// MILESTONE (optional: change or delete)
lemma DecisionCases(o: Option<Decision>)
  ensures o == None || o == Some(Commit) || o == Some(Abort)
{
  // WHY: o != None alone does not split o into its two Some values.
  assert o.Some? ==> o.val == Commit || o.val == Abort;
}

// MILESTONE (optional: change or delete)
lemma InvSafe(c: Constants, s: State)
  requires Inv(c, s)
  ensures Safety(c, s)
{
  forall i | 0 <= i < c.n { DecisionCases(s.partDec[i]); }
  DecisionCases(s.coordDec);
}

/* SKELETON · BehaviorSafe
  1. Inv holds at every index of a behavior: the milestone InvAt, by induction on k with an if
     on k == 0, as in E108. k == 0: InitInv at b[0]. k > 0: InvAt at k - 1 (the induction
     hypothesis), then InvStep at the pair (b[k - 1], b[k]), which IsBehavior links by Next. R5
  2. BehaviorSafe's body: one forall statement over 0 <= k < |b| with ensures Safety(c, b[k]);
     in its body InvAt at k, then InvSafe at b[k].                                            R5
  Checkpoints, with the solution's Inv and milestones. Without the call of InvAt at k - 1: "a
  precondition for this call could not be proved" at the InvStep call, once per Inv conjunct
  after WF (related location: that conjunct; Dafny lists at most five errors per lemma). Without
  the InvStep call: "a postcondition could not be proved on this return path" at the `} else {`
  line (related location: ensures Inv(c, b[k])). Without the InvSafe call: "possible violation
  of postcondition of forall statement" at the forall's ensures, twice (the two agreement
  conjuncts of Safety). The InitInv call is not needed: Init unfolds into Inv by itself.
*/

// BEGIN SPEC
lemma BehaviorSafe(c: Constants, b: seq<State>)
  requires IsBehavior(c, b)
  ensures forall k :: 0 <= k < |b| ==> Safety(c, b[k])
// END SPEC
{
  forall k | 0 <= k < |b| ensures Safety(c, b[k]) {
    InvAt(c, b, k);
    InvSafe(c, b[k]);
  }
}

// MILESTONE (optional: change or delete)
lemma InvAt(c: Constants, b: seq<State>, k: int)
  requires IsBehavior(c, b) && 0 <= k < |b|
  ensures Inv(c, b[k])
{
  if k == 0 {
    InitInv(c, b[0]);
  } else {
    // WHY: the induction hypothesis; IsBehavior already gives Next(b[k - 1], b[k]).
    InvAt(c, b, k - 1);
    InvStep(c, b[k - 1], b[k]);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The work is Inv (R1). Begin with WF and Safety's facts, run InvStep, and strengthen Inv
    wherever a related location names a conjunct some step breaks. Then BehaviorSafe is E108's
    induction (R5), InvStep needs one forall statement for CoordCommit (R2, W1), and InvSafe
    needs the Option split (R3, R4).
H2. The roles in the Inv SKELETON, in order. The two new with timeouts: a Yes vote message
    means its sender never timed out (so a timed-out participant must already have decided,
    which blocks PartVote), and a participant's own Abort means no Yes from it. The steps:
    InvAt like E108; InvStep: if CoordCommit(c, s, s') { forall i | 0 <= i < c.n ensures …
    { assert i in s.coordVotes; } }; InvSafe: DecisionCases on every decision.
H3. Role 3: forall i :: 0 <= i < c.n && VoteMsg(i, Yes) in s.net ==> c.prefs[i] == Yes && s.voted[i] && !s.timedOut[i]
    Role 7: forall i :: 0 <= i < c.n && s.partDec[i] == Some(Abort) && s.coordDec != Some(Abort)
              ==> VoteMsg(i, Yes) !in s.net
    Role 8: s.coordDec == Some(Commit) ==> forall i :: 0 <= i < c.n ==> VoteMsg(i, Yes) in s.net
    DecisionCases: assert o.Some? ==> o.val == Commit || o.val == Abort;
    InvSafe: forall i | 0 <= i < c.n { DecisionCases(s.partDec[i]); } DecisionCases(s.coordDec);
*/
