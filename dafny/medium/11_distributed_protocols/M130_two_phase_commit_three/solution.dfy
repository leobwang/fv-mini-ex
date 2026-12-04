// M130 | Two-phase commit | 10-15 min | state machine, set network, inductive invariant, exists witness, disjunction of witnesses, Option case split [R43]
// GOAL
//   A coordinator and 3 participants (ids 0, 1, 2) run two-phase commit. Participant i has a
//   fixed preference prefs[i] (Yes or No: the vote it will cast; no step changes prefs) and a
//   decision partDec[i]; the coordinator has the map coordVotes (participant -> the vote it
//   recorded) and a decision coordDec. A decision is an Option<Decision> (defined below, as
//   Dafny here has no standard library): None (not decided yet), Some(Commit) or Some(Abort).
//   The network net is the set of every message ever sent: a send adds to it and a receive never
//   removes, so messages may be lost (never received), duplicated (received again) or reordered.
//   Init: nothing recorded, nobody decided, net empty (prefs arbitrary). Steps: CoordStart sends
//   VoteReq. PartVote(i): an undecided participant that sees VoteReq sends VoteMsg(i, prefs[i]),
//   and a No voter also aborts on its own. CoordRecv(m): the coordinator records a VoteMsg.
//   CoordCommit: an undecided coordinator with a Yes recorded from all 3 commits and sends
//   DecisionMsg(Commit). CoordAbort: an undecided coordinator may abort at any time (a timeout)
//   and sends DecisionMsg(Abort). PartLearn(i, m): participant i adopts the decision in a
//   DecisionMsg. Next is one step of any kind. Crash-stop: a crashed node just takes no steps.
//   Safety: all decisions agree, and any Commit means every preference is Yes.
//   The inductive invariant is frozen: Inv(s) says some out has DecidedAs(s, out), where out is
//   a decision (an Option<Decision>) that every decision made so far agrees with; None fits, for
//   example, while nobody has decided. InvSafe (Inv ==> Safety) is already proved. Prove InitInv
//   (Init ==> Inv) and InvStep (Inv before a Next step ==> Inv after it). Inv is an exists, and
//   the verifier never invents its out: you supply it.
//
// GUIDE
//   Entries R1–R4, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each lemma below with a hole has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
const N := 3
type Node = i: int | 0 <= i < N

datatype Option<T> = None | Some(val: T)

datatype Vote = Yes | No
datatype Decision = Commit | Abort

datatype Msg = VoteReq | VoteMsg(src: Node, vote: Vote) | DecisionMsg(dec: Decision)

datatype State = State(prefs: seq<Vote>, coordVotes: map<Node, Vote>, coordDec: Option<Decision>,
                       partDec: seq<Option<Decision>>, net: set<Msg>)

ghost predicate WF(s: State)
{
  |s.prefs| == N && |s.partDec| == N
}

ghost predicate Init(s: State)
{
  && WF(s)
  && s.coordVotes == map[]
  && s.coordDec == None
  && s.partDec == [None, None, None]
  && s.net == {}
}

ghost predicate CoordStart(s: State, s': State)
{
  && WF(s)
  && s' == s.(net := s.net + {VoteReq})
}

ghost predicate PartVote(s: State, s': State, i: Node)
{
  && WF(s)
  && VoteReq in s.net
  && s.partDec[i] == None
  && s' == s.(partDec := if s.prefs[i] == No then s.partDec[i := Some(Abort)] else s.partDec,
              net := s.net + {VoteMsg(i, s.prefs[i])})
}

ghost predicate CoordRecv(s: State, s': State, m: Msg)
{
  && WF(s)
  && m in s.net
  && m.VoteMsg?
  && s' == s.(coordVotes := s.coordVotes[m.src := m.vote])
}

ghost predicate AllRecordedYes(s: State)
{
  forall i: Node :: i in s.coordVotes && s.coordVotes[i] == Yes
}

ghost predicate CoordCommit(s: State, s': State)
{
  && WF(s)
  && s.coordDec == None
  && AllRecordedYes(s)
  && s' == s.(coordDec := Some(Commit), net := s.net + {DecisionMsg(Commit)})
}

ghost predicate CoordAbort(s: State, s': State)
{
  && WF(s)
  && s.coordDec == None
  && s' == s.(coordDec := Some(Abort), net := s.net + {DecisionMsg(Abort)})
}

ghost predicate PartLearn(s: State, s': State, i: Node, m: Msg)
{
  && WF(s)
  && m in s.net
  && m.DecisionMsg?
  && s' == s.(partDec := s.partDec[i := Some(m.dec)])
}

ghost predicate Next(s: State, s': State)
{
  || CoordStart(s, s')
  || (exists i: Node :: PartVote(s, s', i))
  || (exists m: Msg :: CoordRecv(s, s', m))
  || CoordCommit(s, s')
  || CoordAbort(s, s')
  || (exists i: Node, m: Msg :: PartLearn(s, s', i, m))
}

ghost predicate Safety(s: State)
{
  && WF(s)
  // a participant's decision agrees with the coordinator's
  && (forall i: Node :: s.partDec[i] != None && s.coordDec != None ==> s.partDec[i] == s.coordDec)
  // two participants' decisions agree
  && (forall i: Node, j: Node ::
        s.partDec[i] != None && s.partDec[j] != None ==> s.partDec[i] == s.partDec[j])
  // a Commit by the coordinator, or by any participant, means every preference is Yes
  && (s.coordDec == Some(Commit) ==> forall i: Node :: s.prefs[i] == Yes)
  && (forall j: Node :: s.partDec[j] == Some(Commit) ==> forall i: Node :: s.prefs[i] == Yes)
}

// Every decision made so far agrees with out (None fits while nobody has decided):
ghost predicate DecidedAs(s: State, out: Option<Decision>)
{
  && WF(s)
  // a vote the coordinator recorded is the voter's preference
  && (forall i: Node :: i in s.coordVotes ==> s.coordVotes[i] == s.prefs[i])
  // a vote message carries its sender's preference
  && (forall m :: m in s.net && m.VoteMsg? ==> m.vote == s.prefs[m.src])
  // the coordinator has decided out, or not yet
  && (s.coordDec == None || s.coordDec == out)
  // every participant has decided out, or not yet
  && (forall i: Node :: s.partDec[i] == None || s.partDec[i] == out)
  // every decision message carries the coordinator's decision
  && (forall m :: m in s.net && m.DecisionMsg? ==> s.coordDec == Some(m.dec))
  // a Commit is the coordinator's, and every preference is Yes
  && (out == Some(Commit) ==> s.coordDec == Some(Commit) && forall i: Node :: s.prefs[i] == Yes)
  // an Abort the coordinator has not decided is a No voter's own
  && (out == Some(Abort) && s.coordDec == None ==> exists i: Node :: s.prefs[i] == No)
}

ghost predicate Inv(s: State)
{
  exists out: Option<Decision> :: DecidedAs(s, out)
}

lemma InvSafe(s: State)
  requires Inv(s)
  ensures Safety(s)
{
}
// END SPEC

/* SKELETON · InitInv
  1. Inv(s) is an exists over a decision out. At Init nobody has decided: give the witness
     that says so, as one assert of DecidedAs at it.                                           R1
  Checkpoints. Empty body: "a postcondition could not be proved on this return path", related
  location "this proposition could not be proved" at the exists line of Inv. Some(Abort)
  instead: "assertion might not hold", related location the conjunct "an Abort the coordinator
  has not decided is a No voter's own".
*/

// BEGIN SPEC
lemma InitInv(s: State)
  requires Init(s)
  ensures Inv(s)
// END SPEC
{
  assert DecidedAs(s, None);
}

/* SKELETON · InvStep
  1. Name the witness of Inv(s): out, with DecidedAs(s, out).                                  R2
  2. Make the verifier split out into its three values (None, Some(Commit), Some(Abort)): one
     assert that holds for every out but mentions out.val (if out is a Some, its val is …).    R3
  3. Which decisions can s' have? The decision taken so far stays out, unless a step decides:
     where can a step move it? One assert: DecidedAs(s', ·) at each candidate, joined by ||.
     The verifier splits Next by itself and picks a disjunct for each step.                R4, R1
  Checkpoints. Without step 2: "assertion might not hold" at step 3's assert, once, with no
  related location. `assert out == None || out == Some(Commit) || out == Some(Abort);` in its
  place fails itself, the same message. A candidate missing in step 3: the same error at step
  3's assert. Without step 3: "a postcondition could not be proved on this return path" at the
  opening `{` of InvStep, related location the exists line of Inv.
*/

// BEGIN SPEC
lemma InvStep(s: State, s': State)
  requires Inv(s) && Next(s, s')
  ensures Inv(s')
// END SPEC
{
  var out: Option<Decision> :| DecidedAs(s, out);
  // WHY: true for every out, but it mentions out.val, so the verifier splits out into None,
  // Some(Commit) and Some(Abort); without it the next assert fails.
  assert out.Some? ==> out.val == Commit || out.val == Abort;
  // WHY: a step keeps the decision, or CoordCommit commits, or CoordAbort or a No voter's
  // PartVote aborts. The verifier splits Next (and PartVote's inner if) and picks a disjunct.
  assert DecidedAs(s', out) || DecidedAs(s', Some(Commit)) || DecidedAs(s', Some(Abort));
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Both lemmas only need witnesses for Inv's exists (R1). InvStep has the shape of W1: name
    the old witness (R2), make the verifier split it (R3), then give every candidate new witness
    in one disjunction (R4).
H2. Init: None. After a step the decision is the old out, Some(Commit) (CoordCommit) or
    Some(Abort) (CoordAbort, or PartVote by a No voter). The R3 fact: if out is a Some, its val
    is Commit or Abort.
H3. InitInv:  assert DecidedAs(s, None);
    InvStep:  var out: Option<Decision> :| DecidedAs(s, out);
              assert out.Some? ==> …;            (the H2 fact, through out.val)
              assert DecidedAs(s', out) || …;    (one disjunct per H2 candidate)
*/
