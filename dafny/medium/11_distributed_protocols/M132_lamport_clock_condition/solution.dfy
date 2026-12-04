// M132 | Lamport clocks respect happens-before | 10-15 min | ghost event log, least predicate, least lemma, seq prefix, inductive invariant, forall statement with ensures
// GOAL
//   3 nodes (ids 0, 1, 2) keep Lamport clocks: clock[i] is a nat, 0 at the start. The network
//   net is the set of every message ever sent: a send adds to it and a receive never removes, so
//   messages may be lost (never received), duplicated (received again) or reordered. A message
//   Msg(ts, sendEv) carries a timestamp ts and, as ghost data, sendEv, the log index of its send
//   event. log is a ghost history: every step appends one Event(node, ts, recvOf): the node that
//   stepped, the event's timestamp, and for a receive the log index of the send it received
//   (recvOf == -1 for local and send events). Local(i) and Send(i) set clock[i] := clock[i] + 1
//   and log an event with that ts; Send also adds Msg(that ts, index of the new event) to net.
//   Receive(i, m), for m in net, sets clock[i] := Max(clock[i], m.ts) + 1 (Max is the larger
//   of the two) and logs that ts with recvOf == m.sendEv. Next is one step of any kind.
//   Edge(log, a, b): a comes before b in the log, and both are on one node or b received the
//   message a sent. HB(log, a, b), "a happens before b", is the least predicate closing Edge
//   under chains: it holds only when finitely many uses of its two rules derive it. ClockCondition(log) is Lamport's clock condition:
//   whenever HB(log, a, b), both are indices of log (0 <= a < b < |log|) and
//   log[a].ts < log[b].ts. Its converse is false: a smaller ts does not mean happens-before.
//   Safety is WF plus ClockCondition(s.log). log <= log' means log is a prefix of log'.
//   The inductive invariant Inv is frozen; InitInv and InvSafe are already proved. Prove
//   HBPast (a happens-before fact that ends inside an old prefix of the log already held in that
//   prefix), then InvStep (every step keeps Inv: the clock condition survives the new event).
//   HBPast carries {:induction false}, because Dafny would otherwise prove it by an automatic
//   induction of its own: write the induction yourself.
//
// GUIDE
//   Entries R1–R3, W1–W2: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each lemma below with a hole has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
const N := 3
type Node = i: int | 0 <= i < N

datatype Msg = Msg(ts: nat, sendEv: nat)

datatype Event = Event(node: Node, ts: nat, recvOf: int)

datatype State = State(clock: seq<nat>, net: set<Msg>, log: seq<Event>)

ghost predicate WF(s: State)
{
  |s.clock| == N
}

ghost predicate Init(s: State)
{
  s.clock == [0, 0, 0] && s.net == {} && s.log == []
}

function Max(x: nat, y: nat): nat
{
  if x < y then y else x
}

ghost predicate Local(s: State, s': State, i: Node)
{
  && WF(s)
  && s' == s.(clock := s.clock[i := s.clock[i] + 1],
              log := s.log + [Event(i, s.clock[i] + 1, -1)])
}

ghost predicate Send(s: State, s': State, i: Node)
{
  && WF(s)
  && s' == s.(clock := s.clock[i := s.clock[i] + 1],
              net := s.net + {Msg(s.clock[i] + 1, |s.log|)},
              log := s.log + [Event(i, s.clock[i] + 1, -1)])
}

ghost predicate Receive(s: State, s': State, i: Node, m: Msg)
{
  && WF(s)
  && m in s.net
  && s' == s.(clock := s.clock[i := Max(s.clock[i], m.ts) + 1],
              log := s.log + [Event(i, Max(s.clock[i], m.ts) + 1, m.sendEv)])
}

ghost predicate Next(s: State, s': State)
{
  || (exists i: Node :: Local(s, s', i))
  || (exists i: Node :: Send(s, s', i))
  || (exists i: Node, m: Msg :: Receive(s, s', i, m))
}

// One step of happens-before: a before b in the log, on one node, or b receives a's message.
ghost predicate Edge(log: seq<Event>, a: int, b: int)
{
  && 0 <= a < b < |log|
  && (log[a].node == log[b].node || log[b].recvOf == a)
}

// Happens-before: a chain of one or more edges from a to b.
least predicate HB(log: seq<Event>, a: int, b: int)
{
  || Edge(log, a, b)
  || (exists c :: HB(log, a, c) && Edge(log, c, b))
}

// Lamport's clock condition: happens-before raises ts.
ghost predicate ClockCondition(log: seq<Event>)
{
  forall a, b :: HB(log, a, b) ==> 0 <= a < b < |log| && log[a].ts < log[b].ts
}

ghost predicate Safety(s: State)
{
  WF(s) && ClockCondition(s.log)
}

ghost predicate Inv(s: State)
{
  && WF(s)
  // every logged event's ts is at most its node's current clock
  && (forall k :: 0 <= k < |s.log| ==> s.log[k].ts <= s.clock[s.log[k].node])
  // every message names a logged event and carries that event's ts
  && (forall m :: m in s.net ==> m.sendEv < |s.log| && s.log[m.sendEv].ts == m.ts)
  // the clock condition holds of the log so far
  && ClockCondition(s.log)
}

lemma InitInv(s: State)
  requires Init(s)
  ensures Inv(s)
{
}

lemma InvSafe(s: State)
  requires Inv(s)
  ensures Safety(s)
{
}
// END SPEC

/* SKELETON · HBPast
  1. HB(log', a, b) was derived by one of its two rules. Split on the first: when
     Edge(log', a, b) holds, it is also Edge(log, a, b) (b < |log|, and log' agrees with log
     there), and HB's edge rule gives the ensures: nothing to write.                         R1
  2. Otherwise the chain rule fired. Its premise sits under an exists: name the middle event
     c with :| (HB(log', a, c) and Edge(log', c, b)). The :| goes inside the branch, where the
     edge rule is ruled out.                                                             R1, W1
  3. Call HBPast on the premise, at (log, log', a, c). Inside a least lemma that call is the
     induction hypothesis for the shorter derivation. Its requires c < |log| holds (c < b), it
     gives HB(log, a, c), and with Edge(log, c, b) the chain rule gives HB(log, a, b).    R2, W1
  Checkpoints. Empty body (the stub): one error "a postcondition could not be proved on this
  return path", related locations ensures HB(log, a, b) and the chain-rule line of HB. Steps
  1–2 without the call of step 3: the same error, reported at the if line. The :| of step 2
  before the split, with no if, call kept: two errors, "cannot establish the existence of LHS
  values that satisfy the such-that predicate" at the :| line, and "a precondition for this
  call could not be proved" at the call, related location requires b < |log|. The call
  at (log, log', a, b) instead of (…, a, c): "a precondition for this call could not be
  proved", twice, related location requires HB(log', a, b).
*/

// BEGIN SPEC
least lemma {:induction false} HBPast(log: seq<Event>, log': seq<Event>, a: int, b: int)
  requires log <= log'
  requires HB(log', a, b)
  requires b < |log|
  ensures HB(log, a, b)
// END SPEC
{
  if !Edge(log', a, b) {
    var c :| HB(log', a, c) && Edge(log', c, b);
    // WHY: inside a least lemma this call is the induction hypothesis: HB(log', a, c) has a
    // shorter derivation than HB(log', a, b), so no decreases clause is needed.
    HBPast(log, log', a, c);
  }
}

/* SKELETON · InvStep
  1. The first three conjuncts of Inv(s') follow from the step with no help. The work is
     ClockCondition(s'.log), a forall over pairs a, b. Prove it with a forall statement over
     a, b with the range HB(s'.log, a, b) and an ensures that restates the clock condition
     for s'.log at (a, b). The body below has more than one statement, so it needs that
     ensures.                                                                            R3, W2
  2. Inside, split on b. If b < |s.log|, b is an old event: HBPast (with s.log and s'.log)
     moves HB(s'.log, a, b) back to s.log, where Inv(s) gives the rest.                     W2
  3. Otherwise b is the event this step just logged. If the edge rule fired, nothing to
     write. Otherwise name the last edge's source c with :| (as in HBPast), and call HBPast at
     (a, c): Inv(s) then gives a < c and log[a].ts < log[c].ts, and the edge from c to the new
     event raises ts once more. Why does it? Two cases, one Inv conjunct each.            R1, R3
  Checkpoints. Empty body (the stub): one error "a postcondition could not be proved on this
  return path", related locations ensures Inv(s'), the ClockCondition line of Inv and the
  forall line of ClockCondition. Step 2 without its HBPast call: three errors "possible
  violation of postcondition of forall statement", at 0 <= a, a < b and the ts comparison of
  the forall statement's ensures. Step 3 without its HBPast call: one such error, at 0 <= a.
  The :| of step 3 in a plain else (the edge rule not ruled out): "cannot establish the
  existence of LHS values" at the :| line, and "a precondition for this call could not be
  proved" at the call after it, related location requires b < |log|.
*/

// BEGIN SPEC
lemma InvStep(s: State, s': State)
  requires Inv(s) && Next(s, s')
  ensures Inv(s')
// END SPEC
{
  // WHY: the body has more than one statement, so the forall statement needs its ensures.
  forall a, b | HB(s'.log, a, b)
    ensures 0 <= a < b < |s'.log| && s'.log[a].ts < s'.log[b].ts
  {
    if b < |s.log| {
      HBPast(s.log, s'.log, a, b);
    } else if !Edge(s'.log, a, b) {
      var c :| HB(s'.log, a, c) && Edge(s'.log, c, b);
      // WHY: the last edge c -> b raises ts with no step: on one node, Inv's first conjunct
      // gives log[c].ts <= clock[i] < the new ts; for a receive, c is m.sendEv and Inv's second
      // conjunct gives log[c].ts == m.ts < Max(clock[i], m.ts) + 1.
      HBPast(s.log, s'.log, a, c);
    }
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. HBPast: HB(log', a, b) came from one of two rules; the chain rule used a shorter HB fact
    (R1, R2, as in W1). InvStep: a forall statement with ensures over the pairs of s'.log
    (R3, as in W2); every pair ends at an old event or at the new one.
H2. HBPast: split on Edge(log', a, b), name the middle event c with :|, call
    HBPast(log, log', a, c). InvStep: in the forall body, if b < |s.log| call
    HBPast(s.log, s'.log, a, b); else, unless Edge(s'.log, a, b), name c with
    HB(s'.log, a, c) && Edge(s'.log, c, b) and call HBPast(s.log, s'.log, a, c).
H3. HBPast:   if !Edge(log', a, b) {
                var c :| HB(log', a, c) && Edge(log', c, b);
                HBPast(log, log', a, c);
              }
    InvStep:  forall a, b | HB(s'.log, a, b)
                ensures 0 <= a < b < |s'.log| && s'.log[a].ts < s'.log[b].ts
              {
                if b < |s.log| {
                  HBPast(s.log, s'.log, a, b);
                } else if !Edge(s'.log, a, b) {
                  var c :| HB(s'.log, a, c) && Edge(s'.log, c, b);
                  HBPast(s.log, s'.log, a, c);
                }
              }
*/
