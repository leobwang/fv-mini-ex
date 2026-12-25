// H078 | Raft-lite log matching | 75-120 min | state machine, set network, inductive invariant design, ghost history variable, sequence slices, per-step lemmas, behavior induction, milestones
// GOAL
//   Raft's log replication, cut down to what keeps logs consistent, on 3 nodes (ids 0, 1, 2). A
//   term is an election round, a nat. logs[n] is node n's log, a sequence of entries; an entry is
//   just the term it was created in (the command it carries plays no part here). currentTerm[n] is
//   the latest term n has joined. leaderOf maps each term that has a leader to that node; n leads
//   its current term when leaderOf maps currentTerm[n] to n. Elections are abstracted:
//   BecomeLeader(n, t) makes n the leader of any term t above currentTerm[n] that has no leader
//   yet (one leader per term is M136's theorem; here it is built in). leaderLog is a ghost
//   history: leaderLog[t] is the log t's leader had when it last led t (its log now, while it
//   still leads t), set at BecomeLeader and extended at every Append. Once that leader moves to a
//   later term, leaderLog[t] stays as it was while the leader's log goes on changing. No step
//   reads leaderLog. The network net is the set of every message ever sent: a send adds to it and
//   a receive never removes, so messages may be lost (never received), duplicated (received again)
//   or reordered. Init: empty logs, every term 0, no leaders, empty net. Steps:
//   BecomeLeader(n, t). Append(n): n, leading its current term t, adds an entry t to its own log.
//   SendAE(n, p): n, leading its current term t, sends the AppendEntries message
//   AE(n, t, p, prevTerm, entries): its entries from index p on, and prevTerm, its entry just
//   before them (0 when p == 0). AcceptAE(f, m): node f, not m's sender, at a term no higher than
//   m.t, whose log has at least p = m.prevIdx entries and whose entry at index p - 1 is m.prevTerm
//   (the consistency check; nothing to check when p == 0), joins term m.t and replaces everything
//   after its first p entries with m.entries. (A simplification: real Raft deletes entries only
//   from the first conflict on, so that a stale or duplicated AE cannot erase committed entries.
//   Log matching holds either way; commitment is out of scope.) Next is one step of any of the
//   four kinds. Safety is log matching: when two logs have the same entry at an index i, they are
//   equal up to and including i. A behavior b (IsBehavior) is a sequence of states that starts at
//   Init and takes one Next step at a time. Prove BehaviorSafe: every state of every behavior is
//   safe. Safety alone is not inductive, so the proof goes through an invariant Inv that you
//   design: a hole, outside the spec, and the four lemmas after it are MILESTONES over it. Slices:
//   s[..k] is the first k entries of s, s[i..] drops the first i, and s[i..j] is entries i to j -
//   1.
//
// GUIDE
//   Entries R1–R2, W1–W3 (a hash chain whose copy is synced from its main line): one per
//   construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used. Each MILESTONE
//   has its own short plan.

// BEGIN SPEC
const N := 3
type Node = i: int | 0 <= i < N
type Term = nat

// AppendEntries from src, the leader of term t: the entries of src's log from index prevIdx on,
// and prevTerm, src's entry just before them (0 when prevIdx == 0).
datatype Msg = AE(src: Node, t: Term, prevIdx: nat, prevTerm: Term, entries: seq<Term>)

datatype State = State(
  logs: seq<seq<Term>>,
  currentTerm: seq<Term>,
  leaderOf: map<Term, Node>,
  ghost leaderLog: map<Term, seq<Term>>,
  net: set<Msg>)

ghost predicate WF(s: State)
{
  |s.logs| == N && |s.currentTerm| == N
}

ghost predicate Init(s: State)
{
  && s.logs == [[], [], []]
  && s.currentTerm == [0, 0, 0]
  && s.leaderOf == map[]
  && s.leaderLog == map[]
  && s.net == {}
}

ghost predicate BecomeLeader(s: State, s': State, n: Node, t: Term)
{
  && WF(s)
  && t !in s.leaderOf
  && t > s.currentTerm[n]
  && s' == s.(currentTerm := s.currentTerm[n := t], leaderOf := s.leaderOf[t := n],
              leaderLog := s.leaderLog[t := s.logs[n]])
}

ghost predicate Append(s: State, s': State, n: Node)
{
  && WF(s)
  && s.currentTerm[n] in s.leaderOf && s.leaderOf[s.currentTerm[n]] == n
  && s' == s.(logs := s.logs[n := s.logs[n] + [s.currentTerm[n]]],
              leaderLog := s.leaderLog[s.currentTerm[n] := s.logs[n] + [s.currentTerm[n]]])
}

ghost predicate SendAE(s: State, s': State, n: Node, p: nat)
{
  && WF(s)
  && s.currentTerm[n] in s.leaderOf && s.leaderOf[s.currentTerm[n]] == n
  && p <= |s.logs[n]|
  && s' == s.(net := s.net + {AE(n, s.currentTerm[n], p, if p == 0 then 0 else s.logs[n][p - 1],
                                   s.logs[n][p..])})
}

ghost predicate AcceptAE(s: State, s': State, f: Node, m: Msg)
{
  && WF(s)
  && m in s.net
  && m.src != f
  && s.currentTerm[f] <= m.t
  && m.prevIdx <= |s.logs[f]|
  && (m.prevIdx == 0 || s.logs[f][m.prevIdx - 1] == m.prevTerm)
  && s' == s.(currentTerm := s.currentTerm[f := m.t],
              logs := s.logs[f := s.logs[f][..m.prevIdx] + m.entries])
}

ghost predicate Next(s: State, s': State)
{
  || (exists n: Node, t: Term :: BecomeLeader(s, s', n, t))
  || (exists n: Node :: Append(s, s', n))
  || (exists n: Node, p: nat :: SendAE(s, s', n, p))
  || (exists f: Node, m: Msg :: AcceptAE(s, s', f, m))
}

ghost predicate Safety(s: State)
{
  && WF(s)
  && forall a: Node, b: Node, i: nat ::
       i < |s.logs[a]| && i < |s.logs[b]| && s.logs[a][i] == s.logs[b][i] ==>
         s.logs[a][..i + 1] == s.logs[b][..i + 1]
}

ghost predicate IsBehavior(b: seq<State>) {
  |b| >= 1 && Init(b[0]) && forall k :: 0 <= k < |b| - 1 ==> Next(b[k], b[k + 1])
}
// END SPEC

// Every entry of l sits where the leader of its term put it: an entry of term t at index i has
// leaderLog[t] longer than i, and l's first i + 1 entries are leaderLog[t]'s.
ghost predicate AgreesWithLeader(s: State, l: seq<Term>)
{
  forall i: nat :: i < |l| ==>
    && l[i] in s.leaderLog
    && i < |s.leaderLog[l[i]]|
    && l[..i + 1] == s.leaderLog[l[i]][..i + 1]
}

// An AE in the network was sent by the leader of its term, and carries a slice of that term's
// leader log.
ghost predicate MsgOk(s: State, m: Msg)
{
  && m.t in s.leaderOf && s.leaderOf[m.t] == m.src
  && m.t in s.leaderLog
  && m.prevIdx + |m.entries| <= |s.leaderLog[m.t]|
  && m.prevTerm == (if m.prevIdx == 0 then 0 else s.leaderLog[m.t][m.prevIdx - 1])
  && m.entries == s.leaderLog[m.t][m.prevIdx..m.prevIdx + |m.entries|]
}

// MILESTONE (optional: change or delete; InitInv, AcceptStep, InvStep and InvSafe use Inv)
// The inductive invariant: what holds in every reachable state. Write its body. Its roles, one or
// more conjuncts each: shape; the maps leaderOf and leaderLog have the same keys (terms); the log
// of a node that leads its current term; what each entry of a node's log says about the entries
// before it; the same for every leader log; what an AE in net says about its sender and its
// contents.
// Checkpoints: see the SKELETON below.
ghost predicate Inv(s: State)
{
  && WF(s)
  // the terms with a leader are the terms with a leader log
  && (forall t :: t in s.leaderOf <==> t in s.leaderLog)
  // a node leading its current term holds exactly that term's leader log
  && (forall n: Node :: s.currentTerm[n] in s.leaderOf && s.leaderOf[s.currentTerm[n]] == n ==>
        s.logs[n] == s.leaderLog[s.currentTerm[n]])
  // every node log agrees with the leader logs
  && (forall n: Node :: AgreesWithLeader(s, s.logs[n]))
  // every leader log agrees with the leader logs (AcceptStep needs it)
  && (forall t :: t in s.leaderLog ==> AgreesWithLeader(s, s.leaderLog[t]))
  // every AE is a slice of its term's leader log
  && (forall m :: m in s.net ==> MsgOk(s, m))
}

// MILESTONE (optional: change or delete)
// The start state satisfies Inv.
lemma InitInv(s: State)
  requires Init(s)
  ensures Inv(s)
{
}

// MILESTONE (optional: change or delete)
// AcceptAE keeps Inv: the one step whose proof needs a line (R1, R2, W1).
lemma AcceptStep(s: State, s': State, f: Node, m: Msg)
  requires Inv(s) && AcceptAE(s, s', f, m)
  ensures Inv(s')
{
  // WHY: the consistency check makes f's first prevIdx entries the leader log's, so the new log
  // is a prefix of the leader log. Named as one, every agreement fact comes from that log.
  assert s'.logs[f] == s.leaderLog[m.t][..m.prevIdx + |m.entries|];
}

lemma BecomeLeaderStep(s: State, s': State, n: Node, t: Term)
  requires Inv(s) && BecomeLeader(s, s', n, t)
  ensures Inv(s')
{
}

lemma AppendStep(s: State, s': State, n: Node)
  requires Inv(s) && Append(s, s', n)
  ensures Inv(s')
{
}

lemma SendStep(s: State, s': State, n: Node, p: nat)
  requires Inv(s) && SendAE(s, s', n, p)
  ensures Inv(s')
{
}

// MILESTONE (optional: change or delete)
// One step keeps Inv: split Next into its four steps, one lemma per step (W2).
lemma InvStep(s: State, s': State)
  requires Inv(s) && Next(s, s')
  ensures Inv(s')
{
  // WHY: all four steps in this one proof run out of resource; one lemma per step does not.
  if exists n: Node, t: Term :: BecomeLeader(s, s', n, t) {
    var n: Node, t: Term :| BecomeLeader(s, s', n, t);
    BecomeLeaderStep(s, s', n, t);
  } else if exists n: Node :: Append(s, s', n) {
    var n: Node :| Append(s, s', n);
    AppendStep(s, s', n);
  } else if exists n: Node, p: nat :: SendAE(s, s', n, p) {
    var n: Node, p: nat :| SendAE(s, s', n, p);
    SendStep(s, s', n, p);
  } else {
    var f: Node, m: Msg :| AcceptAE(s, s', f, m);
    AcceptStep(s, s', f, m);
  }
}

// MILESTONE (optional: change or delete)
// Inv gives log matching.
lemma InvSafe(s: State)
  requires Inv(s)
  ensures Safety(s)
{
}

// E107's InvAt: Inv at every index of a behavior, by induction on k.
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

/* SKELETON · BehaviorSafe
  Safety is about one state, and one AcceptAE step can break it from a safe state (an AE in net
  that Safety says nothing about can bring any entries). So prove an invariant of every reachable
  state, its three obligations, and carry it along the behavior. The milestones above are that
  plan: prove them first, or your own versions of them.
  1. Inv. The roles, in an order that keeps the body well-formed (a map lookup m[k] needs k in m
     from a conjunct before it):
       shape: WF;
       the maps leaderOf and leaderLog (only leaderLog is ghost) have the same keys, the terms;
       a node that leads its current term: what is its log?
       every node log: what each entry, of term t at index i, says about the entries up to i,
       through leaderLog[t]. Write it as a predicate of (s, l) for any log l (W1's Before is
       the guide's version): the next role uses it again;                                  W3
       every leader log: the same predicate;
       every AE in net: who sent it, and where its prevTerm and entries come from (the sender's
       log was its term's leader log when it sent them, and a leader log only grows).
  2. InitInv: once Inv is right there is nothing to write.
  3. AcceptStep. The consistency check and the predicate of step 1 (for f's log and for the
     leader log) make f's first p = m.prevIdx entries those of the leader log of m.t. The
     verifier proves that when asked, but does not ask itself, and the new log stays a term it
     knows nothing about. So say it, as one sequence equation: the new log is a prefix of that
     leader log (asserting only the kept prefix works too), and every fact about the new log
     follows.                                                                        R1, R2, W1
  4. One lemma per other step, BecomeLeader, Append and SendAE, each with requires Inv(s) and
     that step and ensures Inv(s'). Once Inv is right their bodies are empty.
  5. InvStep: split Next into its four steps (M127's R3), name each step's parameters with :|,
     and call that step's lemma.                                                             W2
  6. InvSafe: once Inv is right there is nothing to write.                                   W3
  7. Your own InvAt(b, k): Inv at index k of a behavior, by induction on k, exactly E107's.
     Then BehaviorSafe is one forall statement with an ensures, calling InvAt and InvSafe.
  Checkpoints (each one change to a working proof).
  - The stub as given (Inv still `true`, empty bodies): four errors, all "a postcondition could
    not be proved on this return path": three at InvSafe (related locations: the two halves of
    WF, and the forall of Safety) and one at BehaviorSafe. InitInv, AcceptStep and InvStep
    already verify, because any lemma about `true` does: they are not done until Inv is.
  - A missing role shows as "a postcondition could not be proved on this return path" at the
    lemma of the step it breaks, with a related location at the conjunct of Inv that fails in
    the next state:
      without "same terms": "element might not be in domain" inside Inv (the current-leader
      conjunct reads leaderLog at a term known only to be in leaderOf), BecomeLeader's lemma
      twice (both agreement conjuncts: the new term may already have entries) and SendAE's
      once (the AE conjunct);
      without "current leader": Append's lemma three times (both agreement conjuncts and the AE
      conjunct) and SendAE's once (the AE conjunct);
      without "every leader log agrees": two errors in AcceptStep, at the node-log agreement
      conjunct and "assertion might not hold" at step 3's equation;
      without the sender part of the AE role: one error in AcceptStep, related location the
      current-leader conjunct (f might be the leader of m.t, and its log would shrink);
      without prevTerm or entries in the AE role: "assertion might not hold" at step 3's
      equation, once.
  - Without step 3's equation: one error in AcceptStep, related location the node-log
    agreement conjunct.
  - InvStep with an empty body, or without the AcceptStep call: "Verification out of resource
    (InvStep)". Write one lemma per step and call it (W2).
  - BehaviorSafe empty: one error, "a postcondition could not be proved on this return path".
*/

// BEGIN SPEC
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

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Log matching holds because an entry of term t can only have come from t's leader, and that
    leader's log only grows while it leads. So tie every entry to the leader log of its term:
    a log l "agrees" when each entry l[i] == t has l up to i equal to leaderLog[t] up to i (W1's
    Before ties each value to what came before it in the same way). An AE is a slice of its
    term's leader log. AcceptStep is then W1, with the leader log for main (R1).
H2. Inv: WF; t in leaderOf <==> t in leaderLog; a node n leading currentTerm[n] has
    logs[n] == leaderLog[currentTerm[n]]; AgreesWithLeader(s, l) for every node log and every
    leader log; every AE m in net has leaderOf[m.t] == m.src, prevTerm the leader log's entry at
    prevIdx - 1 (0 when prevIdx == 0), and entries the leader log's slice from prevIdx on.
    AcceptStep: the new log is leaderLog[m.t] up to prevIdx + |entries|. InvStep: W2, with empty
    lemmas for BecomeLeader, Append and SendAE. InvSafe and InitInv: empty.
H3. ghost predicate AgreesWithLeader(s: State, l: seq<Term>) {
      forall i: nat :: i < |l| ==> && l[i] in s.leaderLog && i < |s.leaderLog[l[i]]|
                                   && l[..i + 1] == s.leaderLog[l[i]][..i + 1] }
    AE conjunct, for m in s.net: m.t in s.leaderOf && s.leaderOf[m.t] == m.src
      && m.t in s.leaderLog && m.prevIdx + |m.entries| <= |s.leaderLog[m.t]|
      && m.prevTerm == (if m.prevIdx == 0 then 0 else s.leaderLog[m.t][m.prevIdx - 1])
      && m.entries == s.leaderLog[m.t][m.prevIdx..m.prevIdx + |m.entries|]
    AcceptStep:  assert s'.logs[f] == s.leaderLog[m.t][..m.prevIdx + |m.entries|];
*/
