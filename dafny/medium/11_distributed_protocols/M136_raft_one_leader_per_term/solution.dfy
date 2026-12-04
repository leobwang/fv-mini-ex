// M136 | Raft-lite election safety | 15-20 min | state machine, set network, forall-exists invariant, carrying a witness, forall statement, assign such that, majority quorums, set cardinality
// GOAL
//   Raft's leader election, cut down to votes, on N = 3 nodes (ids 0, 1, 2). A term is an election
//   round, a nat. voted[v] is node v's ballot: a map from a term to the candidate v voted for in
//   that term (a term not in the map: no vote yet). The network net is the set of every message
//   ever sent: a send adds to it and a receive never removes, so messages may be lost (never
//   received), duplicated (received again) or reordered. leaders is a ghost set of Leader(c, t):
//   node c won term t. Init: empty ballots, empty net, no leaders. Campaign(c, t): c sends
//   RequestVote(c, t), for any term. GrantVote(v, m): v receives a RequestVote m and, if it has not
//   voted in m.term, records the vote and sends Vote(v, m.cand, m.term). BecomeLeader(c, t, q): q
//   is a set of nodes with Elected(s, q, c, t): q is a majority, 2 * |q| > N (|q| is the number of
//   members), and every member v of q sent Vote(v, c, t); then Leader(c, t) joins leaders. Next is
//   one step of any of the three kinds. Safety: two leaders of the same term are the same node. The
//   inductive invariant Inv is frozen: WF (voted has one ballot per node, |voted| == N), every Vote
//   in net is the voter's recorded vote, and every leader has some quorum q with
//   Elected(s, q, c, t). InitInv and SubsetCard (a subset is no larger than its superset) are
//   proved. Prove InvStep (Inv is kept by every Next step) and InvSafe (Inv ==> Safety). A
//   leader's quorum sits under an exists inside a forall: the verifier neither carries it to the
//   next state nor invents it by itself; you supply it.
//
// GUIDE
//   Entries R1–R3, W1–W2: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each lemma below with a hole has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
const N := 3
type Node = i: int | 0 <= i < N

datatype Msg = RequestVote(cand: Node, term: nat) | Vote(voter: Node, cand: Node, term: nat)

datatype Leader = Leader(cand: Node, term: nat)

datatype State = State(voted: seq<map<nat, Node>>, net: set<Msg>, leaders: set<Leader>)

ghost predicate WF(s: State)
{
  |s.voted| == N
}

ghost predicate IsMajority(q: set<Node>) { 2 * |q| > N }

lemma SubsetCard<T>(a: set<T>, b: set<T>)
  requires a <= b
  ensures |a| <= |b|
{
  if a != {} {
    var x :| x in a;
    SubsetCard(a - {x}, b - {x});
  }
}

// Quorum q elected candidate c in term t:
ghost predicate Elected(s: State, q: set<Node>, c: Node, t: nat)
{
  // q is a majority
  && IsMajority(q)
  // every member of q voted for c in term t
  && (forall v :: v in q ==> Vote(v, c, t) in s.net)
}

ghost predicate Init(s: State)
{
  s.voted == [map[], map[], map[]] && s.net == {} && s.leaders == {}
}

ghost predicate Campaign(s: State, s': State, c: Node, t: nat)
{
  && WF(s)
  && s' == s.(net := s.net + {RequestVote(c, t)})
}

ghost predicate GrantVote(s: State, s': State, v: Node, m: Msg)
{
  && WF(s)
  && m in s.net
  && m.RequestVote?
  && m.term !in s.voted[v]
  && var ballot: map<nat, Node> := s.voted[v][m.term := m.cand];
     s' == s.(voted := s.voted[v := ballot], net := s.net + {Vote(v, m.cand, m.term)})
}

ghost predicate BecomeLeader(s: State, s': State, c: Node, t: nat, q: set<Node>)
{
  && WF(s)
  && Elected(s, q, c, t)
  && s' == s.(leaders := s.leaders + {Leader(c, t)})
}

ghost predicate Next(s: State, s': State)
{
  || (exists c: Node, t: nat :: Campaign(s, s', c, t))
  || (exists v: Node, m: Msg :: GrantVote(s, s', v, m))
  || (exists c: Node, t: nat, q: set<Node> :: BecomeLeader(s, s', c, t, q))
}

ghost predicate Safety(s: State)
{
  && WF(s)
  && forall l1: Leader, l2: Leader :: l1 in s.leaders && l2 in s.leaders && l1.term == l2.term ==> l1.cand == l2.cand
}

ghost predicate Inv(s: State)
{
  && WF(s)
  // vote once per term: every Vote in the network is the voter's recorded vote for that term
  && (forall v: Node, c: Node, t: nat :: Vote(v, c, t) in s.net ==> t in s.voted[v] && s.voted[v][t] == c)
  // every leader was elected by some majority
  && (forall l: Leader :: l in s.leaders ==> exists q: set<Node> :: Elected(s, q, l.cand, l.term))
}

lemma InitInv(s: State)
  requires Init(s)
  ensures Inv(s)
{
}
// END SPEC

/* SKELETON · InvStep
  WF and the vote conjunct of Inv need nothing: the verifier checks them by itself. The work is
  the leader conjunct.
  1. Old leaders keep their quorums: net only grows, so the votes that elected them are still
     there. The verifier does not move an exists from s to s' by itself. Write a forall statement
     over the leaders of s whose ensures is the exists at s':
       forall l: Leader | l in s.leaders ensures exists q: set<Node> :: Elected(s', q, l.cand, l.term)
     In its body, name the old quorum with :| and assert Elected of the NEXT state at it.  R1, W1
  2. Only BecomeLeader adds a leader. Split on that step alone (the other two need no branch):
       if exists c: Node, t: nat, q: set<Node> :: BecomeLeader(s, s', c, t, q) { … }
     name its parameters with :| inside, and assert Elected of the next state at the step's own
     quorum q (s', not s).                                                                 R2, W1
  Checkpoints. Empty body: "a postcondition could not be proved on this return path", related
  location "this proposition could not be proved" at the "every leader was elected" conjunct of Inv
  (one error). Step 1 without step 2: the same error, at the lemma's opening brace. Step 2 without
  step 1, or step 2's if with no assert inside: the same error, reported at the if line. Step 1 with
  no assert in its body: "possible violation of postcondition of forall statement" at its ensures
  line. Step 1 without its ensures: the warning "the conclusion of the body of this forall statement
  will not be known outside the forall statement" (warnings fail the check) and the postcondition
  error at the if line. Step 2's assert at s (Elected(s, q, c, t)): the postcondition error at the
  if line. Step 2's :| before the if, with no if: "cannot establish the existence of LHS values that
  satisfy the such-that predicate" and two "assertion might not hold" (one per conjunct of Elected).
*/

// BEGIN SPEC
lemma InvStep(s: State, s': State)
  requires Inv(s) && Next(s, s')
  ensures Inv(s')
// END SPEC
{
  // WHY: the old quorum still works at s' (net only grows), but the exists at s' needs the term
  // Elected(s', q, …) in the proof; the assert puts it there.
  forall l: Leader | l in s.leaders
    ensures exists q: set<Node> :: Elected(s', q, l.cand, l.term)
  {
    var q: set<Node> :| Elected(s, q, l.cand, l.term);
    assert Elected(s', q, l.cand, l.term);
  }
  if exists c: Node, t: nat, q: set<Node> :: BecomeLeader(s, s', c, t, q) {
    var c: Node, t: nat, q: set<Node> :| BecomeLeader(s, s', c, t, q);
    // WHY: Elected(s, q, c, t) is already known from the step; the goal is about s'.
    assert Elected(s', q, c, t);
  }
}

/* SKELETON · InvSafe
  1. Take two leaders of the same term with a forall statement:
       forall l1: Leader, l2: Leader | l1 in s.leaders && l2 in s.leaders && l1.term == l2.term
         ensures l1.cand == l2.cand { … }                                                       W2
  2. In its body, name each leader's quorum with :|, as var q1: set<Node> :| …. With the union
     call of step 3 the type may be left out, but write it: an untyped :| can be inferred as
     set<int> (see Traps).                                                                  W2
  3. The two quorums are majorities of 3 nodes, so they share a node (E110): call SubsetCard on
     their union and the set of all nodes {0, 1, 2}. Nothing more: the verifier then finds the
     shared node n, and the vote conjunct of Inv gives voted[n][t] == l1.cand and == l2.cand.  R3
  Checkpoints. Empty body: "a postcondition could not be proved on this return path", related
  location the forall line of Safety (one error). Steps 1-2 without step 3, or step 3 as two
  calls (SubsetCard(q1, {0, 1, 2}) and SubsetCard(q2, {0, 1, 2})): "possible violation of
  postcondition of forall statement" at the ensures l1.cand == l2.cand line. The forall
  statement without its ensures: the "conclusion of the body of this forall statement" warning
  and the postcondition error.
*/

// BEGIN SPEC
lemma InvSafe(s: State)
  requires Inv(s)
  ensures Safety(s)
// END SPEC
{
  forall l1: Leader, l2: Leader | l1 in s.leaders && l2 in s.leaders && l1.term == l2.term
    ensures l1.cand == l2.cand
  {
    var q1: set<Node> :| Elected(s, q1, l1.cand, l1.term);
    var q2: set<Node> :| Elected(s, q2, l2.cand, l2.term);
    // WHY: bound the union, not each quorum: only |q1 + q2| <= 3 forces a shared voter.
    SubsetCard(q1 + q2, {0, 1, 2});
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. InvStep is W1: carry every old leader's quorum to s' with a forall statement (R1), then give
    the new leader of a BecomeLeader step its quorum (R2). InvSafe is W2: two leaders of one term,
    their two quorums, and the union bound of R3.
H2. InvStep: the forall body is :| then assert at s'; the branch is
    if exists … BecomeLeader … { :| ; assert Elected(s', q, c, t); }. InvSafe: forall statement
    over l1, l2; name q1, q2; SubsetCard(q1 + q2, {0, 1, 2}).
H3. InvStep:  forall l: Leader | l in s.leaders
                ensures exists q: set<Node> :: Elected(s', q, l.cand, l.term)
              {
                var q: set<Node> :| Elected(s, q, l.cand, l.term);
                assert Elected(s', q, l.cand, l.term);
              }
              if exists c: Node, t: nat, q: set<Node> :: BecomeLeader(s, s', c, t, q) { … }
    InvSafe:  inside the forall statement:
                var q1: set<Node> :| Elected(s, q1, l1.cand, l1.term);
                var q2: set<Node> :| Elected(s, q2, l2.cand, l2.term);
                SubsetCard(q1 + q2, {0, 1, 2});
*/
