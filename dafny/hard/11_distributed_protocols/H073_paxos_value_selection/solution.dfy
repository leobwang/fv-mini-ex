// H073 | Paxos picks a safe value | 30-45 min | nested quantifiers, forall statement, exists witness, lemma returns, case split on exists, quantifier instantiation, quorum intersection, set cardinality, Paxos
// GOAL
//   The step of single-decree Paxos that makes it safe: the value a proposer picks. N = 3
//   acceptors, the ids 0, 1, 2 (Node); a ballot is a nat, a value an int. A vote (a, k, w) says
//   acceptor a voted value w at ballot k. A State has votes, the set of every vote cast so far,
//   and maxBal[a], the highest ballot acceptor a has promised: it will never vote below it. A
//   majority q is a set of acceptors with 2 * |q| > N (|q| is its size). WF(s) (well formed):
//   |s.maxBal| == N. Blocks(s, a, bb, w): WF(s), a has promised a ballot above bb, and a did not
//   vote w at bb, so it never will. NoneChoosable(s, bb, w): every majority contains such a
//   blocker, so no majority can ever vote w at bb (w is never chosen at bb). SafeAt(s, b, v):
//   NoneChoosable(s, bb, w) for every ballot bb < b and every value w != v. History(s), given as
//   a hypothesis, is what every reachable Paxos state satisfies: WF(s), two votes at one ballot
//   carry one value, and every vote (a, k, w) is SafeAt(s, k, w). In phase 1 of ballot b, a
//   majority q whose members have all promised b (maxBal >= b) reports their votes below b
//   (Reported). Picked(s, q, b, v) is the proposer's rule: any v when q reports no vote, else v is
//   the value of a reported vote at the highest reported ballot (Highest). Prove ValueSelection:
//   such a v is SafeAt(s, b, v), so a vote (a, b, v) meets the SafeAt part of History. (Keeping
//   all of History also needs every vote at b to carry v, one proposer per ballot, and a voter
//   that keeps its promise, maxBal[a] <= b; this model leaves both to the protocol.) SubsetCard
//   (a subset is no larger than its superset) is given, proved. Everything is ghost: you write
//   proofs only, and may add helper lemmas outside the spec. The milestones below the spec are
//   optional.
//
// GUIDE
//   Entries R1–R5, W1–W2: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used.

/* SKELETON · ValueSelection
  1. SafeAt(s, b, v) is a forall over a ballot bb and a value w. Prove it with a forall statement
     over bb: Ballot, w: Value with bb < b and w != v, whose body calls a lemma for that one
     pair: the milestone SafeAtOne.                                                          R3
  2. QuorumsIntersect (milestone): two majorities share an acceptor. SubsetCard on the union
     and the set of all acceptors, then name a shared one with :| (E110).                     R1
  3. QuorumBlocks (milestone): if every member of one majority q blocks (bb, w), then every
     majority Q has a blocker. NoneChoosable is a forall over Q whose body is an exists: a
     forall statement over Q, and in its body a call of QuorumsIntersect names the witness.
                                                                                     R2, R3, W1
  4. SafeAtOne (milestone): fix bb < b and w != v. Picked has two cases, and q's highest
     reported ballot k (if any) splits the second one by where bb lies:
       bb < k: the reported vote at k is in History. What does History say about it, and why
         does that already cover (bb, w)? Nothing to write.
       bb > k, bb == k, or nothing reported: no member of q voted (bb, w). Why not, in each of
         the three? Then every member of q blocks (bb, w) (it promised b > bb), and QuorumBlocks
         finishes.
     One `if exists` on "a highest reported vote at a ballot above bb" separates the first case
     from the other three. In the else branch, a forall statement over the members of q proves
     Blocks for each; its body needs one line that mentions Reported at (bb, w).   R4, R5, W2
  Checkpoints, each a step deleted from the solution (one error each unless counted).
  The empty body of ValueSelection: "a postcondition could not be proved on this return path",
  related locations ensures SafeAt(s, b, v) and the forall line of SafeAt. Step 1's forall
  statement with an empty body: "possible violation of postcondition of forall statement",
  related location the forall line of NoneChoosable.
  QuorumsIntersect without SubsetCard, or with SubsetCard on q1 and on q2 separately: "cannot
  establish the existence of LHS values that satisfy the such-that predicate".
  QuorumBlocks with an empty body: the postcondition error, related location the forall line of
  NoneChoosable. Its forall statement without the call: "possible violation of postcondition of
  forall statement" at its ensures.
  SafeAtOne with an empty body: the postcondition error, related location the forall line of
  NoneChoosable. Without the forall statement: "a precondition for this call could not be
  proved" at QuorumBlocks, related location its requires. The forall statement with an empty
  body: "possible violation of postcondition of forall statement", related location the
  (a, bb, w) !in s.votes conjunct of Blocks. `assert (a, bb, w) !in s.votes;` as the body
  instead: "assertion might not hold". The else branch alone, with no if (so also when bb < k):
  "assertion might not hold" at the line that mentions Reported. The if without "bb < k" (so
  its empty branch also takes bb >= k): the postcondition error at the `if exists` line. The
  else branch without the QuorumBlocks call: the postcondition error at `} else {`.
*/

// BEGIN SPEC
const N := 3
type Node = i: int | 0 <= i < N
type Ballot = nat
type Value = int

// (a, k, w): acceptor a voted value w at ballot k
type Vote = (Node, Ballot, Value)

datatype State = State(maxBal: seq<nat>, votes: set<Vote>)

ghost predicate WF(s: State)
{
  |s.maxBal| == N
}

ghost predicate IsMajority(q: set<Node>)
{
  2 * |q| > N
}

lemma SubsetCard<T>(a: set<T>, b: set<T>)
  requires a <= b
  ensures |a| <= |b|
{
  if a != {} {
    var x :| x in a;
    SubsetCard(a - {x}, b - {x});
  }
}

// a has promised a ballot above bb and did not vote w at bb, so it never will
ghost predicate Blocks(s: State, a: Node, bb: Ballot, w: Value)
{
  && WF(s)
  && s.maxBal[a] > bb
  && (a, bb, w) !in s.votes
}

// every majority contains a blocker of (bb, w): no majority can ever vote w at ballot bb
ghost predicate NoneChoosable(s: State, bb: Ballot, w: Value)
{
  forall Q: set<Node> :: IsMajority(Q) ==> exists a: Node :: a in Q && Blocks(s, a, bb, w)
}

// no value other than v is, or ever will be, chosen at a ballot below b
ghost predicate SafeAt(s: State, b: Ballot, v: Value)
{
  forall bb: Ballot, w: Value :: bb < b && w != v ==> NoneChoosable(s, bb, w)
}

// what every reachable Paxos state satisfies
ghost predicate History(s: State)
{
  && WF(s)
  // one value per ballot: two votes at the same ballot carry the same value
  && (forall a1: Node, a2: Node, k: Ballot, w1: Value, w2: Value ::
        (a1, k, w1) in s.votes && (a2, k, w2) in s.votes ==> w1 == w2)
  // every vote was safe at its ballot
  && (forall a: Node, k: Ballot, w: Value :: (a, k, w) in s.votes ==> SafeAt(s, k, w))
}

// in phase 1 of ballot b, member a of q reports its vote (a, k, w) at a ballot k below b
ghost predicate Reported(s: State, q: set<Node>, b: Ballot, a: Node, k: Ballot, w: Value)
{
  a in q && (a, k, w) in s.votes && k < b
}

// no ballot q reports is above k
ghost predicate Highest(s: State, q: set<Node>, b: Ballot, k: Ballot)
{
  forall a: Node, k': Ballot, w: Value :: Reported(s, q, b, a, k', w) ==> k' <= k
}

// the proposer's rule: any v when q reports nothing, else the value of a highest reported vote
ghost predicate Picked(s: State, q: set<Node>, b: Ballot, v: Value)
{
  || (forall a: Node, k: Ballot, w: Value :: !Reported(s, q, b, a, k, w))
  || (exists a: Node, k: Ballot :: Reported(s, q, b, a, k, v) && Highest(s, q, b, k))
}

lemma ValueSelection(s: State, q: set<Node>, b: Ballot, v: Value)
  requires History(s)
  requires IsMajority(q)
  requires forall a: Node :: a in q ==> s.maxBal[a] >= b
  requires Picked(s, q, b, v)
  ensures SafeAt(s, b, v)
// END SPEC
{
  forall bb: Ballot, w: Value | bb < b && w != v
    ensures NoneChoosable(s, bb, w)
  {
    SafeAtOne(s, q, b, v, bb, w);
  }
}

// MILESTONE (optional: change or delete)
// Two majorities of the 3 acceptors share one; return it (E110).
lemma QuorumsIntersect(q1: set<Node>, q2: set<Node>) returns (n: Node)
  requires IsMajority(q1) && IsMajority(q2)
  ensures n in q1 && n in q2
{
  SubsetCard(q1 + q2, {0, 1, 2});
  n :| n in q1 && n in q2;
}

// MILESTONE (optional: change or delete)
// A majority made only of blockers of (bb, w) leaves (bb, w) unchoosable: every other majority
// meets it, and the shared acceptor is a blocker.
lemma QuorumBlocks(s: State, q: set<Node>, bb: Ballot, w: Value)
  requires IsMajority(q)
  requires forall a: Node :: a in q ==> Blocks(s, a, bb, w)
  ensures NoneChoosable(s, bb, w)
{
  forall Q: set<Node> | IsMajority(Q)
    ensures exists a: Node :: a in Q && Blocks(s, a, bb, w)
  {
    // WHY: the verifier never invents the witness; the call puts a shared acceptor n in.
    var n := QuorumsIntersect(q, Q);
  }
}

// MILESTONE (optional: change or delete)
// ValueSelection for one pair (bb, w): the case split on the highest reported ballot.
lemma SafeAtOne(s: State, q: set<Node>, b: Ballot, v: Value, bb: Ballot, w: Value)
  requires History(s)
  requires IsMajority(q)
  requires forall a: Node :: a in q ==> s.maxBal[a] >= b
  requires Picked(s, q, b, v)
  requires bb < b && w != v
  ensures NoneChoosable(s, bb, w)
{
  if exists a: Node, k: Ballot :: Reported(s, q, b, a, k, v) && Highest(s, q, b, k) && bb < k {
    // WHY: that reported vote (a, k, v) is SafeAt(s, k, v) by History, and bb < k, w != v.
  } else {
    // No reports, or the highest is at k <= bb: a vote (a, bb, w) by a member of q would be a
    // report at bb, so bb <= k, so bb == k and w == v (one value per ballot).
    forall a: Node | a in q
      ensures Blocks(s, a, bb, w)
    {
      // WHY: Highest and Picked are foralls over Reported; this mention makes them fire.
      assert !Reported(s, q, b, a, bb, w);
    }
    QuorumBlocks(s, q, bb, w);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Work one pair (bb, w) at a time (R3), and reduce "no majority can vote (bb, w)" to "every
    member of q blocks it" (W1: a majority of blockers meets every majority). Then the case
    analysis on bb against q's highest reported ballot k is the whole proof (W2).
H2. bb < k: History says the reported vote (a, k, v) is SafeAt(s, k, v), which is
    NoneChoosable(s, bb, w) for bb < k and w != v; the verifier finds that by itself. Otherwise
    a vote (a, bb, w) by a member a of q would be a reported vote: above k contradicts Highest,
    at k it contradicts one value per ballot (w != v), and with no reports it contradicts
    Picked. The verifier sees each contradiction once Reported(s, q, b, a, bb, w) is mentioned
    (R4, R5).
H3. SafeAtOne:  if exists a: Node, k: Ballot :: Reported(s, q, b, a, k, v) && Highest(s, q, b, k)
                                            && bb < k { }
    else: a forall statement over the members a of q with ensures Blocks(s, a, bb, w) and the
    body  assert !Reported(s, q, b, a, bb, w);  then  QuorumBlocks(s, q, bb, w);
    QuorumBlocks: a forall statement over the majorities Q whose body is
    var n := QuorumsIntersect(q, Q);
*/
