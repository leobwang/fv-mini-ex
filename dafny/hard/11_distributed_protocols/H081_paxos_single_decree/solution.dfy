// H081 | Single-decree Paxos agreement | 60-90 min | state machine, set network, Paxos, inductive invariant design, Option, forall statement, exists case split, quantifier instantiation, quorum intersection, behavior induction [R45]
// GOAL
//   Single-decree Paxos with N = 3 acceptors, the ids 0, 1, 2 (Node). A ballot is a nat, a value an
//   int, and a vote Vote(k, w) is "value w at ballot k". An Option<T> (defined below, as Dafny here
//   has no standard library) is None or Some(val). Acceptor a keeps maxBal[a], the highest ballot
//   it has promised or voted at (it never votes below it), and lastVote[a], its vote at its
//   highest ballot so far (None before its first vote). Messages: OneB(a, b, r) (phase 1b: a promises ballot b and
//   reports r = its lastVote), TwoA(b, v) (phase 2a: the proposal of value v at ballot b) and
//   TwoB(a, b, v) (phase 2b: a voted v at b). net is the set of every message ever sent: a send
//   adds to it and a receive never removes, so messages may be lost (never received), duplicated
//   (received again) or reordered. WF(s): maxBal and lastVote have one entry per acceptor. Init:
//   every maxBal 0, every lastVote None, net empty. Steps (Next is one step of any kind):
//   Promise(a, b) for b > maxBal[a] raises maxBal[a] to b and sends OneB(a, b, lastVote[a]); phase
//   1a is left out, so an acceptor may promise any higher ballot at any time. Propose(b, v, q, r):
//   a majority q (IsMajority: 2 * |q| > N) has sent OneB(a, b, r[a]) for each a in q (Promised; r
//   is a seq indexed by acceptor), v obeys the max-vote rule (MaxVoteRule: any v when no member of
//   q reported a vote, else the value of a report at the highest reported ballot, HighestAt), and
//   no proposal for b was sent before (one proposer owns each ballot); it sends TwoA(b, v).
//   Accept(a, m) for a sent TwoA m with m.bal >= maxBal[a] sets maxBal[a] to m.bal and lastVote[a]
//   to that vote, and sends TwoB. Crash-stop means a node just takes no steps, so there is no crash
//   step. Chosen(s, b, v): some majority q sent TwoB(a, b, v) for every a in q (AcceptedBy).
//   Safety: two chosen values are equal, at any ballots. A behavior b (a seq of states) has
//   IsBehavior(b): Init at b[0] and Next between neighbours. Prove Agreement: every state of every
//   behavior is safe. Safety is not inductive: you design the inductive invariant Inv (its body is
//   the hole) and prove the three obligations InitInv (Init ==> Inv), InvStep (Inv before a Next
//   step ==> Inv after it) and InvSafe (Inv ==> Safety), given as milestones. Blocks, NoneChoosable
//   and SafeAt (H073's definitions over this state, a vote being a TwoB message in net) and H073's
//   QuorumsIntersect and QuorumBlocks are given, proved, below the spec. SubsetCard (a subset is no
//   larger than its superset) is given, proved. Everything is ghost: you write proofs only, and may
//   add helper lemmas outside the spec. The milestones are optional.
//
// GUIDE
//   Entries R1–R5, W1–W2: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each declaration below with a hole has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
const N := 3
type Node = i: int | 0 <= i < N
type Ballot = nat
type Value = int

datatype Option<T> = None | Some(val: T)

// value val at ballot bal
datatype Vote = Vote(bal: Ballot, val: Value)

datatype Msg =
  | OneB(src: Node, bal: Ballot, last: Option<Vote>)   // phase 1b: src promises bal, reports last
  | TwoA(bal: Ballot, val: Value)                       // phase 2a: the proposal of ballot bal
  | TwoB(src: Node, bal: Ballot, val: Value)            // phase 2b: src voted val at bal

datatype State = State(maxBal: seq<nat>, lastVote: seq<Option<Vote>>, net: set<Msg>)

ghost predicate WF(s: State)
{
  |s.maxBal| == N && |s.lastVote| == N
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

ghost predicate Init(s: State)
{
  && s.maxBal == [0, 0, 0]
  && s.lastVote == [None, None, None]
  && s.net == {}
}

ghost predicate Promise(s: State, s': State, a: Node, b: Ballot)
{
  && WF(s)
  && b > s.maxBal[a]
  && s' == s.(maxBal := s.maxBal[a := b], net := s.net + {OneB(a, b, s.lastVote[a])})
}

// every member a of q sent the promise OneB(a, b, r[a])
ghost predicate Promised(s: State, q: set<Node>, b: Ballot, r: seq<Option<Vote>>)
{
  |r| == N && forall a: Node :: a in q ==> OneB(a, b, r[a]) in s.net
}

// no vote reported by a member of q has a ballot above k
ghost predicate HighestAt(q: set<Node>, r: seq<Option<Vote>>, k: Ballot)
{
  |r| == N && forall a: Node, k': Ballot, w: Value :: a in q && r[a] == Some(Vote(k', w)) ==> k' <= k
}

// the max-vote rule: any v when q reported no vote, else the value of a highest reported vote
ghost predicate MaxVoteRule(q: set<Node>, r: seq<Option<Vote>>, v: Value)
{
  && |r| == N
  && (|| (forall a: Node :: a in q ==> r[a] == None)
      || (exists a: Node, k: Ballot :: a in q && r[a] == Some(Vote(k, v)) && HighestAt(q, r, k)))
}

ghost predicate Propose(s: State, s': State, b: Ballot, v: Value, q: set<Node>, r: seq<Option<Vote>>)
{
  && WF(s)
  && IsMajority(q)
  && Promised(s, q, b, r)
  && MaxVoteRule(q, r, v)
  && (forall w: Value :: TwoA(b, w) !in s.net)
  && s' == s.(net := s.net + {TwoA(b, v)})
}

ghost predicate Accept(s: State, s': State, a: Node, m: Msg)
{
  && WF(s)
  && m in s.net
  && m.TwoA?
  && m.bal >= s.maxBal[a]
  && s' == s.(maxBal := s.maxBal[a := m.bal],
              lastVote := s.lastVote[a := Some(Vote(m.bal, m.val))],
              net := s.net + {TwoB(a, m.bal, m.val)})
}

ghost predicate Next(s: State, s': State)
{
  || (exists a: Node, b: Ballot :: Promise(s, s', a, b))
  || (exists b: Ballot, v: Value, q: set<Node>, r: seq<Option<Vote>> :: Propose(s, s', b, v, q, r))
  || (exists a: Node, m: Msg :: Accept(s, s', a, m))
}

// every member of q voted v at ballot b
ghost predicate AcceptedBy(s: State, q: set<Node>, b: Ballot, v: Value)
{
  forall a: Node :: a in q ==> TwoB(a, b, v) in s.net
}

ghost predicate Chosen(s: State, b: Ballot, v: Value)
{
  exists q: set<Node> :: IsMajority(q) && AcceptedBy(s, q, b, v)
}

ghost predicate Safety(s: State)
{
  && WF(s)
  && forall b1: Ballot, v1: Value, b2: Ballot, v2: Value ::
       Chosen(s, b1, v1) && Chosen(s, b2, v2) ==> v1 == v2
}

ghost predicate IsBehavior(b: seq<State>)
{
  && |b| >= 1
  && Init(b[0])
  && forall k :: 0 <= k < |b| - 1 ==> Next(b[k], b[k + 1])
}
// END SPEC

// GIVEN (H073's definitions over this state; use, change or delete)
// a has promised a ballot above bb and did not vote w at bb, so it never will
ghost predicate Blocks(s: State, a: Node, bb: Ballot, w: Value)
{
  && WF(s)
  && s.maxBal[a] > bb
  && TwoB(a, bb, w) !in s.net
}

// every majority contains a blocker of (bb, w): w is never chosen at bb
ghost predicate NoneChoosable(s: State, bb: Ballot, w: Value)
{
  forall Q: set<Node> :: IsMajority(Q) ==> exists a: Node :: a in Q && Blocks(s, a, bb, w)
}

// no value other than v is, or ever will be, chosen at a ballot below b
ghost predicate SafeAt(s: State, b: Ballot, v: Value)
{
  forall bb: Ballot, w: Value :: bb < b && w != v ==> NoneChoosable(s, bb, w)
}

// GIVEN (H073's milestones, proved)
lemma QuorumsIntersect(q1: set<Node>, q2: set<Node>) returns (n: Node)
  requires IsMajority(q1) && IsMajority(q2)
  ensures n in q1 && n in q2
{
  SubsetCard(q1 + q2, {0, 1, 2});
  n :| n in q1 && n in q2;
}

lemma QuorumBlocks(s: State, q: set<Node>, bb: Ballot, w: Value)
  requires IsMajority(q)
  requires forall a: Node :: a in q ==> Blocks(s, a, bb, w)
  ensures NoneChoosable(s, bb, w)
{
  forall Q: set<Node> | IsMajority(Q)
    ensures exists a: Node :: a in Q && Blocks(s, a, bb, w)
  {
    var n := QuorumsIntersect(q, Q);
  }
}

/* SKELETON · Inv
  Inv is yours. Write one conjunct per line, with a comment naming its role, so that an error's
  related location points at the one that fails. Find the conjuncts by counterexamples to
  induction (R1). Start Inv as WF and "every proposal is SafeAt", write the proofs below by
  their SKELETONs (they are short and stay the same as Inv grows), then come back here.
  The first round names no conjunct: ProposeSafe fails the preconditions of SafeAtStays and
  QuorumBlocks, and InvSafe fails three times. They ask what a promise's report says about its
  sender's votes (role 6), and what a vote says about proposals (roles 2 and 3). Once role 6 is
  in, InvStep's error names a conjunct as its related location: some step breaks it from a
  state your Inv allows but no run reaches. Ask which step, and what fact about the old state
  rules that state out; add it as a new conjunct, and repeat. The solution has these roles (the
  formulas are yours; H3 gives the subtle ones):
    1. the lengths (WF);
    2. every vote message answers a proposal with the same ballot and value;
    3. one proposal per ballot;
    4. no acceptor has voted above its maxBal;
    5. lastVote[a] is a's highest vote (None: a never voted);
    6. a promise OneB(a, b, r) is kept (maxBal[a] is at least b), and r is a's highest vote
       below b (None: a never voted below b);
    7. every proposal TwoA(b, v) is SafeAt(s, b, v).
  Roles 5 and 6 say one thing at two bounds: write it once, as your own predicate over (s, a,
  bound, r), one conjunct for r == None and one for r.Some?. A Promise moves role 5's bound up
  to role 6's, which needs role 4; an Accept adds a vote at or above every promise's bound
  (role 6), and that vote becomes the new lastVote (role 5).                             R2, W2
  Each role must hold at Init (nothing sent, nothing voted): then InitInv needs no body.
  Checkpoints. Inv as WF and role 7 only (the first round): five errors. In ProposeSafe, "a
  precondition for this call could not be proved" at the SafeAtStays call (related locations:
  its requires and the forall line of SafeAt) and at the QuorumBlocks call (related location:
  its forall requires); in InvSafe, "possible violation of postcondition of forall statement"
  and "assertion might not hold" at both asserts (related location: the forall line of
  NoneChoosable). Adding role 6 keeps them and adds InvStep's error at the `if exists` line,
  related location role 6. The rest are each a role deleted from the solution's Inv. Without
  role 6: the two ProposeSafe errors of the first round. Without role 5: one error, "a
  postcondition could not be proved on this return path" at InvStep's `if exists` line,
  related location role 6 (a Promise reports lastVote). Without role 4: the same error, related
  location role 5. Without role 3: two errors, the QuorumBlocks one and "possible violation of
  postcondition of forall statement" in InvSafe. Without role 2: five, the two of role 6 and
  three in InvSafe.
*/

// r is a's highest vote below bound (None: a has no vote below bound)
ghost predicate HighestBelow(s: State, a: Node, bound: Ballot, r: Option<Vote>)
{
  && (r == None ==> forall k: Ballot, w: Value :: k < bound ==> TwoB(a, k, w) !in s.net)
  && (r.Some? ==>
        && r.val.bal < bound
        && TwoB(a, r.val.bal, r.val.val) in s.net
        && forall k: Ballot, w: Value :: k < bound && TwoB(a, k, w) in s.net ==> k <= r.val.bal)
}

// MILESTONE (optional: change or delete; InitInv, ProposeSafe, InvStep, InvSafe and InvAt use Inv)
// Inv, with its first obligation InitInv (which needs no body once Inv is right).
ghost predicate Inv(s: State)
{
  // 1. the lengths
  && WF(s)
  // 2. every vote message answers a proposal
  && (forall a: Node, b: Ballot, v: Value :: TwoB(a, b, v) in s.net ==> TwoA(b, v) in s.net)
  // 3. one proposal per ballot
  && (forall b: Ballot, v1: Value, v2: Value :: TwoA(b, v1) in s.net && TwoA(b, v2) in s.net ==> v1 == v2)
  // 4. no acceptor has voted above its maxBal
  && (forall a: Node, b: Ballot, v: Value :: TwoB(a, b, v) in s.net ==> b <= s.maxBal[a])
  // 5. lastVote is the acceptor's highest vote
  && (forall a: Node :: HighestBelow(s, a, s.maxBal[a] + 1, s.lastVote[a]))
  // 6. a promise is kept, and its report is the sender's highest vote below its ballot
  && (forall a: Node, b: Ballot, r: Option<Vote> :: OneB(a, b, r) in s.net ==> b <= s.maxBal[a] && HighestBelow(s, a, b, r))
  // 7. every proposal is safe
  && (forall b: Ballot, v: Value :: TwoA(b, v) in s.net ==> SafeAt(s, b, v))
}

lemma InitInv(s: State)
  requires Init(s)
  ensures Inv(s)
{
}

/* SKELETON · ProposeSafe
  The new proposal TwoA(b, v) is SafeAt: H073's ValueSelection, with the reports read from the
  OneB messages through role 6.
  1. SafeAt is a forall over (bb, w): a forall statement over bb: Ballot, w: Value with bb < b
     and w != v, ensures NoneChoosable(s', bb, w).                                           R3
  2. In its body, split on "some member a of q reported Vote(k, v) at a highest ballot k with
     bb < k" with `if exists a: Node, k: Ballot :: …`, and name a and k with a typed :| in the
     then branch.                                                                            R4
       bb < k: role 6 makes TwoB(a, k, v) a vote in net, role 2 a proposal, role 7 SafeAt at
         (k, v), and that covers (bb, w). That is SafeAt in s: carry it to s' with your
         SafeAtStays (InvStep's SKELETON), called at (k, v).
       otherwise: every member of q blocks (bb, w) in s'. It promised b > bb, and a vote of its
         at bb would be reported at or above bb, which the max-vote rule and roles 2, 3 rule
         out. The verifier finds all that by itself from a good Inv: call QuorumBlocks(s', q,
         bb, w).
  Checkpoints. The empty body: "a postcondition could not be proved on this return path",
  related locations ensures SafeAt(s', b, v) and the forall line of SafeAt. Without the
  then-branch call: "possible violation of postcondition of forall statement" at the ensures
  of step 1, related location the forall line of NoneChoosable. Without the QuorumBlocks call:
  the same error.
*/

// MILESTONE (optional: change or delete)
lemma ProposeSafe(s: State, s': State, b: Ballot, v: Value, q: set<Node>, r: seq<Option<Vote>>)
  requires Inv(s) && Propose(s, s', b, v, q, r)
  ensures SafeAt(s', b, v)
{
  forall bb: Ballot, w: Value | bb < b && w != v
    ensures NoneChoosable(s', bb, w)
  {
    if exists a: Node, k: Ballot :: a in q && r[a] == Some(Vote(k, v)) && HighestAt(q, r, k) && bb < k {
      var a: Node, k: Ballot :| a in q && r[a] == Some(Vote(k, v)) && HighestAt(q, r, k) && bb < k;
      // WHY: role 6 makes TwoB(a, k, v) a vote, role 2 a proposal, role 7 SafeAt(s, k, v).
      SafeAtStays(s, s', k, v);
    } else {
      // WHY: no member of q voted (bb, w): the verifier sees it from roles 2, 3 and 6.
      QuorumBlocks(s', q, bb, w);
    }
  }
}

// No step undoes a Blocks, so SafeAt survives every step.
lemma SafeAtStays(s: State, s': State, b: Ballot, v: Value)
  requires Next(s, s') && SafeAt(s, b, v)
  ensures SafeAt(s', b, v)
{
  forall bb: Ballot, w: Value | bb < b && w != v
    ensures NoneChoosable(s', bb, w)
  {
    // WHY: SafeAt(s, b, v) is used only at a term NoneChoosable(s, _, _); this one puts it in.
    assert NoneChoosable(s, bb, w);
  }
}

/* SKELETON · InvStep
  1. SafeAtStays (your helper lemma): requires Next(s, s') and SafeAt(s, b, v), ensures
     SafeAt(s', b, v). No step undoes a Blocks: Promise only raises a maxBal, and Accept at
     ballot m.bal >= maxBal[a] never adds a vote below maxBal[a]. Body: a forall statement over
     (bb, w) whose body mentions NoneChoosable(s, bb, w) in an assert.                        R3
  2. InvStep: one forall statement over the proposals TwoA(b, v) already in s.net, ensures
     SafeAt(s', b, v), body the call SafeAtStays(s, s', b, v).                                W1
  3. The new proposal of a Propose step: branch on it with
     `if exists b: Ballot, v: Value, q: set<Node>, r: seq<Option<Vote>> :: Propose(…)`,
     name the four with a typed :|, and call ProposeSafe. Every other conjunct of a good Inv
     needs no help.                                                                      R4, W1
  Checkpoints. SafeAtStays's forall statement without the assert: "possible violation of
  postcondition of forall statement" at its ensures, related location the forall line of
  NoneChoosable. InvStep without step 2: "a postcondition could not be proved on this return
  path" at the `if exists` line (related location: role 7). Without step 3: the same error at
  the lemma's `{`. The :| of step 3 without its `if`: "cannot establish the existence of LHS
  values that satisfy the such-that predicate" (Next may be another step).
*/

// MILESTONE (optional: change or delete)
lemma InvStep(s: State, s': State)
  requires Inv(s) && Next(s, s')
  ensures Inv(s')
{
  forall b: Ballot, v: Value | TwoA(b, v) in s.net
    ensures SafeAt(s', b, v)
  {
    SafeAtStays(s, s', b, v);
  }
  if exists b: Ballot, v: Value, q: set<Node>, r: seq<Option<Vote>> :: Propose(s, s', b, v, q, r) {
    var b: Ballot, v: Value, q: set<Node>, r: seq<Option<Vote>> :| Propose(s, s', b, v, q, r);
    ProposeSafe(s, s', b, v, q, r);
  }
}

/* SKELETON · InvSafe
  1. A forall statement over b1, v1, b2, v2 with Chosen at both, ensures v1 == v2.           R5
  2. Equal ballots need nothing: a vote of each majority answers a proposal (role 2), and
     there is one proposal per ballot (role 3). Unequal ballots with v1 != v2: the later
     proposal is SafeAt (roles 2 and 7), so the earlier pair is NoneChoosable, which puts a
     blocker inside the earlier majority, and that member voted there: a contradiction. Mention
     the instance: if b1 < b2 && v1 != v2, assert NoneChoosable(s, b1, v1); and the mirror case
     for b2 < b1.                                                                            R5
  Checkpoints. The empty body: "a postcondition could not be proved on this return path",
  related location Safety's forall line. The forall statement with an empty body: "possible
  violation of postcondition of forall statement" at ensures v1 == v2. Without the mirror
  case: the same error.
*/

// MILESTONE (optional: change or delete)
lemma InvSafe(s: State)
  requires Inv(s)
  ensures Safety(s)
{
  forall b1: Ballot, v1: Value, b2: Ballot, v2: Value | Chosen(s, b1, v1) && Chosen(s, b2, v2)
    ensures v1 == v2
  {
    // WHY: the later proposal is SafeAt; the mention makes it name a blocker in the earlier
    // majority, which voted there.
    if b1 < b2 && v1 != v2 {
      assert NoneChoosable(s, b1, v1);
    } else if b2 < b1 && v1 != v2 {
      assert NoneChoosable(s, b2, v2);
    }
  }
}

/* SKELETON · Agreement
  1. InvAt (milestone): Inv holds at every index of a behavior, by induction on k with an if
     on k == 0, as in E107. k == 0: InitInv at b[0] (the verifier also unfolds Init into a good
     Inv by itself). k > 0: InvAt at k - 1 (the induction hypothesis), then InvStep at the pair
     (b[k - 1], b[k]), which IsBehavior links by Next.
  2. Agreement's body: one forall statement over 0 <= k < |b| with ensures Safety(b[k]); in its
     body InvAt at k, then InvSafe at b[k].
  Checkpoints, with the solution's Inv and milestones. Without the InvStep call: "a
  postcondition could not be proved on this return path" at the `} else {` line (related
  location: ensures Inv(b[k])). Without the recursive call: "a precondition for this call could
  not be proved" at the InvStep call, five times (one per Inv conjunct, up to Dafny's limit of
  five per lemma). Without the InvSafe call: "possible violation of postcondition of forall
  statement" at the forall's ensures (related location: Safety's forall line).
*/

// BEGIN SPEC
lemma Agreement(b: seq<State>)
  requires IsBehavior(b)
  ensures forall k :: 0 <= k < |b| ==> Safety(b[k])
// END SPEC
{
  forall k | 0 <= k < |b|
    ensures Safety(b[k])
  {
    InvAt(b, k);
    InvSafe(b[k]);
  }
}

// MILESTONE (optional: change or delete)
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
H1. The work is Inv (R1, R2, W2). Start from WF and role 7 with the proofs written; the first
    errors (ProposeSafe's preconditions, InvSafe) ask for roles 6, 2 and 3. Then strengthen Inv
    wherever InvStep's related location names a conjunct some step breaks. The proofs
    are short: ProposeSafe is H073's case split on the highest report (R3, R4), InvStep carries
    every old SafeAt across the step and handles the new proposal (R3, W1), InvSafe is a case
    split on the two ballots (R5), and Agreement is E107's induction.
H2. The roles in the Inv SKELETON, in order. The subtle ones are 5 and 6: one predicate
    HighestBelow(s, a, bound, r) says "r is a's highest vote below bound"; role 5 is it at
    bound maxBal[a] + 1 with r = lastVote[a], role 6 at bound b with the report r. SafeAtStays:
    forall bb: Ballot, w: Value | bb < b && w != v ensures NoneChoosable(s', bb, w)
    { assert NoneChoosable(s, bb, w); }. ProposeSafe, inside its forall statement:
    if exists a: Node, k: Ballot :: a in q && r[a] == Some(Vote(k, v)) && HighestAt(q, r, k)
    && bb < k { var a: Node, k: Ballot :| …; SafeAtStays(s, s', k, v); } else
    { QuorumBlocks(s', q, bb, w); }
H3. HighestBelow(s, a, bound, r):
      && (r == None ==> forall k: Ballot, w: Value :: k < bound ==> TwoB(a, k, w) !in s.net)
      && (r.Some? ==> && r.val.bal < bound && TwoB(a, r.val.bal, r.val.val) in s.net
                      && forall k: Ballot, w: Value :: k < bound && TwoB(a, k, w) in s.net
                           ==> k <= r.val.bal)
    Role 5: forall a: Node :: HighestBelow(s, a, s.maxBal[a] + 1, s.lastVote[a])
    Role 6: forall a: Node, b: Ballot, r: Option<Vote> :: OneB(a, b, r) in s.net
              ==> b <= s.maxBal[a] && HighestBelow(s, a, b, r)
    InvStep: forall b: Ballot, v: Value | TwoA(b, v) in s.net ensures SafeAt(s', b, v)
             { SafeAtStays(s, s', b, v); }  then the Propose branch calling ProposeSafe.
*/
