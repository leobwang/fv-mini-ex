// H074 | Chang-Roberts for any ring size | 45-75 min | state machine, Constants and WF, set network, ring distance, invariant design, forall-exists invariant, assign such that, per-step lemmas, behavior induction, forall statement, milestones
// GOAL
//   Chang-Roberts leader election, with its announcement round, on a ring of ANY size. The
//   Constants c fix the ring: c.n >= 1 nodes, the integers 0 .. c.n - 1; messages travel one
//   way, and Succ(c, i) is the node after i (node c.n - 1 is followed by 0). Node i has the
//   number c.ids[i] (a nat; WF says the ids are distinct), a flag leader[i], and elected[i], the
//   winner it has learned: None, or Some(v). WF(c, s) also says leader and elected have one
//   entry per node. The network net is the set of every message ever sent: a send adds to it
//   and a receive never removes, so messages may be lost (never received), duplicated
//   (received again) or reordered. A message is Cand(id, dst), a candidate id on its way to
//   node dst, or Won(id, dst), the announcement that id has won. A crashed node simply takes
//   no more steps. Init: no leader, nothing learned, net empty. Start(i): node i sends its own
//   id to Succ(i). Forward(m): the receiver of a candidate above its own id passes it on to its
//   successor (a smaller candidate is swallowed: no step). Elect(m): a node that receives its
//   own id becomes leader and sends Won(its id) to its successor. Learn(m): the receiver of
//   Won(v) records Some(v) and passes the announcement on. Next is one step of any of the four
//   kinds. Safety: at most one leader, a leader's id is the largest id, and a learned winner v
//   is one of the ids (v in c.ids) and the largest. IsBehavior(c, b): the run b: seq<State>
//   starts in Init and each state follows from the one before by Next. Prove BehaviorSafe:
//   every state of every run is safe. Safety alone is not inductive, so you design the
//   invariant Inv (outside the frozen spec; the stub's `true` is a placeholder) and prove its
//   three obligations: Init ==> Inv, Inv && Next ==> Inv of the next state, Inv ==> Safety.
//
// GUIDE
//   Entries R1–R4 and W1–W2: one per construct, each an experiment (toggle its step, see the
//   error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
datatype Constants = Constants(n: nat, ids: seq<nat>)

datatype Msg = Cand(id: nat, dst: nat) | Won(id: nat, dst: nat)

datatype Option = None | Some(v: nat)

datatype State = State(leader: seq<bool>, elected: seq<Option>, net: set<Msg>)

ghost predicate WF(c: Constants, s: State)
{
  && c.n >= 1
  && |c.ids| == c.n
  && (forall i, j :: 0 <= i < c.n && 0 <= j < c.n && c.ids[i] == c.ids[j] ==> i == j)
  && |s.leader| == c.n
  && |s.elected| == c.n
}

function Succ(c: Constants, i: nat): nat
{
  if i + 1 == c.n then 0 else i + 1
}

ghost predicate Init(c: Constants, s: State)
{
  && WF(c, s)
  && (forall i :: 0 <= i < c.n ==> !s.leader[i] && s.elected[i] == None)
  && s.net == {}
}

ghost predicate Start(c: Constants, s: State, s': State, i: nat)
{
  && WF(c, s)
  && i < c.n
  && s' == s.(net := s.net + {Cand(c.ids[i], Succ(c, i))})
}

ghost predicate Forward(c: Constants, s: State, s': State, m: Msg)
{
  && WF(c, s)
  && m in s.net && m.Cand? && m.dst < c.n
  && m.id > c.ids[m.dst]
  && s' == s.(net := s.net + {Cand(m.id, Succ(c, m.dst))})
}

ghost predicate Elect(c: Constants, s: State, s': State, m: Msg)
{
  && WF(c, s)
  && m in s.net && m.Cand? && m.dst < c.n
  && m.id == c.ids[m.dst]
  && s' == s.(leader := s.leader[m.dst := true], net := s.net + {Won(m.id, Succ(c, m.dst))})
}

ghost predicate Learn(c: Constants, s: State, s': State, m: Msg)
{
  && WF(c, s)
  && m in s.net && m.Won? && m.dst < c.n
  && s' == s.(elected := s.elected[m.dst := Some(m.id)], net := s.net + {Won(m.id, Succ(c, m.dst))})
}

ghost predicate Next(c: Constants, s: State, s': State)
{
  || (exists i: nat :: Start(c, s, s', i))
  || (exists m: Msg :: Forward(c, s, s', m))
  || (exists m: Msg :: Elect(c, s, s', m))
  || (exists m: Msg :: Learn(c, s, s', m))
}

ghost predicate Safety(c: Constants, s: State)
{
  && WF(c, s)
  && (forall i, j :: 0 <= i < c.n && 0 <= j < c.n && s.leader[i] && s.leader[j] ==> i == j)
  && (forall i, k :: 0 <= i < c.n && 0 <= k < c.n && s.leader[i] ==> c.ids[k] <= c.ids[i])
  && (forall i :: 0 <= i < c.n && s.elected[i].Some? ==> s.elected[i].v in c.ids)
  && (forall i, k :: 0 <= i < c.n && 0 <= k < c.n && s.elected[i].Some? ==> c.ids[k] <= s.elected[i].v)
}

ghost predicate IsBehavior(c: Constants, b: seq<State>)
{
  && |b| >= 1
  && Init(c, b[0])
  && (forall k :: 0 <= k < |b| - 1 ==> Next(c, b[k], b[k + 1]))
}
// END SPEC

/* SKELETON · BehaviorSafe
  Safety is not inductive (a candidate that comes home makes a leader, and Safety says nothing
  about candidates in flight). Design Inv and prove the milestones below BehaviorSafe first.
  1. Inv is yours. Write one conjunct per line, with a comment naming its role, so that an
     error's related location points at the one that fails. Find the conjuncts by
     counterexamples to induction: start from WF and Safety's own facts, run InvStep, and for
     each error ask which step breaks which conjunct, from a state your Inv allows but no run
     reaches, and what fact about the old state rules that state out. The solution has five
     roles (the formulas are yours; H2 says them in words, H3 in full):
       the lengths (WF), so every index into leader and elected is in range;
       the candidate conjunct: every candidate in the network has an OWNER, the node whose id
         it carries. What does a candidate that is still travelling say about the nodes it has
         passed? Make the owner a named predicate P(c, m, o) and write
         `exists o: nat :: P(c, m, o)` (Traps: where the bound of o goes);                   R2
       the announcement conjunct: what every Won message carries;
       the leader conjunct: what every leader's id is;
       the learned-winner conjunct: what every learned winner is.
     "Passed" (strictly after the owner and strictly before the destination, going forward)
     needs a hop count for a ring of any size.                                                R1
  2. InitInv: the network is empty and nobody is leader or has learned; the empty body verifies.
  3. StartStep: the one new message needs its owner as a witness: assert P at it.           R2
     ForwardStep: name the owner of m with :|, then assert P of the forwarded message at that
     same owner. The hop arithmetic (one more hop, the receiver now passed) is automatic.    R3, R1
  4. InvStep: split Next four ways, name each step's parameter with :| and call StartStep or
     ForwardStep in its branch. With a good Inv, the Elect and Learn steps need nothing: the
     verifier names the owner of the received candidate by itself. While Inv lacks a fact,
     they fail at the last "} else {", related location the conjunct not known afterwards.   W1
  5. InvSafe: once the leader and learned-winner conjuncts say what Safety needs, the empty
     body verifies. (Two leaders that both hold the largest id have equal ids: one node.)
  6. InvAt(c, b, k): Inv(b[k]) by induction on k. k == 0 needs no call (Init ==> Inv is
     automatic, as InitInv's empty body shows; calling InitInv there is harmless). k > 0: InvAt
     at k - 1, then InvStep at (b[k - 1], b[k]).                                              R4, W2
  7. BehaviorSafe: a forall statement over 0 <= k < |b| with ensures Safety(c, b[k]); in its
     body InvAt at k, then InvSafe at b[k].                                                    W2
  Checkpoints (measured on a solution with step 1's conjuncts in that order).
  - BehaviorSafe empty: one error, "a postcondition could not be proved on this return path",
    at its opening brace, related location its ensures.
  - Inv written as Safety(c, s), with StartStep's and ForwardStep's bodies emptied (Start and
    Forward keep Safety by themselves): four such postcondition errors at InvStep's last
    "} else {" (the Elect and Learn steps), one per conjunct of Safety after WF. Safety is not
    inductive. With those two bodies kept, ForwardStep adds four more: "cannot establish the
    existence of LHS values that satisfy the such-that predicate" at its :| (Safety names no
    owner), and "assertion might not hold" at its assert, once per line of the owner predicate.
  - A full turn counted as 0 hops: "assertion might not hold" in StartStep at the passed-nodes
    conjunct, and a postcondition error at InvStep's "} else {" (related location: the
    announcement conjunct).
  - Without the announcement conjunct: one postcondition error at "} else {", related location
    the learned-winner conjunct. Without "one of the ids" (in every conjunct that says it): one
    postcondition error in InvSafe, related location Safety's "s.elected[i].v in c.ids".
  - StartStep empty: a postcondition error, related location the candidate conjunct of Inv.
    Owner Succ(c, i) instead of i: "assertion might not hold" twice, at the "carries o's id"
    and the passed-nodes conjuncts. ForwardStep with the :| but no assert: the postcondition
    error at the candidate conjunct; owner m.dst instead: the two assertion errors.
  - InvStep without the StartStep call: the postcondition error reported at the "if" line;
    without ForwardStep, at "} else if". Both proofs pasted into InvStep instead of the calls:
    it verifies under ./check, but runs out of resource at half that limit (5M, the reference
    solution's): the per-step lemmas keep each proof small.
  - InvAt without the call at k - 1: "a precondition for this call could not be proved" at the
    InvStep call, once per conjunct of Inv after WF. Without the InvStep call: the
    postcondition error at "} else {", related location the candidate conjunct.
*/

// BEGIN SPEC
lemma BehaviorSafe(c: Constants, b: seq<State>)
  requires IsBehavior(c, b)
  ensures forall k :: 0 <= k < |b| ==> Safety(c, b[k])
// END SPEC
{
  forall k | 0 <= k < |b|
    ensures Safety(c, b[k])
  {
    InvAt(c, b, k);
    InvSafe(c, b[k]);
  }
}

// MILESTONE (optional: change or delete; 6 other declarations use Inv)
// Inv: the inductive invariant you design (SKELETON step 1), with its first obligation.

// Dist(c, a, d): hops forward from a to d, 1 .. c.n.
// WHY: a full turn (d == a) is c.n hops, not 0: the owner is never "passed", and a candidate
// back home has passed every other node. With 0, StartStep and the Elect step fail.
function Dist(c: Constants, a: nat, d: nat): int
{
  if a < d then d - a else d - a + c.n
}

// o owns the candidate m: m carries o's id, and every node m has passed has a smaller id.
ghost predicate Carried(c: Constants, m: Msg, o: nat)
{
  // WHY: a predicate body is checked on its own, without WF: c.ids[o] needs both bounds here.
  && o < c.n && |c.ids| == c.n
  && c.ids[o] == m.id
  && (forall k :: 0 <= k < c.n && Dist(c, o, k) < Dist(c, o, m.dst) ==> c.ids[k] < m.id)
}

// v is one of the ids, and the largest.
ghost predicate IsMax(c: Constants, v: nat)
{
  && v in c.ids
  && (forall k :: 0 <= k < |c.ids| ==> c.ids[k] <= v)
}

ghost predicate Inv(c: Constants, s: State)
{
  && WF(c, s)
  // every candidate has an owner
  && (forall m :: m in s.net && m.Cand? ==> exists o: nat :: Carried(c, m, o))
  // every announcement carries the largest id
  && (forall m :: m in s.net && m.Won? ==> IsMax(c, m.id))
  // a leader's id is the largest
  && (forall i :: 0 <= i < c.n && s.leader[i] ==> IsMax(c, c.ids[i]))
  // a learned winner is the largest id
  && (forall i :: 0 <= i < c.n && s.elected[i].Some? ==> IsMax(c, s.elected[i].v))
}

lemma InitInv(c: Constants, s: State)
  requires Init(c, s)
  ensures Inv(c, s)
{
}

// MILESTONE (optional: change or delete)
// One lemma per step that sends a candidate, so each proof stays small (pasted into InvStep,
// the two proofs run out of resource at half of ./check's limit).
lemma StartStep(c: Constants, s: State, s': State, i: nat)
  requires Inv(c, s) && Start(c, s, s', i)
  ensures Inv(c, s')
{
  // WHY: nothing lies between i and Succ(c, i), so i owns the new candidate.
  assert Carried(c, Cand(c.ids[i], Succ(c, i)), i);
}

lemma ForwardStep(c: Constants, s: State, s': State, m: Msg)
  requires Inv(c, s) && Forward(c, s, s', m)
  ensures Inv(c, s')
{
  var o: nat :| Carried(c, m, o);
  assert Carried(c, Cand(m.id, Succ(c, m.dst)), o);
}

// MILESTONE (optional: change or delete)
lemma InvStep(c: Constants, s: State, s': State)
  requires Inv(c, s) && Next(c, s, s')
  ensures Inv(c, s')
{
  if exists i: nat :: Start(c, s, s', i) {
    var i: nat :| Start(c, s, s', i);
    StartStep(c, s, s', i);
  } else if exists m: Msg :: Forward(c, s, s', m) {
    var m: Msg :| Forward(c, s, s', m);
    ForwardStep(c, s, s', m);
  } else {
    // WHY: Elect and Learn need no help: the owner of a candidate back home is its receiver.
  }
}

// MILESTONE (optional: change or delete)
lemma InvSafe(c: Constants, s: State)
  requires Inv(c, s)
  ensures Safety(c, s)
{
  // WHY: two leaders each hold the largest id, so their ids are equal and WF makes them one node.
}

// MILESTONE (optional: change or delete)
// Inv holds at every index of a run.
lemma InvAt(c: Constants, b: seq<State>, k: nat)
  requires IsBehavior(c, b) && k < |b|
  ensures Inv(c, b[k])
{
  if k == 0 {
    // WHY: optional: Init ==> Inv is automatic here; the call only names the base case.
    InitInv(c, b[0]);
  } else {
    InvAt(c, b, k - 1);
    InvStep(c, b[k - 1], b[k]);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Start from M131's invariant and make it general: with no Node type every index needs its
    bound, and "between" needs a hop count that works for any c.n (R1). The announcement round
    adds facts about the largest id. Inv := Safety fails at the Elect/Learn branch: a leader
    appears when a candidate comes home, so Inv must speak about candidates in flight.
H2. In words: every node a candidate has passed has a smaller id than the candidate (a larger
    one would have swallowed it), so a candidate back home has beaten every other node. Every
    announcement, every leader's id and every learned winner is one of the ids and the largest.
    Helpers: Dist(c, a, d), the hops forward from a to d with a full turn of c.n; Carried(c, m,
    o), the owner predicate; IsMax(c, v), v is one of the ids and at least every id. StartStep:
    the owner is i (R2). ForwardStep: :| the owner of m, which also owns the forwarded message
    (R3). InvStep: W1's split, last branch empty. InvAt and BehaviorSafe: W2.
H3. function Dist(c: Constants, a: nat, d: nat): int { if a < d then d - a else d - a + c.n }
    Carried(c, m, o):  o < c.n && |c.ids| == c.n && c.ids[o] == m.id
                       && forall k :: 0 <= k < c.n && Dist(c, o, k) < Dist(c, o, m.dst) ==> c.ids[k] < m.id
    IsMax(c, v):       v in c.ids && forall k :: 0 <= k < |c.ids| ==> c.ids[k] <= v
    Inv:  WF(c, s)
          && (forall m :: m in s.net && m.Cand? ==> exists o: nat :: Carried(c, m, o))
          && (forall m :: m in s.net && m.Won? ==> IsMax(c, m.id))
          && (forall i :: 0 <= i < c.n && s.leader[i] ==> IsMax(c, c.ids[i]))
          && (forall i :: 0 <= i < c.n && s.elected[i].Some? ==> IsMax(c, s.elected[i].v))
    StartStep: assert Carried(c, Cand(c.ids[i], Succ(c, i)), i);
    ForwardStep: var o: nat :| Carried(c, m, o); assert Carried(c, Cand(m.id, Succ(c, m.dst)), o);
*/
