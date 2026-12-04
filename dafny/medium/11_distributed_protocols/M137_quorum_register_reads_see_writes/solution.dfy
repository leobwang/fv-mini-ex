// M137 | Quorum reads see completed writes | 10-15 min | state machine, set network, quorum intersection, ghost history, map lookup, lemma call, case split on Next, per-step lemmas
// GOAL
//   One writer stores versions of a register on 3 replicas (ids 0, 1, 2), as in ABD with a
//   single writer. Only version numbers are modeled: the single writer fixes the value of each
//   version. wver is the writer's last version and rep[a] the version replica a stores (nats,
//   0 at the start). The network net is the set of every message ever sent: a send adds to it
//   and a receive never removes, so messages may be lost (never received), duplicated (received
//   again) or reordered. A quorum is a set of replicas; IsMajority(q) says it holds more than
//   half of them (2 * |q| > N, so at least 2). The steps (Next is one step of any kind):
//     WriteStart: the writer sends Write(wver + 1) and increments wver.
//     ReplicaWrite(a, k): replica a receives Write(k), keeps Max(rep[a], k), sends Ack(a, k).
//     WriteDone(k, q): write k completes, once only (k not yet in wq), when every member of a
//       majority q has sent Ack(a, k) (AckedBy). It records wq[k] := q, and maxDone, the highest
//       completed write, becomes Max(maxDone, k).
//     ReadStart: read number r = |floor| starts. It appends maxDone to floor, so floor[r] is the
//       highest write completed before read r started, and sends ReadReq(r).
//     ReplicaRead(a, r): replica a receives ReadReq(r) and sends Reply(r, a, rep[a]).
//     ReadDone(r, q, v): read r returns version v when every member a of a majority q has sent
//       some Reply(r, a, va) with va <= v (RepliedBy) and one of them sent v itself. It adds
//       (r, v) to results.
//   wq, maxDone, floor and results are ghost history: only the proof reads them. Safety: every
//   result (r, v) is of a started read (r < |floor|) and v >= floor[r]: a read that starts after
//   write k completed returns a version >= k.
//   The inductive invariant Inv is frozen, and InitInv and InvSafe are proved. QuorumsIntersect
//   is given, proved: it returns a replica in both of two majorities. Prove ReadDoneStep (a
//   ReadDone step keeps Inv) and InvStep (every Next step keeps Inv).
//
// GUIDE
//   Entries R1–R3, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each lemma below with a hole has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
const N := 3
type Node = i: int | 0 <= i < N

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

lemma QuorumsIntersect(q1: set<Node>, q2: set<Node>) returns (n: Node)
  requires IsMajority(q1) && IsMajority(q2)
  ensures n in q1 && n in q2
{
  SubsetCard(q1 + q2, {0, 1, 2});
  n :| n in q1 && n in q2;
}

function Max(x: nat, y: nat): nat { if x >= y then x else y }

datatype Msg =
  | Write(ver: nat)                         // the writer asks the replicas to store version ver
  | Ack(src: Node, ver: nat)                // replica src has stored version ver (or a later one)
  | ReadReq(rid: nat)                       // read number rid asks the replicas for their versions
  | Reply(rid: nat, src: Node, ver: nat)    // replica src answers read rid with its version ver

datatype State = State(
  wver: nat,                      // the writer's last version
  rep: seq<nat>,                  // rep[a]: the version replica a stores
  net: set<Msg>,                  // every message ever sent
  ghost wq: map<nat, set<Node>>,  // wq[k]: the quorum that completed write k
  ghost maxDone: nat,             // the highest completed write (0: none yet)
  ghost floor: seq<nat>,          // floor[r]: maxDone when read r started
  ghost results: set<(nat, nat)>) // (r, v): read r returned version v

ghost predicate WF(s: State)
{
  |s.rep| == N
}

ghost predicate Init(s: State)
{
  && s.wver == 0 && s.rep == [0, 0, 0] && s.net == {}
  && s.wq == map[] && s.maxDone == 0 && s.floor == [] && s.results == {}
}

ghost predicate WriteStart(s: State, s': State)
{
  && WF(s)
  && s' == s.(wver := s.wver + 1, net := s.net + {Write(s.wver + 1)})
}

ghost predicate ReplicaWrite(s: State, s': State, a: Node, k: nat)
{
  && WF(s)
  && Write(k) in s.net
  && s' == s.(rep := s.rep[a := Max(s.rep[a], k)], net := s.net + {Ack(a, k)})
}

ghost predicate AckedBy(s: State, q: set<Node>, k: nat)
{
  forall a :: a in q ==> Ack(a, k) in s.net
}

ghost predicate WriteDone(s: State, s': State, k: nat, q: set<Node>)
{
  && WF(s)
  && IsMajority(q)
  && AckedBy(s, q, k)
  && k !in s.wq
  && s' == s.(wq := s.wq[k := q], maxDone := Max(s.maxDone, k))
}

ghost predicate ReadStart(s: State, s': State)
{
  && WF(s)
  && s' == s.(floor := s.floor + [s.maxDone], net := s.net + {ReadReq(|s.floor|)})
}

ghost predicate ReplicaRead(s: State, s': State, a: Node, r: nat)
{
  && WF(s)
  && ReadReq(r) in s.net
  && s' == s.(net := s.net + {Reply(r, a, s.rep[a])})
}

ghost predicate RepliedBy(s: State, r: nat, q: set<Node>, v: nat)
{
  forall a :: a in q ==> exists va: nat :: va <= v && Reply(r, a, va) in s.net
}

ghost predicate ReadDone(s: State, s': State, r: nat, q: set<Node>, v: nat)
{
  && WF(s)
  && IsMajority(q)
  && RepliedBy(s, r, q, v)
  && (exists a :: a in q && Reply(r, a, v) in s.net)
  && s' == s.(results := s.results + {(r, v)})
}

ghost predicate Next(s: State, s': State)
{
  || WriteStart(s, s')
  || (exists a: Node, k: nat :: ReplicaWrite(s, s', a, k))
  || (exists k: nat, q: set<Node> :: WriteDone(s, s', k, q))
  || ReadStart(s, s')
  || (exists a: Node, r: nat :: ReplicaRead(s, s', a, r))
  || (exists r: nat, q: set<Node>, v: nat :: ReadDone(s, s', r, q, v))
}

ghost predicate Safety(s: State)
{
  && WF(s)
  && forall r: nat, v: nat :: (r, v) in s.results ==> r < |s.floor| && v >= s.floor[r]
}

ghost predicate Inv(s: State)
{
  && WF(s)
  // an Ack(a, k) means replica a stores version k or a later one
  && (forall a: Node, k: nat :: Ack(a, k) in s.net ==> s.rep[a] >= k)
  // every completed write k was acked by its whole recorded quorum, a majority
  && (forall k: nat :: k in s.wq ==> IsMajority(s.wq[k]) && AckedBy(s, s.wq[k], k))
  // the highest completed write is 0 or a completed write
  && (s.maxDone == 0 || s.maxDone in s.wq)
  // so is every read floor
  && (forall r: nat :: r < |s.floor| ==> s.floor[r] == 0 || s.floor[r] in s.wq)
  // every read request is of a started read
  && (forall r: nat :: ReadReq(r) in s.net ==> r < |s.floor|)
  // every reply is to a started read r, and one from a member of floor[r]'s write quorum
  // carries floor[r] or a later version
  && (forall r: nat, a: Node, va: nat :: Reply(r, a, va) in s.net ==>
        && r < |s.floor|
        && (s.floor[r] in s.wq && a in s.wq[s.floor[r]] ==> va >= s.floor[r]))
  // every result so far is safe
  && Safety(s)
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

/* SKELETON · ReadDoneStep
  1. Only results changes, so only Inv's last conjunct is in question: the new result (r, v)
     needs v >= floor[r]. (r < |floor| comes by itself: a member of q sent Reply(r, a, v).)
  2. If floor[r] is 0 there is nothing to show. Otherwise floor[r] is a completed write with
     a recorded quorum s.wq[s.floor[r]], and that lookup is allowed only where the verifier
     knows floor[r] in s.wq: put the rest under that if.                                      R1
  3. Which replica connects floor[r]'s write to this read? Get it from the given lemma, on the
     two majorities that must meet. Its ensures puts the replica in both sets; the verifier then
     chains RepliedBy, the reply conjunct of Inv and va <= v by itself.                   R2, W1
  Checkpoints. Empty body: "a postcondition could not be proved on this return path", with the
  related location "this proposition could not be proved" at the && Safety(s) line of Inv and at
  the forall line of Safety. Step 3 without step 2's if: "element might not be in domain" at the
  call. Step 2 without step 3: the same postcondition error, reported at the if line; so does
  step 3 on the quorum of s.maxDone instead of floor[r]'s.
*/

// BEGIN SPEC
lemma ReadDoneStep(s: State, s': State, r: nat, q: set<Node>, v: nat)
  requires Inv(s) && ReadDone(s, s', r, q, v)
  ensures Inv(s')
// END SPEC
{
  // WHY: s.wq[k] is defined only for k in s.wq; at floor[r] == 0 every v is >= floor[r].
  if s.floor[r] in s.wq {
    var n := QuorumsIntersect(q, s.wq[s.floor[r]]);
  }
}

/* SKELETON · InvStep
  1. Five of the six kinds of step keep Inv with no help: an empty InvStep fails only on
     ReadDone. Split off that one step, as in M136: if exists r: nat, q: set<Node>, v: nat ::
     ReadDone(…) { … }, with no else.                                                         R3
  2. In the branch, name r, q and v with :| (typed) and call ReadDoneStep: the call adds its
     ensures, Inv(s'), to what the verifier knows.                                            R3
  Checkpoints. Empty body: "a postcondition could not be proved on this return path", related
  locations the && Safety(s) line of Inv and the forall line of Safety. Without the call: the
  same error, reported at the if line.
*/

// BEGIN SPEC
lemma InvStep(s: State, s': State)
  requires Inv(s) && Next(s, s')
  ensures Inv(s')
// END SPEC
{
  if exists r: nat, q: set<Node>, v: nat :: ReadDone(s, s', r, q, v) {
    var r: nat, q: set<Node>, v: nat :| ReadDone(s, s', r, q, v);
    ReadDoneStep(s, s', r, q, v);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Only a ReadDone step needs help, and only for its new result: why is v >= floor[r]? The
    write floor[r] has a recorded quorum, the read has its quorum q; two majorities meet (R2).
H2. ReadDoneStep: case on whether floor[r] is a completed write (R1). In that case the read
    quorum q and the quorum recorded for write floor[r] meet (R2, W1); nothing else is needed.
    InvStep: split off ReadDone only, name its parameters and call ReadDoneStep (R3).
H3. ReadDoneStep: if s.floor[r] in s.wq { var n := QuorumsIntersect(q, s.wq[s.floor[r]]); }
    InvStep:      if exists r: nat, q: set<Node>, v: nat :: ReadDone(s, s', r, q, v) {
                    var r: nat, q: set<Node>, v: nat :| ReadDone(s, s', r, q, v);
                    ReadDoneStep(s, s', r, q, v);
                  }
*/
