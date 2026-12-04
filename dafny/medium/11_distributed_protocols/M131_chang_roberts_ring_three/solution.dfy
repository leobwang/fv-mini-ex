// M131 | Chang-Roberts on a 3-ring | 15-20 min | state machine, set network, ring between, forall-exists invariant, assign such that, forall statement, distinct ids, per-step lemmas
// GOAL
//   Chang-Roberts leader election on a ring of 3 nodes (ids 0, 1, 2; messages travel one way,
//   0 -> 1 -> 2 -> 0, and Succ(i) is the node after i). Node i has a distinct number ids[i] (a nat)
//   and a flag leader[i]. The network net is the set of every Msg(id, dst) ever sent (dst is the
//   node it is addressed to): a send adds to it and a receive never removes, so messages may be
//   lost (never received), duplicated (received again) or reordered. Init: no leader, net empty,
//   any distinct ids. Start(i): node i sends its own id to Succ(i). Forward(m): m's receiver passes
//   m.id on to its own successor when m.id is above its own id (a smaller id is swallowed: no
//   step). Elect(m): a node that receives its own id becomes leader. Next is one step of any of
//   the three kinds. Safety: at most one leader, and a leader's id is the largest.
//   Dist(a, b) is the number of hops forward from a to b (1, 2 or 3; a full turn, 3, when b == a).
//   Between(a, b, c): going forward from a, b comes strictly after a and strictly before c (when
//   c == a, every b other than a). WF(s): ids and leader have length 3 and the ids are distinct.
//   The inductive invariant Inv is frozen: WF, every message m has an owner o with
//   Carried(s.ids, m, o) (o's id is m.id, and every node between o and m.dst has a smaller id),
//   and every leader's id is the largest. InitInv is proved. Prove StartStep and ForwardStep (Inv
//   is kept by one step of that kind), InvStep (Inv is kept by any Next step) and InvSafe
//   (Inv ==> Safety). A message's owner sits under an exists inside a forall. For a message
//   already in net, Inv states that exists, so the verifier can use it and :| can name it. For
//   the new message nothing states it: the verifier never invents the owner, you supply it.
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

function Succ(i: Node): Node { if i + 1 == N then 0 else i + 1 }

function Dist(a: Node, b: Node): nat { if a < b then b - a else b - a + N }

ghost predicate Between(a: Node, b: Node, c: Node) { Dist(a, b) < Dist(a, c) }

datatype Msg = Msg(id: nat, dst: Node)

datatype State = State(ids: seq<nat>, leader: seq<bool>, net: set<Msg>)

ghost predicate WF(s: State)
{
  && |s.ids| == N && |s.leader| == N
  && (forall i: Node, j: Node :: s.ids[i] == s.ids[j] ==> i == j)
}

ghost predicate Init(s: State)
{
  WF(s) && s.leader == [false, false, false] && s.net == {}
}

ghost predicate Start(s: State, s': State, i: Node)
{
  && WF(s)
  && s' == s.(net := s.net + {Msg(s.ids[i], Succ(i))})
}

ghost predicate Forward(s: State, s': State, m: Msg)
{
  && WF(s)
  && m in s.net
  && m.id > s.ids[m.dst]
  && s' == s.(net := s.net + {Msg(m.id, Succ(m.dst))})
}

ghost predicate Elect(s: State, s': State, m: Msg)
{
  && WF(s)
  && m in s.net
  && m.id == s.ids[m.dst]
  && s' == s.(leader := s.leader[m.dst := true])
}

ghost predicate Next(s: State, s': State)
{
  || (exists i: Node :: Start(s, s', i))
  || (exists m: Msg :: Forward(s, s', m))
  || (exists m: Msg :: Elect(s, s', m))
}

ghost predicate Safety(s: State)
{
  && WF(s)
  && (forall i: Node, j: Node :: s.leader[i] && s.leader[j] ==> i == j)
  && (forall i: Node, k: Node :: s.leader[i] ==> s.ids[k] <= s.ids[i])
}

// Node o owns message m (m carries o's id) and m has passed only nodes with smaller ids:
ghost predicate Carried(ids: seq<nat>, m: Msg, o: Node)
{
  && |ids| == N
  // o's id is m.id
  && ids[o] == m.id
  // every node between o and m.dst has a smaller id (each one forwarded m)
  && (forall k: Node :: Between(o, k, m.dst) ==> ids[k] < m.id)
}

ghost predicate Inv(s: State)
{
  && WF(s)
  // every message has an owner
  && (forall m :: m in s.net ==> exists o: Node :: Carried(s.ids, m, o))
  // a leader's id is the largest
  && (forall i: Node, k: Node :: s.leader[i] ==> s.ids[k] <= s.ids[i])
}

lemma InitInv(s: State)
  requires Init(s)
  ensures Inv(s)
{
}
// END SPEC

/* SKELETON · StartStep
  1. Only one message is new, Msg(ids[i], Succ(i)). The old ones keep their owners by themselves:
     Carried reads only ids, and no step changes ids. Who owns the new message? Assert Carried
     of it at that owner (look at what lies between that owner and Succ(i)).                   R1
  Checkpoints. Empty body: "a postcondition could not be proved on this return path", related
  location "this proposition could not be proved" at the "every message has an owner" conjunct
  of Inv. Owner Succ(i) instead: "assertion might not hold" twice, with related locations
  "o's id is m.id" and "every node between o and m.dst has a smaller id".
*/

// BEGIN SPEC
lemma StartStep(s: State, s': State, i: Node)
  requires Inv(s) && Start(s, s', i)
  ensures Inv(s')
// END SPEC
{
  // WHY: nothing lies between i and Succ(i), so i owns the new message with no condition to check.
  assert Carried(s.ids, Msg(s.ids[i], Succ(i)), i);
}

/* SKELETON · ForwardStep
  1. m is in the network, so Inv gives m an owner. Name it with :|.                            R2
  2. The new message Msg(m.id, Succ(m.dst)) carries the same id, so it has the same owner.
     Assert Carried of it at that owner. A node between the owner and Succ(m.dst) is either
     between the owner and m.dst, or m.dst itself, whose id is below m.id (Forward's guard). The
     verifier does that ring arithmetic by itself.                                         R1, R2
  Checkpoints. Without step 2: "a postcondition could not be proved on this return path",
  related location the "every message has an owner" conjunct of Inv. Owner m.dst instead of
  the named one: "assertion might not hold" twice, at "o's id is m.id" and at "every node
  between o and m.dst has a smaller id".
*/

// BEGIN SPEC
lemma ForwardStep(s: State, s': State, m: Msg)
  requires Inv(s) && Forward(s, s', m)
  ensures Inv(s')
// END SPEC
{
  var o: Node :| Carried(s.ids, m, o);
  assert Carried(s.ids, Msg(m.id, Succ(m.dst)), o);
}

/* SKELETON · InvStep
  1. Split Next into its three kinds of step, as in W1:
       if exists i: Node :: Start(s, s', i) { … } else if exists m: Msg :: Forward(s, s', m)
       { … } else { … }                                                                       W1
  2. In the Start and Forward branches, name the step's parameter with :| and call that step's
     lemma: the call adds its ensures, Inv(s'), to what the verifier knows.                     W1
  3. The last branch is Elect: nothing to write. The verifier names m's owner by itself, the
     distinct ids make the owner m.dst, and every other node is between m.dst and m.dst, so its
     id is smaller.
  Checkpoints. Without the StartStep call: "a postcondition could not be proved on this return
  path", reported at the if line, related location the "every message has an owner" conjunct.
  Without the ForwardStep call: the same, reported at the } else if line.
*/

// BEGIN SPEC
lemma InvStep(s: State, s': State)
  requires Inv(s) && Next(s, s')
  ensures Inv(s')
// END SPEC
{
  if exists i: Node :: Start(s, s', i) {
    var i: Node :| Start(s, s', i);
    StartStep(s, s', i);
  } else if exists m: Msg :: Forward(s, s', m) {
    var m: Msg :| Forward(s, s', m);
    ForwardStep(s, s', m);
  } else {
    // WHY: Elect needs no help: the verifier names m's owner itself, and distinct ids make it m.dst.
  }
}

/* SKELETON · InvSafe
  1. The second half of Safety is Inv's last conjunct; nothing to do. For the first half take
     two leaders with a forall statement:
       forall i: Node, j: Node | s.leader[i] && s.leader[j] ensures i == j { … }               R3
  2. In its body: Inv says each leader's id is at least every id, but the verifier uses that
     only at ids it sees. Mention ids[i] and ids[j] by asserting that they are equal; WF's
     distinct ids then give i == j.                                                            R3
  Checkpoints. Empty body: "a postcondition could not be proved on this return path", related
  location the "at most one leader" conjunct of Safety. Step 1 without step 2: "possible
  violation of postcondition of forall statement" at the ensures i == j line. A forall
  statement without ensures: the warning "the conclusion of the body of this forall statement
  will not be known outside the forall statement" (warnings fail the check), and the empty-body
  error.
*/

// BEGIN SPEC
lemma InvSafe(s: State)
  requires Inv(s)
  ensures Safety(s)
// END SPEC
{
  forall i: Node, j: Node | s.leader[i] && s.leader[j]
    ensures i == j
  {
    // WHY: the leader conjunct fires only at ids the proof mentions; this line mentions both.
    assert s.ids[i] == s.ids[j];
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. StartStep and ForwardStep each add one message and need its owner as a witness (R1);
    ForwardStep first names the owner of m (R2). InvStep is W1's split with one lemma call per
    branch. InvSafe is R3: a forall statement whose body mentions the two ids.
H2. Start(i): the owner is i (nothing lies between i and Succ(i)). Forward(m): the owner of m
    also owns the forwarded message. InvStep: StartStep and ForwardStep in their branches, an
    empty Elect branch. InvSafe: two leaders have the same id.
H3. StartStep:   assert Carried(s.ids, Msg(s.ids[i], Succ(i)), i);
    ForwardStep: var o: Node :| Carried(s.ids, m, o);
                 assert Carried(s.ids, Msg(m.id, Succ(m.dst)), o);
    InvStep:     if exists i: Node :: Start(s, s', i) {
                   var i: Node :| Start(s, s', i); StartStep(s, s', i);
                 } else if exists m: Msg :: Forward(s, s', m) { … } else { }
    InvSafe:     forall i: Node, j: Node | s.leader[i] && s.leader[j] ensures i == j {
                   assert s.ids[i] == s.ids[j];
                 }
*/
