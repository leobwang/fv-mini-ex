// M134 | OR-set: unique tags and add-wins | 8-12 min | state machine, set network, CRDT, ghost op history, set comprehension, map witness, fresh tags [R44]
// GOAL
//   An observed-remove set (OR-set) of ints is replicated on 3 nodes (ids 0, 1, 2). An entry
//   (x, t) is an element x with a tag t = Tag(node, n): the node that added it and that node's add
//   counter at the time. Replica i keeps rep[i] = Rep(adds, rems), two sets of entries; rems are
//   tombstones. Lookup(p), the set the replica shows, is every x with an entry (x, t) in p.adds
//   and not in p.rems. Add(i, x): replica i adds (x, Tag(i, ctr[i])) and increments its counter
//   ctr[i]. Remove(i, x): replica i tombstones exactly the entries for x it has seen (Observed).
//   Send(i): replica i sends its state. Merge(i, m): replica i unions a received state into its
//   own, component by component. net is the set of every message ever sent: a send adds to it and
//   a receive never removes, so messages may be lost (never received), duplicated (received
//   again) or reordered. Ghost history: ops[i] is the set of operations delivered to replica i,
//   AddOp(x, t) or RemOp(obs) with obs the entries that remove tombstoned, and each message
//   carries the ops behind its state. Eval(o) = Rep(Adds(o), Rems(o)) is the state a set of ops o
//   produces: the entries of its adds, and as tombstones the entries its removes observed. Next
//   is one step of any kind.
//   Safety: replicas with the same delivered ops show the same set (convergence), and two adds
//   anywhere with the same tag add the same element (unique tags).
//   The inductive invariant is frozen: Inv(s) says some map iss from tags to elements (the tags
//   issued so far) has Issued(s, iss). Two lemmas are already proved: InvSafe (Inv ==> Safety)
//   and ConcurrentRemove (a remove at a replica that has not received AddOp(x, t), a remove
//   concurrent with the add, observes no entry (x, t), so its RemOp never tombstones it). Prove
//   InitInv (Init ==> Inv), InvStep (Inv before a Next step ==> Inv after it) and AddWins: an add
//   of x delivered to replica i whose entry no delivered remove observed keeps x in
//   Lookup(rep[i]). With ConcurrentRemove: a concurrent remove never hides an add (add-wins).
//
// GUIDE
//   Entries R1–R5, W1, W2: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each lemma below with a hole has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
const N := 3
type Node = i: int | 0 <= i < N
type Elem = int

datatype Tag = Tag(node: Node, n: nat)
datatype Op = AddOp(x: Elem, t: Tag) | RemOp(obs: set<(Elem, Tag)>)
datatype Rep = Rep(adds: set<(Elem, Tag)>, rems: set<(Elem, Tag)>)
datatype Msg = Msg(rep: Rep, ops: set<Op>)
datatype State = State(rep: seq<Rep>, ctr: seq<nat>, ops: seq<set<Op>>, net: set<Msg>)

ghost predicate WF(s: State)
{
  |s.rep| == N && |s.ctr| == N && |s.ops| == N
}

ghost function Lookup(p: Rep): set<Elem>
{
  set e | e in p.adds && e !in p.rems :: e.0
}

// the entries of the adds in o
ghost function Adds(o: set<Op>): set<(Elem, Tag)>
{
  set op | op in o && op.AddOp? :: (op.x, op.t)
}

// the entries the removes in o tombstoned
ghost function Rems(o: set<Op>): set<(Elem, Tag)>
{
  set op, e | op in o && op.RemOp? && e in op.obs :: e
}

// the state that the ops in o produce
ghost function Eval(o: set<Op>): Rep
{
  Rep(Adds(o), Rems(o))
}

ghost predicate Init(s: State)
{
  && s.rep == [Rep({}, {}), Rep({}, {}), Rep({}, {})]
  && s.ctr == [0, 0, 0]
  && s.ops == [{}, {}, {}]
  && s.net == {}
}

ghost predicate Add(s: State, s': State, i: Node, x: Elem)
{
  && WF(s)
  && var t := Tag(i, s.ctr[i]);
  s' == s.(rep := s.rep[i := s.rep[i].(adds := s.rep[i].adds + {(x, t)})],
           ctr := s.ctr[i := s.ctr[i] + 1],
           ops := s.ops[i := s.ops[i] + {AddOp(x, t)}])
}

ghost function Observed(p: Rep, x: Elem): set<(Elem, Tag)>
{
  set e | e in p.adds && e.0 == x
}

ghost predicate Remove(s: State, s': State, i: Node, x: Elem)
{
  && WF(s)
  && s' == s.(rep := s.rep[i := s.rep[i].(rems := s.rep[i].rems + Observed(s.rep[i], x))],
              ops := s.ops[i := s.ops[i] + {RemOp(Observed(s.rep[i], x))}])
}

ghost predicate Send(s: State, s': State, i: Node)
{
  && WF(s)
  && s' == s.(net := s.net + {Msg(s.rep[i], s.ops[i])})
}

ghost predicate Merge(s: State, s': State, i: Node, m: Msg)
{
  && WF(s)
  && m in s.net
  && s' == s.(rep := s.rep[i := Rep(s.rep[i].adds + m.rep.adds, s.rep[i].rems + m.rep.rems)],
              ops := s.ops[i := s.ops[i] + m.ops])
}

ghost predicate Next(s: State, s': State)
{
  || (exists i: Node, x: Elem :: Add(s, s', i, x))
  || (exists i: Node, x: Elem :: Remove(s, s', i, x))
  || (exists i: Node :: Send(s, s', i))
  || (exists i: Node, m: Msg :: Merge(s, s', i, m))
}

// op is in some history: delivered to a replica, or carried by a message
ghost predicate InHist(s: State, op: Op)
  requires WF(s)
{
  || (exists i: Node :: op in s.ops[i])
  || (exists m: Msg :: m in s.net && op in m.ops)
}

ghost predicate Safety(s: State)
{
  && WF(s)
  && (forall i: Node, k: Node :: s.ops[i] == s.ops[k] ==> Lookup(s.rep[i]) == Lookup(s.rep[k]))
  && (forall x: Elem, y: Elem, t: Tag :: InHist(s, AddOp(x, t)) && InHist(s, AddOp(y, t)) ==> x == y)
}

// iss maps every tag issued so far to the element it was issued for:
ghost predicate Issued(s: State, iss: map<Tag, Elem>)
{
  && WF(s)
  // each replica's state is what the ops delivered to it produce
  && (forall i: Node :: s.rep[i] == Eval(s.ops[i]))
  // each message's state is what the ops it carries produce
  && (forall m: Msg :: m in s.net ==> m.rep == Eval(m.ops))
  // an add delivered to a replica used an issued tag, issued for its element
  && (forall i: Node, x: Elem, t: Tag :: AddOp(x, t) in s.ops[i] ==> t in iss && iss[t] == x)
  // an add carried by a message used an issued tag, issued for its element
  && (forall m: Msg, x: Elem, t: Tag :: m in s.net && AddOp(x, t) in m.ops ==> t in iss && iss[t] == x)
  // every issued tag is below its node's counter, so the next tag a node issues is fresh
  && (forall t: Tag :: t in iss ==> t.n < s.ctr[t.node])
}

ghost predicate Inv(s: State)
{
  exists iss: map<Tag, Elem> :: Issued(s, iss)
}

lemma InvSafe(s: State)
  requires Inv(s)
  ensures Safety(s)
{
}

// no remove delivered to replica i tombstoned the entry (x, t)
ghost predicate Unobserved(s: State, i: Node, x: Elem, t: Tag)
  requires WF(s)
{
  forall op :: op in s.ops[i] && op.RemOp? ==> (x, t) !in op.obs
}

// a remove at replica j that has not received AddOp(x, t) cannot observe (x, t)
lemma ConcurrentRemove(s: State, j: Node, x: Elem, t: Tag)
  requires Inv(s)
  requires AddOp(x, t) !in s.ops[j]
  ensures (x, t) !in Observed(s.rep[j], x)
{
}
// END SPEC

/* SKELETON · InitInv
  1. Inv(s) is an exists over a map of issued tags. Which tags have been issued at the start?
     Give that map as the witness, in one assert of Issued.                                     R1
  Checkpoints. Empty body: "a postcondition could not be proved on this return path", related
  location "this proposition could not be proved" at the exists line of Inv.
*/

// BEGIN SPEC
lemma InitInv(s: State)
  requires Init(s)
  ensures Inv(s)
// END SPEC
{
  // WHY: no tag is issued yet; the verifier never invents the witness of an exists.
  assert Issued(s, map[]);
}

/* SKELETON · InvStep
  1. Name the witness of Inv(s): a map iss with Issued(s, iss).                                R2
  2. Split Next in two: Add steps (name i and x with :|, typed), and everything else. Only Add
     issues a tag; Remove, Send and Merge change no tag, so one else branch covers all three.   R3
  3. Add(i, x) branch: which tag did the step issue, and for which element? The new witness is
     iss with that one key added. It is fresh: the last conjunct of Issued puts every issued
     tag of node i below ctr[i], so the update overwrites nothing. Name the new map with a var,
     then assert Issued of the next state at it.                                       R4, R1, W1
  4. else branch: assert Issued of the next state at the same iss.                         R1, W1
  Checkpoints. Without step 3's assert: "a postcondition could not be proved on this return
  path", reported at the if line, related location the exists line of Inv. Without step 4's
  assert: the same, reported at the "} else {" line. The old iss in the Add branch: "assertion
  might not hold" once, related location the conjunct "an add delivered to a replica used an
  issued tag". The key Tag(i, s'.ctr[i]) (the counter after the step): "assertion might not
  hold" twice, related locations that conjunct and the last one ("every issued tag is below its
  node's counter"). Untyped `var i, x :|`: "value does not satisfy the subset constraints of
  'Node'" twice, at the :| line and at the line that names the new map. One branch per kind of
  step (four in all) also verifies, at about 1.2 times the cost.
*/

// BEGIN SPEC
lemma InvStep(s: State, s': State)
  requires Inv(s) && Next(s, s')
  ensures Inv(s')
// END SPEC
{
  var iss :| Issued(s, iss);
  if exists i: Node, x: Elem :: Add(s, s', i, x) {
    var i: Node, x: Elem :| Add(s, s', i, x);
    // WHY: the new tag is fresh (every key of iss for node i is below ctr[i]), so adding it
    // changes no old key. Naming the map first keeps the solver's cost steady across seeds.
    var iss' := iss[Tag(i, s.ctr[i]) := x];
    assert Issued(s', iss');
  } else {
    // WHY: Remove, Send and Merge issue no tag, so one branch with the same map covers all
    // three.
    assert Issued(s', iss);
  }
}

/* SKELETON · AddWins
  1. Inv(s) is known, and the verifier uses the facts inside it (rep[i] == Eval(ops[i])) by
     itself: no name needed.                                                                  W2
  2. x is in Lookup(rep[i]) when some entry e with e.0 == x is in adds and not in rems. The
     verifier never invents that entry. Which entry is it? Mention it: assert it is in
     rep[i].adds.                                                                         R5, W2
  Checkpoints. Empty body: "a postcondition could not be proved on this return path", related
  location the ensures x in Lookup(s.rep[i]).
*/

// BEGIN SPEC
lemma AddWins(s: State, i: Node, x: Elem, t: Tag)
  requires Inv(s)
  requires AddOp(x, t) in s.ops[i]
  requires Unobserved(s, i, x, t)
  ensures x in Lookup(s.rep[i])
// END SPEC
{
  // WHY: Lookup is a set comprehension; its witness entry (x, t) must appear in the proof.
  assert (x, t) in s.rep[i].adds;
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. All three lemmas need a term the verifier will not invent: a witness map for Inv's exists
    (R1), or an entry for Lookup's set comprehension (R5). InvStep has the shape of W1: name
    the old map (R2), split on Add (R3), give each branch its map.
H2. Init: no tag is issued yet, so the empty map. Add(i, x) issues Tag(i, s.ctr[i]) for x: the
    old map with that key set to x (R4). Every other step: the old map. AddWins: the entry
    (x, t) itself.
H3. The Add branch of InvStep, after naming i and x:
      var iss' := iss[Tag(i, s.ctr[i]) := x];
      assert Issued(s', iss');
    The map can also go inline in the assert, but then its cost swings with the solver's
    random seed (see Traps in cheatsheet.md).
*/
