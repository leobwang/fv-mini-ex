// M129 | Lock server refines one lock | 10-15 min | refinement, abstraction function, let such that in a function, function precondition, stuttering, spec-step witness
// GOAL
//   The epoch lock server of M127 refines ONE lock: seen through an abstraction function Abs,
//   every step of the protocol is a step of a tiny spec machine, or leaves Abs unchanged (a
//   stutter). Protocol: 3 nodes (ids 0, 1, 2); node i has held[i] (it holds the lock) and
//   epoch[i] (a nat: the epoch at which it last got the lock). net is the set of every message
//   ever sent: a send adds to it and a receive never removes, so messages may be lost (never
//   received), duplicated (received again) or reordered. Init: node 0 holds at epoch 1, the others
//   are at epoch 0, net is empty. Release(i, j): holder i lets go and sends Grant(j, epoch[i] + 1).
//   Accept(m): a grant in net above epoch[m.dst] makes m.dst the holder at epoch m.epoch. Next is
//   one step of either kind. Inv(s) says some epoch e and place loc (HeldBy(n): node n holds it,
//   or InFlight(g): grant g carries it) have LockAt(s, e, loc); InitInv and InvStep are proved.
//   Spec machine: its state is an Option<Node>, Some(i) (node i holds the one lock) or None (the
//   lock is free). SpecInit: Some(0). SpecAcquire(i): None to Some(i). SpecRelease(i): Some(i) to
//   None. SpecNext is one step of either kind.
//   Write the body of Abs(s), defined only where Inv(s) holds. Then prove RefinesInit (Init maps
//   to SpecInit) and RefinesStep (a Next step maps to a SpecNext step or a stutter). AbsHolder
//   and AbsFree are frozen with empty bodies: the verifier must prove them from your Abs (a holder
//   i gives Some(i), no holder gives None), so a constant Abs fails.
//
// GUIDE
//   Entries R1–R3, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Abs and each lemma below with a hole have a SKELETON: the order in which those entries are used.

// BEGIN SPEC
const N := 3
type Node = i: int | 0 <= i < N

datatype Msg = Grant(dst: Node, epoch: nat)

datatype State = State(held: seq<bool>, epoch: seq<nat>, net: set<Msg>)

ghost predicate WF(s: State)
{
  |s.held| == N && |s.epoch| == N
}

ghost predicate Init(s: State)
{
  s.held == [true, false, false] && s.epoch == [1, 0, 0] && s.net == {}
}

ghost predicate Release(s: State, s': State, i: Node, j: Node)
{
  && WF(s)
  && s.held[i]
  && s' == s.(held := s.held[i := false], net := s.net + {Grant(j, s.epoch[i] + 1)})
}

ghost predicate Accept(s: State, s': State, m: Msg)
{
  && WF(s)
  && m in s.net
  && m.epoch > s.epoch[m.dst]
  && s' == s.(held := s.held[m.dst := true], epoch := s.epoch[m.dst := m.epoch])
}

ghost predicate Next(s: State, s': State)
{
  || (exists i: Node, j: Node :: Release(s, s', i, j))
  || (exists m: Msg :: Accept(s, s', m))
}

datatype Loc = HeldBy(node: Node) | InFlight(grant: Msg)

// The lock is at loc and the current epoch is e:
ghost predicate LockAt(s: State, e: nat, loc: Loc)
{
  && WF(s)
  // the holders are exactly the node loc names (none when it is in flight)
  && (forall i: Node :: s.held[i] <==> loc == HeldBy(i))
  // a holder is at epoch e
  && (loc.HeldBy? ==> s.epoch[loc.node] == e)
  // a grant in flight is in the network, one epoch ahead
  && (loc.InFlight? ==> loc.grant in s.net && loc.grant.epoch == e + 1)
  // every message above epoch e is the grant in flight
  && (forall m :: m in s.net ==> m.epoch <= e || loc == InFlight(m))
  // every message at or below epoch e is stale: its receiver is already at its epoch or later
  && (forall m :: m in s.net && m.epoch <= e ==> m.epoch <= s.epoch[m.dst])
}

ghost predicate Inv(s: State)
{
  exists e: nat, loc: Loc :: LockAt(s, e, loc)
}

lemma InitInv(s: State)
  requires Init(s)
  ensures Inv(s)
{
  assert LockAt(s, 1, HeldBy(0));
}

lemma InvStep(s: State, s': State)
  requires Inv(s) && Next(s, s')
  ensures Inv(s')
{
  var e: nat, loc: Loc :| LockAt(s, e, loc);
  if exists i: Node, j: Node :: Release(s, s', i, j) {
    var i: Node, j: Node :| Release(s, s', i, j);
    assert LockAt(s', e, InFlight(Grant(j, e + 1)));
  } else {
    var m: Msg :| Accept(s, s', m);
    assert LockAt(s', e + 1, HeldBy(m.dst));
  }
}

// The spec machine: one lock, held by one node or free.
datatype Option<T> = None | Some(val: T)

ghost predicate SpecInit(a: Option<Node>)
{
  a == Some(0)
}

ghost predicate SpecAcquire(a: Option<Node>, a': Option<Node>, i: Node)
{
  a == None && a' == Some(i)
}

ghost predicate SpecRelease(a: Option<Node>, a': Option<Node>, i: Node)
{
  a == Some(i) && a' == None
}

ghost predicate SpecNext(a: Option<Node>, a': Option<Node>)
{
  || (exists i: Node :: SpecAcquire(a, a', i))
  || (exists i: Node :: SpecRelease(a, a', i))
}
// END SPEC

/* SKELETON · Abs
  1. Inv(s) is known here (Abs's requires) and is an exists. Name its witnesses inside the body:
     var e: nat, loc: Loc :| LockAt(s, e, loc); followed by the function's value.             R1
  2. The value: where does loc say the lock is? Held by a node n is the spec state Some(n);
     in flight in a grant is None (the one lock is free while it travels).                    R1
  Checkpoints. Abs always None, as in the stub, with RefinesInit and RefinesStep done: three
  errors, "a postcondition could not be proved on this return path" in AbsHolder (related
  location its ensures Abs(s) == Some(i)) and in RefinesInit (related location a == Some(0) in
  SpecInit), and "assertion might not hold" at the SpecRelease assert of RefinesStep (related
  location a == Some(i) && a' == None). Some(0) instead of Some(loc.node): two errors, in
  AbsHolder and at that SpecRelease assert.
*/

// BEGIN SPEC
ghost function Abs(s: State): Option<Node>
  requires Inv(s)
{
// END SPEC
  // WHY: Inv(s) is an exists; :| names its witnesses. The holders conjunct of LockAt fixes loc,
  // so which witness Dafny picks does not matter.
  var e: nat, loc: Loc :| LockAt(s, e, loc);
  if loc.HeldBy? then Some(loc.node) else None
}

// BEGIN SPEC
// Abs pinned down: it names the holder, or None when nobody holds.
lemma AbsHolder(s: State, i: Node)
  requires Inv(s) && s.held[i]
  ensures Abs(s) == Some(i)
{
}

lemma AbsFree(s: State)
  requires Inv(s) && forall i: Node :: !s.held[i]
  ensures Abs(s) == None
{
}
// END SPEC

/* SKELETON · RefinesInit
  1. The first ensures is Inv(s), and Abs(s) in the second one needs it too (Abs's requires).
     One call of a given lemma supplies it. SpecInit(Abs(s)) then follows with no further
     step.                                                                                     R2
  Checkpoints. Empty body: one error, "a postcondition could not be proved on this return
  path", related locations ensures Inv(s) and the exists line of Inv.
*/

// BEGIN SPEC
lemma RefinesInit(s: State)
  requires Init(s)
  ensures Inv(s)
  ensures SpecInit(Abs(s))
{
// END SPEC
  InitInv(s);
}

/* SKELETON · RefinesStep
  1. Inv(s') first: the first ensures, and Abs(s') needs it. One call of a given lemma.        R2
  2. Split Next into its two steps, and in each branch name that step's parameters with :|
     (i and j for Release, m for Accept), as in M127.                                         W1
  3. Release(i, j) branch: which spec step is this, for which node? SpecNext is an exists over
     the node, so assert that spec step at Abs(s), Abs(s') and the node.                      W1
  4. Accept(m) branch: which spec step, for which node? The verifier works out Abs(s) by
     itself (m is above epoch[m.dst], so under Inv m is the grant in flight and nobody holds),
     but not Abs(s'): first call the pinning lemma that says who holds in s'. Then assert the
     spec step as in step 3.                                                              R3, W1
  Checkpoints. Without step 1: two errors, "function precondition could not be proved" at
  the Release branch's assert (related location requires Inv(s) of Abs) and "a precondition for
  this call could not be proved" at the pinning-lemma call; both also point at the exists line
  of Inv. (A failed check is assumed afterwards, so ensures Inv(s') is not reported.)
  Without step 3's assert: "a postcondition could not be proved on this return path", reported
  at the if line, related location the SpecNext ensures. Without step 4's lemma call: one
  error, "assertion might not hold" at the spec-step assert, related location
  a == None && a' == Some(i) in SpecAcquire (it is the a' == Some(i) half that fails).
*/

// BEGIN SPEC
lemma RefinesStep(s: State, s': State)
  requires Inv(s) && Next(s, s')
  ensures Inv(s')
  ensures SpecNext(Abs(s), Abs(s')) || Abs(s) == Abs(s')
{
// END SPEC
  InvStep(s, s');  // WHY: Abs(s') is defined only where Inv(s') is known
  if exists i: Node, j: Node :: Release(s, s', i, j) {
    var i: Node, j: Node :| Release(s, s', i, j);
    assert SpecRelease(Abs(s), Abs(s'), i);
  } else {
    var m: Msg :| Accept(s, s', m);
    // WHY: Abs(s') is a :| choice; the verifier does not match it to the new holder by itself
    AbsHolder(s', m.dst);
    assert SpecAcquire(Abs(s), Abs(s'), m.dst);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Abs names Inv's witnesses with :| inside the function body (R1). Both lemmas start with the
    given lemma that proves Inv of each state Abs is applied to (R2). RefinesStep then has W1's
    shape: split Next, give the spec step's parameter, and call a pinning lemma where the
    verifier cannot evaluate Abs by itself (R3).
H2. Abs: Some(n) when loc is HeldBy(n), None when the lock is in flight. RefinesInit: InitInv.
    RefinesStep: InvStep first; Release(i, j) is SpecRelease at node i; Accept(m) is
    SpecAcquire at node m.dst, after AbsHolder(s', m.dst).
H3. Abs:          var e: nat, loc: Loc :| LockAt(s, e, loc);
                  if loc.HeldBy? then Some(loc.node) else None
    RefinesInit:  InitInv(s);
    RefinesStep:  InvStep(s, s');
                  if exists i: Node, j: Node :: Release(s, s', i, j) {
                    var i: Node, j: Node :| Release(s, s', i, j);
                    assert SpecRelease(Abs(s), Abs(s'), i);
                  } else { var m: Msg :| Accept(s, s', m); AbsHolder(s', m.dst); … }
*/
