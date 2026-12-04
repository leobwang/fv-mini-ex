// M127 | Epoch lock server | 8-12 min | state machine, set network, inductive invariant, exists witness, assign such that, case split on Next
// GOAL
//   A lock passes between 3 nodes (ids 0, 1, 2) by messages. Node i has held[i] (it holds the
//   lock) and epoch[i] (a nat: the epoch at which it last got the lock, 0 if it never did). The
//   network net is the set of every Grant(dst, epoch) message ever sent: a send adds to it and a
//   receive never removes, so messages may be lost (never received), duplicated (received again)
//   or reordered. Init: node 0 holds at epoch 1, the others are at epoch 0, net is empty.
//   Release(i, j): holder i lets go and sends Grant(j, epoch[i] + 1). Accept(m): a grant in net
//   with an epoch above epoch[m.dst] makes m.dst the holder at epoch m.epoch. Next is one step of
//   either kind. Safety: at most one holder.
//   The inductive invariant is frozen: Inv(s) says there are an epoch e and a place loc of the lock
//   (HeldBy(n): node n holds it, or InFlight(g): grant g carries it) with LockAt(s, e, loc).
//   InvSafe (Inv ==> Safety) is already proved. Prove the other two obligations: InitInv
//   (Init ==> Inv) and InvStep (Inv before a Next step ==> Inv after it). Inv is an exists, and the
//   verifier never invents its e and loc: you supply them.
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

ghost predicate Safety(s: State)
{
  && WF(s)
  && forall i: Node, j: Node :: s.held[i] && s.held[j] ==> i == j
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

lemma InvSafe(s: State)
  requires Inv(s)
  ensures Safety(s)
{
}
// END SPEC

/* SKELETON · InitInv
  1. Inv(s) is an exists over an epoch and a place. Give one witness pair, as one assert of
     LockAt at it: the epoch node 0 starts with, and the lock held by node 0.                   R1
  Checkpoints. Empty body: "a postcondition could not be proved on this return path", related
  location "this proposition could not be proved" at the exists line of Inv. Epoch 0 instead:
  "assertion might not hold", related location the "a holder is at epoch e" conjunct.
*/

// BEGIN SPEC
lemma InitInv(s: State)
  requires Init(s)
  ensures Inv(s)
// END SPEC
{
  assert LockAt(s, 1, HeldBy(0));
}

/* SKELETON · InvStep
  1. Name the witnesses of Inv(s): an epoch e and a place loc with LockAt(s, e, loc). Write
     e's type in the :| (var e: nat, loc: Loc :| …): e + 1 comes later, and an untyped e would
     then be an int.                                                                           R2
  2. Split Next into its two steps, and in each branch name that step's parameters with :|
     (i and j for Release, m for Accept).                                                      R3
  3. Release(i, j) branch: where is the lock after i lets go, and does the epoch change?
     Assert LockAt of the next state at that new pair.                                     R1, W1
  4. Accept(m) branch: m is above epoch[m.dst], so the stale-message conjunct (read backwards)
     gives m.epoch > e, "every message above epoch e" then makes m the grant in flight
     (loc == InFlight(m)), and the in-flight conjunct gives m.epoch == e + 1. Where is the lock
     now, at which epoch? Assert LockAt of the next state at that new pair.                R1, W1
  Checkpoints. Without step 3's assert: "a postcondition could not be proved on this return
  path", reported at the if line, related location the exists line of Inv. A wrong witness
  gives "assertion might not hold" once per conjunct that fails, each with that conjunct as
  related location. The old place in the Release branch (LockAt(s', e, loc)): twice, at the
  holders conjunct (forall i: Node :: s.held[i] <==> …) and at "every message above epoch e".
  The old epoch in the Accept branch: twice, at "a holder is at epoch e" and at "every
  message above epoch e". Without the type (var e, loc :| …): "value does not satisfy the
  subset constraints of 'nat'" at the :| line and at each LockAt with e (and two "assertion
  might not hold" in the Accept branch), because e + 1 is passed as a nat, which makes an
  untyped e an int. i, j and m get their types from Release and Accept.
*/

// BEGIN SPEC
lemma InvStep(s: State, s': State)
  requires Inv(s) && Next(s, s')
  ensures Inv(s')
// END SPEC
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

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Both lemmas only need witnesses for Inv's exists (R1). InvStep has the shape of W1: name
    the old witnesses (R2), split on the step (R3), give a new witness in each branch.
H2. Init: epoch 1, lock held by node 0. Release(i, j): epoch e, lock in flight in
    Grant(j, e + 1) (i holds, so epoch[i] == e). Accept(m): epoch e + 1, held by m.dst.
H3. InitInv:  assert LockAt(s, 1, HeldBy(0));
    InvStep:  var e: nat, loc: Loc :| LockAt(s, e, loc);
              if exists i: Node, j: Node :: Release(s, s', i, j) {
                var i: Node, j: Node :| Release(s, s', i, j);
                assert LockAt(s', e, InFlight(Grant(j, e + 1)));
              } else { var m: Msg :| Accept(s, s', m); … }
*/
