// M138 | AS-path loop detection keeps BGP routes simple | 8-12 min | state machine, set network, inductive invariant, recursive predicate, induction, helper lemma, forall statement
// GOAL
//   BGP route announcement between 4 autonomous systems (ASes: independently run networks, ids
//   0..3), reduced to RFC 4271 §9.1.2 AS_PATH loop detection. Links join every pair except 0-2
//   (Adj). AS 0 originates the one destination. An advertisement Adv(from, path) says "AS from
//   reaches the destination along the ASes in path", nearest first. best[u] is u's chosen path
//   ([] = no route). The network net is the set of every advertisement ever sent (a SetNetwork:
//   a receive never removes, so messages may be lost, duplicated, reordered or delayed). Init:
//   best is [[0], [], [], []] and net is empty. Announce(u): u, having a route, sends
//   Adv(u, best[u]). Recv(u, m): u takes an m in net from a neighbour (Adj(u, m.from)), rejects
//   it if u already occurs in m.path (loop detection), and otherwise sets best[u] := [u] + m.path,
//   replacing any route it had (route preference is not modeled, so the proof covers every
//   preference policy). Next is one step of either kind. Safety: every chosen path is
//   ValidPath(u, ·): it starts at u, ends at 0, repeats no AS (NoRepeat), and consecutive ASes
//   are adjacent.
//   Route(u, p) is a path as the protocol builds it, one hop at a time: [0] at the origin, or u
//   in front of a Route p[1..] from a neighbour p[1] that does not contain u. The inductive
//   invariant Inv is frozen: WF (best has N = 4 entries), every chosen path is a Route, and
//   every advertisement in net carries a Route from its sender. InvInit (Init ==> Inv) and
//   InvNext (Inv and a Next step ==> Inv after it) are already proved: Dafny unfolds Route one
//   level by itself. Prove InvSafe (Inv ==> Safety): a path checked hop by hop is a ValidPath,
//   a fact about the whole path, and that takes an induction along the path.
//
// GUIDE
//   Entries R1–R3, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
const N := 4
type AS = i: int | 0 <= i < N

ghost predicate Adj(a: AS, b: AS)
{
  a != b && !(a == 0 && b == 2) && !(a == 2 && b == 0)
}

ghost predicate NoRepeat(p: seq<AS>)
{
  forall i, j :: 0 <= i < j < |p| ==> p[i] != p[j]
}

ghost predicate ValidPath(u: AS, p: seq<AS>)
{
  && |p| >= 1
  && p[0] == u
  && p[|p| - 1] == 0
  && NoRepeat(p)
  && (forall i :: 0 <= i < |p| - 1 ==> Adj(p[i], p[i + 1]))
}

ghost predicate Route(u: AS, p: seq<AS>)
  decreases |p|
{
  && |p| >= 1
  && p[0] == u
  && if |p| == 1 then u == 0
     else Adj(u, p[1]) && u !in p[1..] && Route(p[1], p[1..])
}

datatype Msg = Adv(from: AS, path: seq<AS>)

datatype State = State(best: seq<seq<AS>>, net: set<Msg>)

ghost predicate WF(s: State)
{
  |s.best| == N
}

ghost predicate Init(s: State)
{
  s.best == [[0], [], [], []] && s.net == {}
}

ghost predicate Announce(s: State, s': State, u: AS)
{
  && WF(s)
  && s.best[u] != []
  && s' == s.(net := s.net + {Adv(u, s.best[u])})
}

ghost predicate Recv(s: State, s': State, u: AS, m: Msg)
{
  && WF(s)
  && m in s.net
  && Adj(u, m.from)
  && u !in m.path
  && s' == s.(best := s.best[u := [u] + m.path])
}

ghost predicate Next(s: State, s': State)
{
  || (exists u: AS :: Announce(s, s', u))
  || (exists u: AS, m: Msg :: Recv(s, s', u, m))
}

ghost predicate Safety(s: State)
{
  && WF(s)
  && forall u: AS :: s.best[u] != [] ==> ValidPath(u, s.best[u])
}

ghost predicate Inv(s: State)
{
  && WF(s)
  && (forall u: AS :: s.best[u] != [] ==> Route(u, s.best[u]))
  && (forall m :: m in s.net ==> Route(m.from, m.path))
}

lemma InvInit(s: State)
  requires Init(s)
  ensures Inv(s)
{
}

lemma InvNext(s: State, s': State)
  requires Inv(s) && Next(s, s')
  ensures Inv(s')
{
}
// END SPEC

/* SKELETON · InvSafe
  1. Safety asks ValidPath(u, best[u]); Inv gives only Route(u, best[u]). Write a helper lemma
     outside the spec (here, above InvSafe): requires Route(u, p), ensures ValidPath(u, p).
     Declare it `lemma {:induction false}`, as R1 does, so the induction is your own call. Its
     body is an induction along the path: when |p| > 1, call the lemma on the rest
     (p[1], p[1..]). Then ValidPath of the rest is known, and with the hop's own checks
     (Adj(u, p[1]) and u !in p[1..]) Dafny gets each part of ValidPath(u, p).                 R1
  2. The recursive call passes p[1] for u, which need not be smaller: give the helper
     decreases |p|.                                                                            R2
  3. In InvSafe, one forall statement calls the helper at every u that has a route.        R3, W1
  Checkpoints. Empty InvSafe body (the stub): "a postcondition could not be proved on this
  return path", related locations ensures Safety(s) and the forall line of Safety. The helper
  without its recursive call: three such errors at its `if |p| > 1 {`, related locations its
  ensures and, one each, p[|p| - 1] == 0, NoRepeat(p) (with the forall line of NoRepeat) and
  the adjacency forall of ValidPath. Without step 2: "cannot prove termination; try supplying a
  decreases clause" at the recursive call. Steps 1–2 without step 3: the stub's error.
*/

lemma {:induction false} RouteIsValid(u: AS, p: seq<AS>)
  requires Route(u, p)
  ensures ValidPath(u, p)
  // WHY: the call below passes p[1] for u; the default measure (u, p) compares u first.
  decreases |p|
{
  if |p| > 1 {
    RouteIsValid(p[1], p[1..]);
  }
}

// BEGIN SPEC
lemma InvSafe(s: State)
  requires Inv(s)
  ensures Safety(s)
// END SPEC
{
  forall u: AS | s.best[u] != [] {
    RouteIsValid(u, s.best[u]);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Route is checked one hop at a time; ValidPath speaks of the whole path. Bridging them takes
    an induction on the path (R1), done once in a helper lemma, then used for every u (R3).
H2. lemma {:induction false} RouteIsValid(u: AS, p: seq<AS>) requires Route(u, p)
    ensures ValidPath(u, p) decreases |p|, with a recursive call on the rest when |p| > 1
    (W1_climb has the same shape).
H3. In the helper, when |p| > 1: RouteIsValid(p[1], p[1..]);
    In InvSafe, the forall statement ranges over the u for which Inv gives Route(u, s.best[u]).
*/
