// M145 | Distance-vector routing stays loop-free (4 nodes) | 10-15 min | state machine, distance vector, inductive invariant, recursive function, induction, strengthened helper, forall statement
// GOAL
//   Distance-vector routing (the Bellman-Ford rule that RIP-style routers run) on a fixed network
//   of N = 4 routers (Node: ids 0..3), all routing toward one destination, router 0. C is the
//   frozen link-cost table: C[a][b] > 0 is the cost of the link a-b (then Adj(a, b) holds and
//   Cost(a, b) = C[a][b]); 0 means no link. INF = 100 means "no route" and lies above every path
//   cost. A state has d[u], router u's distance estimate, and nh[u], its next hop (the neighbour
//   it forwards packets for 0 to). There is no network: an update is atomic and reads the
//   neighbour's current d[v] (stale advertisements come in a later problem). Init:
//   d = [0, INF, INF, INF] and nh = [0, 0, 0, 0]. Update(u, v): over a link u-v, when
//   Cost(u, v) + d[v] < d[u], set d[u] := Cost(u, v) + d[v] and nh[u] := v. Next is one Update.
//   Hop(s, u, k) is where a packet that starts at u is after k forwarding steps: u itself for
//   k = 0, otherwise k - 1 steps from nh[u]. The destination forwards to itself (nh[0] = 0 means
//   "delivered"). Safety: WF (d and nh have N entries); every router with a route (d[u] < INF)
//   delivers within 3 hops (Hop(s, u, 3) == 0); and no router u != 0 with a route is ever
//   forwarded back to itself (Hop(s, u, k) != u for every k >= 1: no forwarding loop).
//   The inductive invariant Inv is frozen: WF, d[0] == 0, nh[0] == 0, every d[u] lies in
//   0..INF, and every router u != 0 with a route has a link to its next hop and a distance at
//   least that link's cost plus the next hop's distance. InvInit (Init ==> Inv) and InvNext
//   (Inv and a Next step ==> Inv after it) are already proved. Prove InvSafe (Inv ==> Safety).
//
// GUIDE
//   Entries R1–R4, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
const N := 4
type Node = i: int | 0 <= i < N

const INF := 100

const C: seq<seq<int>> := [[0, 1, 4, 0],
                           [1, 0, 2, 5],
                           [4, 2, 0, 1],
                           [0, 5, 1, 0]]

ghost predicate Adj(a: Node, b: Node)
{
  C[a][b] > 0
}

ghost function Cost(a: Node, b: Node): int
{
  C[a][b]
}

datatype State = State(d: seq<int>, nh: seq<Node>)

ghost predicate WF(s: State)
{
  |s.d| == N && |s.nh| == N
}

ghost predicate Init(s: State)
{
  s == State([0, INF, INF, INF], [0, 0, 0, 0])
}

ghost predicate Update(s: State, s': State, u: Node, v: Node)
{
  && WF(s)
  && Adj(u, v)
  && Cost(u, v) + s.d[v] < s.d[u]
  && s' == s.(d := s.d[u := Cost(u, v) + s.d[v]], nh := s.nh[u := v])
}

ghost predicate Next(s: State, s': State)
{
  exists u: Node, v: Node :: Update(s, s', u, v)
}

ghost function Hop(s: State, u: Node, k: nat): Node
  requires WF(s)
  decreases k
{
  if k == 0 then u else Hop(s, s.nh[u], k - 1)
}

ghost predicate Safety(s: State)
{
  && WF(s)
  && (forall u: Node :: s.d[u] < INF ==> Hop(s, u, 3) == 0)
  && (forall u: Node, k: nat :: u != 0 && s.d[u] < INF && k >= 1 ==> Hop(s, u, k) != u)
}

ghost predicate Inv(s: State)
{
  && WF(s)
  && s.d[0] == 0
  && s.nh[0] == 0
  && (forall u: Node :: 0 <= s.d[u] <= INF)
  && (forall u: Node :: u != 0 && s.d[u] < INF ==>
        Adj(u, s.nh[u]) && s.d[u] >= Cost(u, s.nh[u]) + s.d[s.nh[u]])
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
  1. The 3-hop part of Safety needs no step: Dafny unfolds Hop at the literal 3 by itself, and on
     4 routers the arithmetic does the rest. The stub's error points at the other part, "no
     forwarding loop", which speaks of every k. That takes an induction on k, in a helper lemma
     outside the spec (here, above InvSafe), declared `lemma {:induction false}` as R1 is, so
     the induction is your own call. Its recursive call moves the start one hop on.           R1
  2. Decide what the helper proves. "Never back to u" cannot be carried by the induction itself:
     one hop later the start is a different router, and the packet may already sit at 0, where
     it stays. Find a quantity Inv makes non-increasing along next hops, and state the helper as
     a bound on it, for every start that has a route (the destination included) and every k.  R1
  3. The recursive call passes a different router for u, which need not be smaller in the
     default measure: give the helper a measure that does shrink.                              R3
  4. In InvSafe, one forall statement over u and k, with its own `ensures` (the loop claim),
     uses the helper one hop ahead, where the bound turns strict.                     R2, R4, W1
  Checkpoints. Empty InvSafe body (the stub): "a postcondition could not be proved on this
  return path", related locations ensures Safety(s) and the no-loop line of Safety (1 error).
  The helper without its recursive call: the same message at its `if k > 0 {`, related location
  its ensures (1 error). Without step 3: "cannot prove termination; try supplying a decreases
  clause" at the recursive call (1 error). The forall statement with an empty body, or with the
  helper called at u itself: "possible violation of postcondition of forall statement" at the
  forall's ensures (1 error). The forall statement without its ensures: no error, but the
  warning "Could not find a trigger for this quantifier" at the forall line, which the checker
  treats as a failure.
*/

lemma {:induction false} NotAbove(s: State, u: Node, k: nat)
  requires Inv(s) && s.d[u] < INF
  ensures s.d[Hop(s, u, k)] <= s.d[u]
  // WHY: the call below passes s.nh[u] for u; in the default measure (s, u, k), s stays the same,
  // so the first component that changes is u, and nh[u] need not be smaller than u.
  decreases k
{
  if k > 0 {
    // WHY: the bound must also hold at 0 (where the walk stays), so it is <=, not <.
    NotAbove(s, s.nh[u], k - 1);
  }
}

// BEGIN SPEC
lemma InvSafe(s: State)
  requires Inv(s)
  ensures Safety(s)
// END SPEC
{
  // WHY: the 3-hop part needs nothing: Hop unfolds at the literal 3, and 4 routers are few.
  forall u: Node, k: nat | u != 0 && s.d[u] < INF && k >= 1
    // WHY: without this ensures the forall has no trigger (a warning, so an error here).
    ensures Hop(s, u, k) != u
  {
    NotAbove(s, s.nh[u], k - 1);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. "No loop for any k" speaks of walks of every length: an induction on k (R1), done once in a
    helper. The quantity is the distance d: Inv's last conjunct says that each hop away from a
    router u != 0 lowers d by at least a link cost (positive), and at 0 the walk stays.
H2. lemma {:induction false} NotAbove(s: State, u: Node, k: nat) requires Inv(s) &&
    s.d[u] < INF ensures s.d[Hop(s, u, k)] <= s.d[u] decreases k, with a recursive call one hop
    on when k > 0. In InvSafe use it from nh[u] with k - 1 steps left (W1_ge and W1_never have
    the same shape).
H3. In the helper:  if k > 0 { NotAbove(s, s.nh[u], k - 1); }
    In InvSafe:     forall u: Node, k: nat | u != 0 && s.d[u] < INF && k >= 1
                      ensures Hop(s, u, k) != u
                    { NotAbove(s, s.nh[u], k - 1); }
*/
