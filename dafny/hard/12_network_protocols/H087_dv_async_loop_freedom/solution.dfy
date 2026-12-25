// H087 | Asynchronous distance vector is loop-free (n routers) | 60-100 min | state machine, set network, distance vector, stale messages, invariant design, induction, set cardinality, counting measure, trace induction, forall statement, milestones
// GOAL
//   Distance-vector routing (the Bellman-Ford rule behind RIP) on a network of ANY size, where
//   distances travel as messages that may arrive late. The Constants c fix the network: c.n
//   routers, the integers 0 .. c.n - 1, and a link-cost table c.cost. Adj(c, a, b) holds when a
//   and b are routers and c.cost[a][b] > 0; that entry is the cost of the link a-b, Cost(c, a, b).
//   Costs never change. Every router routes toward one destination, router 0. INF = 1000000
//   means "no route". A state has d[u], router u's distance estimate, nh[u], its next hop (the
//   neighbour it forwards packets for 0 to), and net. A message Adv(v, dv) says "router v
//   advertised the distance dv".
//   Channel model: SetNetwork. net is the set of every message ever sent; sending adds to it,
//   receiving needs m in net and never removes it (so messages may be lost, duplicated,
//   reordered or delayed: an advertisement may be stale).
//   WF(c, s): c.n >= 1, d and nh have c.n entries, and every next hop is a router. Init: WF,
//   d[0] = 0, d[u] = INF for every other router, every nh[u] = 0, net empty. Advertise(u):
//   router u sends Adv(u, d[u]). Receive(u, m): router u (any router, 0 included: it runs the
//   same rule) takes an advertisement m = Adv(v, dv) from net with Adj(c, u, v), and if
//   Cost(c, u, v) + dv < d[u] it sets d[u] := Cost(c, u, v) + dv and nh[u] := v (a worse offer
//   is no step, even from the current next hop: unlike real RIP, this model never raises a
//   distance). Next is one Advertise or one Receive.
//   Hop(c, s, u, k) is where a packet that starts at u is after k forwarding steps: u itself for
//   k = 0, otherwise k - 1 steps from nh[u]. Safety: WF; no router u != 0 with a route
//   (d[u] < INF) is ever forwarded back to itself (Hop(c, s, u, k) != u for every k >= 1: no
//   forwarding loop); and every router with a route delivers within c.n - 1 hops
//   (Hop(c, s, u, c.n - 1) == 0). IsTrace(c, t): the run t starts in Init and each state follows
//   from the one before by Next. Prove TraceSafe: every state of every run is safe. Safety is
//   not inductive, so you design the invariant Inv (outside the frozen spec; the stub's `true`
//   is a placeholder). The MILESTONEs are optional lemmas over it. TraceSafe carries
//   {:induction false}, so Dafny tries no induction of its own: the induction over the run is
//   yours.
//
// GUIDE
//   Entries R1–R6 and W1–W2: one per construct, each an experiment (toggle its step, see the
//   error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
const INF := 1000000

datatype Constants = Constants(n: nat, cost: seq<seq<int>>)

ghost predicate Adj(c: Constants, a: nat, b: nat)
{
  && a < c.n && b < c.n
  && a < |c.cost| && b < |c.cost[a]|
  && c.cost[a][b] > 0
}

ghost function Cost(c: Constants, a: nat, b: nat): int
  requires Adj(c, a, b)
{
  c.cost[a][b]
}

datatype Msg = Adv(src: nat, dist: int)

datatype State = State(d: seq<int>, nh: seq<nat>, net: set<Msg>)

ghost predicate WF(c: Constants, s: State)
{
  && c.n >= 1
  && |s.d| == c.n
  && |s.nh| == c.n
  && (forall u: nat :: u < c.n ==> s.nh[u] < c.n)
}

ghost predicate Init(c: Constants, s: State)
{
  && WF(c, s)
  && s.d[0] == 0
  && (forall u: nat :: 1 <= u < c.n ==> s.d[u] == INF)
  && (forall u: nat :: u < c.n ==> s.nh[u] == 0)
  && s.net == {}
}

ghost predicate Advertise(c: Constants, s: State, s': State, u: nat)
{
  && WF(c, s)
  && u < c.n
  && s' == s.(net := s.net + {Adv(u, s.d[u])})
}

ghost predicate Receive(c: Constants, s: State, s': State, u: nat, m: Msg)
{
  && WF(c, s)
  && u < c.n
  && m in s.net
  && Adj(c, u, m.src)
  && Cost(c, u, m.src) + m.dist < s.d[u]
  && s' == s.(d := s.d[u := Cost(c, u, m.src) + m.dist], nh := s.nh[u := m.src])
}

ghost predicate Next(c: Constants, s: State, s': State)
{
  || (exists u: nat :: Advertise(c, s, s', u))
  || (exists u: nat, m: Msg :: Receive(c, s, s', u, m))
}

ghost function Hop(c: Constants, s: State, u: nat, k: nat): nat
  requires WF(c, s) && u < c.n
  ensures Hop(c, s, u, k) < c.n
  decreases k
{
  if k == 0 then u else Hop(c, s, s.nh[u], k - 1)
}

ghost predicate Safety(c: Constants, s: State)
{
  && WF(c, s)
  && (forall u: nat, k: nat :: 1 <= u < c.n && s.d[u] < INF && k >= 1 ==> Hop(c, s, u, k) != u)
  && (forall u: nat :: u < c.n && s.d[u] < INF ==> Hop(c, s, u, c.n - 1) == 0)
}

ghost predicate IsTrace(c: Constants, t: seq<State>)
{
  && |t| >= 1
  && Init(c, t[0])
  && (forall k :: 0 <= k < |t| - 1 ==> Next(c, t[k], t[k + 1]))
}
// END SPEC

/* SKELETON · TraceSafe
  Safety is not inductive: a Receive adopts an advertisement, and Safety says nothing about the
  advertisements in flight. Design Inv and prove the milestones below TraceSafe first.
  1. Inv is yours. Write one conjunct per line, each starting with &&, so that an error's
     related location names one line. Run InvNext (empty body) and read its errors: each names
     the conjunct that some step broke. The solution has six roles (the formulas are yours; H3
     has them):
       the lengths and the next-hop range (WF), so every index is in range;
       what router 0's distance is;
       what router 0's next hop is;
       a floor under every distance (router 0 runs the same rule as everybody: what stops an
         offer from undercutting it?);
       the next-hop conjunct: what one hop along nh does to d, for a router u != 0 with a route;
       the message conjunct: what every Adv(v, dv) in net says about v's CURRENT distance. The
         advertisement may be old: what has happened to d[v] since v sent it?                R1
  2. InvInit and InvNext: with a good Inv both empty bodies verify.
  3. No forwarding loop (Safety's second line), as in M145: a helper bounds d after any number
     of hops from every start with a route (induction on k, the recursive call one hop on);
     InvSafe uses it one hop ahead, where the bound turns strict, in a forall statement.  R2, R3
  4. Deliver (milestone): its recursive call goes one hop on, at nh[u] with one hop fewer.
     Decide what S becomes there (why is u no longer needed in it?) and give the lemma a
     measure. At u == 0 there is no hop to take: the walk sits at 0, and that it stays there
     is a small induction of its own.                                                       R4
  5. Delivery within c.n - 1 hops: call Deliver with k = c.n - 1 and a set that holds every
     router 1 .. c.n - 1 and has c.n - 1 members. Build that set by recursion, and prove its
     members and its size in one lemma (a set comprehension over plain ints fails: Traps). R5, W1
  6. InvSafe: the forall statement of step 3, then one over u for delivery (steps 4-5).     R3
  7. InvAt: induction on the index k, the recursive call at k - 1; InvNext then gives Inv at
     k (Traps: here Dafny does not even need that call).                                     R6
  8. TraceSafe: a forall statement over the indices of t; in its body InvAt, then InvSafe.  W2
  Checkpoints (measured on the solution, one change at a time).
  - The stub as given: 7 errors, all "a postcondition could not be proved on this return
    path" at an opening brace: TraceSafe and Deliver once each, InvSafe five times (related
    locations: the three length/range lines of WF and Safety's two quantified lines).
  - TraceSafe empty, everything else solved: 1 error, the same message at its opening brace,
    related location its ensures.
  - Inv without the message conjunct: InvNext reports that message at its opening brace,
    related locations router 0's distance conjunct, the floor and the next-hop conjunct (the
    summary counts 3 errors). Without the floor: 1 error in InvNext, related location router
    0's distance conjunct. Without router 0's distance conjunct: 1 error, related location
    router 0's next-hop conjunct. Without router 0's next-hop conjunct: InvNext verifies, but
    the two small inductions of steps 3 and 4 fail (3 errors).
  - Deliver passing S itself to the recursive call: "a precondition for this call could not be
    proved", related location requires |S| <= k (1 error). No measure: "cannot prove
    termination; try supplying a decreases clause" at the recursive call (1 error). The u == 0
    branch empty: the postcondition error at "if u == 0 {", related location its ensures.
  - InvSafe without the set's facts lemma: 2 precondition errors at the Deliver call, related
    locations Deliver's two requires about S. With `set x: int | 1 <= x < c.n` as the set:
    the warning "Could not find a trigger for this quantifier" (a failure here) and 1
    precondition error, related location requires |S| <= k.
  - InvAt without the recursive call: 5 precondition errors at the InvNext call, related
    locations InvNext's requires and, one per error, a conjunct of Inv after WF.
*/

// BEGIN SPEC
lemma {:induction false} TraceSafe(c: Constants, t: seq<State>)
  requires IsTrace(c, t)
  ensures forall k :: 0 <= k < |t| ==> Safety(c, t[k])
// END SPEC
{
  forall k | 0 <= k < |t|
    ensures Safety(c, t[k])
  {
    InvAt(c, t, k);
    InvSafe(c, t[k]);
  }
}

// MILESTONE (optional: change or delete; InvInit, InvNext, Deliver, InvSafe and InvAt use Inv)
// Inv: the inductive invariant you design (SKELETON step 1), with its first obligation.
ghost predicate Inv(c: Constants, s: State)
{
  && WF(c, s)
  // the destination: distance 0, forwards to itself
  && s.d[0] == 0
  && s.nh[0] == 0
  // WHY: without this floor an offer could undercut d[0] == 0, and router 0 would move.
  && (forall u: nat :: u < c.n ==> s.d[u] >= 0)
  // one hop along nh lowers d (the link cost is positive)
  && (forall u: nat :: 1 <= u < c.n && s.d[u] < INF ==> s.d[s.nh[u]] < s.d[u])
  // WHY: an advertisement may be stale, but d[v] has only gone down since v sent it. Without
  // this, a Receive could adopt an offer below its sender's distance and break the line above.
  && (forall m :: m in s.net ==> m.src < c.n && m.dist >= s.d[m.src])
}

lemma InvInit(c: Constants, s: State)
  requires Init(c, s)
  ensures Inv(c, s)
{
}

// MILESTONE (optional: change or delete)
lemma InvNext(c: Constants, s: State, s': State)
  requires Inv(c, s) && Next(c, s, s')
  ensures Inv(c, s')
{
}

// MILESTONE (optional: change or delete)
// The walk from u meets, besides 0, only routers in S, so it reaches 0 within |S| hops.
lemma Deliver(c: Constants, s: State, u: nat, k: nat, S: set<int>)
  requires WF(c, s) && Inv(c, s) && u < c.n && s.d[u] < INF
  requires forall x: int :: 1 <= x < c.n && s.d[x] <= s.d[u] ==> x in S
  requires |S| <= k
  ensures Hop(c, s, u, k) == 0
  // WHY: the call below starts at nh[u], which need not be smaller than u.
  decreases k
{
  if u == 0 {
    AtDest(c, s, k);
  } else {
    // WHY: u is in S, and no router with d at most d[nh[u]] < d[u] is u, so S - {u} still
    // covers the walk from nh[u], with one member (and one hop) fewer.
    Deliver(c, s, s.nh[u], k - 1, S - {u});
  }
}

// Router 0 forwards to itself, so a walk that reaches it stays.
lemma {:induction false} AtDest(c: Constants, s: State, k: nat)
  requires Inv(c, s)
  ensures Hop(c, s, 0, k) == 0
  decreases k
{
  if k > 0 {
    AtDest(c, s, k - 1);
  }
}

// After any number of hops from a router with a route, d is no higher than at the start.
lemma {:induction false} NotAbove(c: Constants, s: State, u: nat, k: nat)
  requires Inv(c, s) && u < c.n && s.d[u] < INF
  ensures s.d[Hop(c, s, u, k)] <= s.d[u]
  decreases k
{
  if k > 0 {
    NotAbove(c, s, s.nh[u], k - 1);
  }
}

// Upto(n) = {1, ..., n - 1}, built by recursion.
// WHY: the comprehension `set x: int | 1 <= x < n` has no trigger (a warning, so a failure).
ghost function Upto(n: int): set<int>
  decreases n
{
  if n <= 1 then {} else Upto(n - 1) + {n - 1}
}

lemma {:induction false} UptoFacts(n: int)
  ensures forall x: int :: x in Upto(n) <==> 1 <= x < n
  ensures |Upto(n)| == if n <= 1 then 0 else n - 1
  decreases n
{
  if n > 1 {
    UptoFacts(n - 1);
  }
}

// MILESTONE (optional: change or delete)
lemma InvSafe(c: Constants, s: State)
  requires Inv(c, s)
  ensures Safety(c, s)
{
  forall u: nat, k: nat | 1 <= u < c.n && s.d[u] < INF && k >= 1
    ensures Hop(c, s, u, k) != u
  {
    // WHY: one hop ahead the bound turns strict: d[Hop] <= d[nh[u]] < d[u].
    NotAbove(c, s, s.nh[u], k - 1);
  }
  UptoFacts(c.n);
  forall u: nat | u < c.n && s.d[u] < INF
    ensures Hop(c, s, u, c.n - 1) == 0
  {
    Deliver(c, s, u, c.n - 1, Upto(c.n));
  }
}

// MILESTONE (optional: change or delete)
// Inv holds at every index of a run.
lemma InvAt(c: Constants, t: seq<State>, k: nat)
  requires IsTrace(c, t) && k < |t|
  ensures Inv(c, t[k])
{
  if k > 0 {
    InvAt(c, t, k - 1);
    InvNext(c, t[k - 1], t[k]);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Start from M145's invariant (router 0 at distance 0 forwarding to itself, a floor, one hop
    lowers d) and make it survive stale advertisements: without a message conjunct InvNext
    fails at the Receive step. Distances only go down, so an old advertisement never says
    less than its sender's distance now (R1). For delivery within c.n - 1 hops: d falls along
    next hops, so the walk never meets a router twice, and only c.n - 1 routers are not 0.
    Count them with a set that loses the current router at every hop (R4, R5, W1).
H2. Inv in words: d[0] is 0 and nh[0] is 0; every d[u] is at least 0; for u != 0 with a route,
    d[nh[u]] < d[u]; every message comes from a router and its dist is at least its sender's
    d now. Helpers: NotAbove(c, s, u, k): d[Hop(c, s, u, k)] <= d[u] when d[u] < INF (M145's);
    AtDest(c, s, k): Hop(c, s, 0, k) == 0; Upto(n) = {1, ..., n - 1} with a lemma
    UptoFacts(n) for its members and size. Deliver: decreases k, and at u != 0 the call at
    (nh[u], k - 1, S - {u}). InvAt: the call at k - 1, then InvNext at (t[k - 1], t[k]).
H3. Inv:  WF(c, s) && s.d[0] == 0 && s.nh[0] == 0
          && (forall u: nat :: u < c.n ==> s.d[u] >= 0)
          && (forall u: nat :: 1 <= u < c.n && s.d[u] < INF ==> s.d[s.nh[u]] < s.d[u])
          && (forall m :: m in s.net ==> m.src < c.n && m.dist >= s.d[m.src])
    Deliver:  if u == 0 { AtDest(c, s, k); } else { Deliver(c, s, s.nh[u], k - 1, S - {u}); }
    Upto(n):  if n <= 1 then {} else Upto(n - 1) + {n - 1}
    InvSafe:  forall u: nat, k: nat | 1 <= u < c.n && s.d[u] < INF && k >= 1
                ensures Hop(c, s, u, k) != u
              { NotAbove(c, s, s.nh[u], k - 1); }
              UptoFacts(c.n);
              forall u: nat | u < c.n && s.d[u] < INF
                ensures Hop(c, s, u, c.n - 1) == 0
              { Deliver(c, s, u, c.n - 1, Upto(c.n)); }
    TraceSafe: forall k | 0 <= k < |t| ensures Safety(c, t[k]) { InvAt(c, t, k); InvSafe(c, t[k]); }
*/
