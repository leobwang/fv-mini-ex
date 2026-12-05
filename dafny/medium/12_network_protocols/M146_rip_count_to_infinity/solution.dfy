// M146 | RIP counts to infinity through a routing loop | 12-18 min | state machine, trace, counterexample, while loop, loop invariant, exists witness, decreases, distance vector, network protocols
// GOAL
//   RIP (RFC 2453), a distance-vector routing protocol, reduced to infinity = 16 and the rule
//   "the next hop is always believed", with no split horizon (split horizon: a node never
//   advertises a route back to the neighbour it learned it from; here nothing stops node 2
//   from offering node 1 a route that runs through node 1). The network is the line 0 - 1 - 2
//   (N = 3 nodes, Adj: the two links). Node 0 is the destination, a link costs 1, and the
//   distance INF = 16 means "unreachable". A State has up01 (link 0-1 is up), d[u] (u's distance
//   to 0) and nh[u] (u's next hop toward 0); WF(s) says both have N entries. Cost(s, u, v) is 1,
//   or INF on the failed link 0-1, and Min(a, b) is the smaller of a and b.
//   Init is the converged table: link up, d = [0, 1, 2], nh = [0, 0, 1]. Steps: LinkDown (the
//   link 0-1 fails; node 1, whose next hop was 0, sets d[1] := INF), and Update(u, v), where a
//   node u != 0 reads its neighbour v's distance, computes m = Min(INF, Cost(s, u, v) + d[v]),
//   and sets d[u] := m and nh[u] := v when v is already its next hop (believed even when the
//   news is worse) or m < d[u]. Channel model: none; an update reads the neighbour's table
//   directly, in one atomic step. Next(s, s'): some step leads from s to s'. IsTrace(t): t[0]
//   satisfies Init, and every two consecutive states of t are one Next step apart. Return a
//   trace whose third state t[2] has the routing loop 1 -> 2 -> 1 (Loop12) and whose last state
//   has d[1] == d[2] == INF (AtInfinity): nodes 1 and 2 hand the stale route back and forth,
//   adding 1 each time, until it reaches 16. That run is longer than you want to write out.
//
// GUIDE
//   Entries R1–R5, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · CountToInfinity
  1. The first three states as literals, as in E111: s0 is Init's table, s1 follows LinkDown,
     s2 follows the Update that closes the loop. Work each out from its step's `s' == s.(…)`.
     LinkDown has no parameter. Next hides `exists u, v` for Update: assert that step at
     both of its parameters.                                                              R2
  2. t starts as those three states; s, the state the loop extends, starts as the last one.
  3. A while loop that runs while either distance is below INF (a guard with ||, so Dafny
     guesses no measure). Each pass takes TWO steps: node 2 updates from node 1, then node 1
     from node 2. Build each new state with its step's own record update, assert each step
     at its (u, v), append both, and continue from the last.                      R1, R2, W1
  4. The invariants, by role, one per line:
       the trace so far is a run, at least 3 long, with the loop at t[2];                 R3
       s is the last state of t;                                                          R3
       the loop is still in place at s, so both steps stay enabled;                       R4
       d[2] has not passed INF;
       how d[1] relates to d[2] at the top of a pass. This is the one you design: it
         gives d[1] <= INF for AtInfinity, and it is what shows the measure shrinking.    W1
  5. A decreases clause: a measure that every pass makes smaller and that stays >= 0. Both
     distances only grow, toward INF.                                                     R5
  6. After the loop, the negated guard and the invariants give AtInfinity(s).
  Checkpoints. Empty body (the stub): 5 errors "a postcondition could not be proved on this
  return path", related locations |t| >= 1 and Init's literal (via IsTrace), |t| >= 3, and
  twice WF inside Loop12. Without the step-1 assert: one error, "this loop invariant could
  not be proved on entry", on the trace invariant, related location the `forall` inside
  IsTrace. Without either step-3 assert: one error, "this invariant could not be proved to be
  maintained by the loop", same invariant and related location. Without the d[1]/d[2]
  invariant: 3 errors, the postcondition (related location s.d[1] == INF in AtInfinity),
  "decreases expression might not decrease" at the while, and "decreases expression must be
  bounded below by 0 at end of loop iteration" at the decreases clause. Without the bound on
  d[2]: the postcondition, related location s.d[2] == INF in AtInfinity. With WF(s) instead
  of the loop-in-place invariant: "assertion might not hold" at both step asserts, related
  location (s.nh[u] == v || m < s.d[u]) in Update. Without the decreases clause: one error,
  "cannot prove termination; try supplying a decreases clause for the loop" at the while.
  Try each on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
const N := 3
type Node = i: int | 0 <= i < N
const INF := 16

function Min(a: int, b: int): int { if a <= b then a else b }

ghost predicate Adj(a: Node, b: Node)
{
  a - b == 1 || b - a == 1
}

datatype State = State(up01: bool, d: seq<int>, nh: seq<Node>)

ghost predicate WF(s: State)
{
  |s.d| == N && |s.nh| == N
}

ghost function Cost(s: State, u: Node, v: Node): int
{
  if (u == 0 && v == 1) || (u == 1 && v == 0) then (if s.up01 then 1 else INF) else 1
}

ghost predicate Init(s: State)
{
  s == State(true, [0, 1, 2], [0, 0, 1])
}

ghost predicate LinkDown(s: State, s': State)
{
  && WF(s)
  && s.up01
  && s' == s.(up01 := false, d := if s.nh[1] == 0 then s.d[1 := INF] else s.d)
}

ghost predicate Update(s: State, s': State, u: Node, v: Node)
{
  && WF(s)
  && u != 0
  && Adj(u, v)
  && var m := Min(INF, Cost(s, u, v) + s.d[v]);
     && (s.nh[u] == v || m < s.d[u])
     && s' == s.(d := s.d[u := m], nh := s.nh[u := v])
}

ghost predicate Next(s: State, s': State)
{
  || LinkDown(s, s')
  || (exists u: Node, v: Node :: Update(s, s', u, v))
}

ghost predicate IsTrace(t: seq<State>)
{
  |t| >= 1 && Init(t[0]) && forall k :: 0 <= k < |t| - 1 ==> Next(t[k], t[k + 1])
}

ghost predicate Loop12(s: State)
{
  WF(s) && s.nh[1] == 2 && s.nh[2] == 1
}

ghost predicate AtInfinity(s: State)
{
  WF(s) && s.d[1] == INF && s.d[2] == INF
}

method CountToInfinity() returns (t: seq<State>)
  ensures IsTrace(t) && |t| >= 3 && Loop12(t[2]) && AtInfinity(t[|t| - 1])
// END SPEC
{
  var s0 := State(true, [0, 1, 2], [0, 0, 1]);
  var s1 := State(false, [0, INF, 2], [0, 0, 1]);
  var s2 := State(false, [0, 3, 2], [0, 2, 1]);
  // WHY: Next hides `exists u, v` for Update; the verifier never picks the pair itself.
  assert Update(s1, s2, 1, 2);
  t := [s0, s1, s2];
  var s := s2;
  while s.d[1] < INF || s.d[2] < INF
    invariant IsTrace(t) && |t| >= 3 && Loop12(t[2])
    invariant s == t[|t| - 1]
    // WHY: each step is enabled only because nh[u] == v (the news is worse, never m < d[u]).
    invariant Loop12(s)
    invariant s.d[2] <= INF
    // WHY: Min, not d[2] + 1: the last pass caps d[1] at INF. It also relates d[1] to d[2],
    // so a pass is known to raise their sum, which is what makes the measure below shrink.
    invariant s.d[1] == Min(INF, s.d[2] + 1)
    // WHY: the guard uses ||, so Dafny guesses no measure; both distances grow toward INF.
    decreases 2 * INF - s.d[1] - s.d[2]
  {
    var a := s.(d := s.d[2 := Min(INF, s.d[1] + 1)], nh := s.nh[2 := 1]);
    assert Update(s, a, 2, 1);
    var b := a.(d := a.d[1 := Min(INF, a.d[2] + 1)], nh := a.nh[1 := 2]);
    assert Update(a, b, 1, 2);
    t := t + [a, b];
    s := b;
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. This is the textbook picture. The link 0-1 fails, node 1 takes node 2's stale route
    (2 + 1 = 3) and points at node 2, and from then on each node believes its next hop: node 2
    goes to d[1] + 1, node 1 to d[2] + 1, and so on up to 16. Write the first three states by
    hand (R2), then a loop for the rest (R3, W1).
H2. Each pass: a := s.(d := s.d[2 := …], nh := s.nh[2 := 1]), assert Update(s, a, 2, 1); then
    b from a the same way for node 1, assert Update(a, b, 1, 2); t := t + [a, b]; s := b
    (R2, W1). Guard: s.d[1] < INF || s.d[2] < INF. Invariants: the two trace ones (R3),
    Loop12(s) (R4), s.d[2] <= INF, and the relation between d[1] and d[2] (W1). Note the cap:
    the last pass ends at 16, not 17. The measure: how far the two distances still are from
    INF, together (R5).
H3. invariant s.d[1] == Min(INF, s.d[2] + 1)     decreases 2 * INF - s.d[1] - s.d[2]
    s1 := State(false, [0, INF, 2], [0, 0, 1]);  s2 := State(false, [0, 3, 2], [0, 2, 1]);
    assert Update(s1, s2, 1, 2);
*/
