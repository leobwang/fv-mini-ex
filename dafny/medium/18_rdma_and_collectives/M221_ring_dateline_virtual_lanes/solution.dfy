// M221 | Dateline virtual lanes break the ring cycle | 15-20 min | recursive spec function building a sequence, ranking function, generalized induction hypothesis, {:induction false}, :| on two witnesses, witnesses for a nested exists, linear ring-index helpers, rdma, InfiniBand virtual lanes, deadlock freedom [R48]
// GOAL
//   Lossless (credit-based) InfiniBand links can deadlock: a packet holds a buffer of channel a
//   while it waits for a buffer of the next channel b on its route, a dependency a -> b. If the
//   dependencies form no cycle, no group of packets can wait on each other in a circle (the
//   Dally-Seitz argument). This problem proves the static half for a ring. N >= 2 switches
//   0 .. N - 1 form a unidirectional ring: link l goes from switch l to switch Fwd(l, 1, N).
//   Fwd(i, k, N) is i + k and Back(i, k, N) is i - k, each wrapped into 0 .. N - 1 by one `if`
//   (never % by N), so Back(dst, src, N) is the clockwise distance from src to dst. A channel
//   Chan(link, vl) is the buffer of virtual lane (VL) vl on that link. Hops(s, k, vl, N, dateline)
//   is the k hops from switch s, starting on lane vl. Route(src, dst, N) is the clockwise route
//   with the dateline rule: it starts on VL0, the hop on link N - 1 (the dateline) is still on
//   VL0, and every later hop is on VL1. RouteOneVL is the same route on VL0 only. For src == dst
//   a route is empty. Follows(r, a, b): b comes right after a somewhere in r. Dep(a, b, N): some
//   route has b right after a (an edge of the channel dependency graph); DepOneVL is the same for
//   RouteOneVL. Write Rank(c, N), an int for each channel, and prove DepRank: every dependency
//   goes from a lower rank to a higher one, so the dependencies have no cycle. Then prove Cycle:
//   with one lane and N = 4, the four dependencies (0,VL0) -> (1,VL0) -> (2,VL0) -> (3,VL0) ->
//   (0,VL0) all hold. That is a cycle, so no rank exists for RouteOneVL: the second lane matters.
//   Named subset: InfiniBand data lanes VL0 and VL1 only. The lane is part of the routing
//   function: hops after link N - 1 use VL1. (Real switches pick the VL per hop from the packet's
//   service level and the port pair; how a subnet manager encodes this rule that way is not
//   modeled.) Links are lossless, one buffer per (link, VL): no Drop, no Dup, no reordering inside
//   a lane. Queue pairs and their states are not modeled. Not modeled either: the buffers and
//   credits themselves (this is the static argument; the dynamic one is a hard problem) and the
//   arbitration between lanes.
//
// GUIDE
//   Entries R1–R5, W1–W2: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each function or lemma below with a hole has a SKELETON: the order in which those entries
//   are used.

// BEGIN SPEC
function Fwd(i: int, k: int, N: int): int
  requires 0 <= i < N && 0 <= k < N
{
  if i + k < N then i + k else i + k - N
}

function Back(i: int, k: int, N: int): int
  requires 0 <= i < N && 0 <= k < N
{
  if i >= k then i - k else i - k + N
}

// the buffer of virtual lane vl on the link out of switch `link`
datatype Chan = Chan(link: nat, vl: nat)

// the k hops from switch s, starting on lane vl; with the dateline, the hop after link N - 1 is on VL1
function Hops(s: int, k: nat, vl: nat, N: int, dateline: bool): seq<Chan>
  requires 2 <= N && 0 <= s < N
  decreases k
{
  if k == 0 then []
  else [Chan(s, vl)] + Hops(Fwd(s, 1, N), k - 1, if dateline && s == N - 1 then 1 else vl, N, dateline)
}

function Route(src: int, dst: int, N: int): seq<Chan>
  requires 2 <= N && 0 <= src < N && 0 <= dst < N
{
  Hops(src, Back(dst, src, N), 0, N, true)
}

function RouteOneVL(src: int, dst: int, N: int): seq<Chan>
  requires 2 <= N && 0 <= src < N && 0 <= dst < N
{
  Hops(src, Back(dst, src, N), 0, N, false)
}

// b comes right after a somewhere in r
ghost predicate Follows(r: seq<Chan>, a: Chan, b: Chan)
{
  exists j :: 0 <= j < |r| - 1 && r[j] == a && r[j + 1] == b
}

ghost predicate Dep(a: Chan, b: Chan, N: int)
  requires 2 <= N
{
  exists src, dst :: 0 <= src < N && 0 <= dst < N && Follows(Route(src, dst, N), a, b)
}

ghost predicate DepOneVL(a: Chan, b: Chan, N: int)
  requires 2 <= N
{
  exists src, dst :: 0 <= src < N && 0 <= dst < N && Follows(RouteOneVL(src, dst, N), a, b)
}
// END SPEC

/* SKELETON · Rank
  1. Along a route the link number goes up by 1 per hop, except at the dateline: there it drops
     from N - 1 to 0, and that is exactly where the lane goes from VL0 to VL1.
  2. So order channels by lane first and by link second: a two-level key as one int. Any
     formula that grows along every route works; the cleanest grows by exactly 1 per hop.   R1
  Checkpoints. Try them on a copy of your finished file with `tools/check-file <copy>`. The stub
  body 0, or the link alone (lanes ignored), with the helper of the DepRank SKELETON: one error,
  "a postcondition could not be proved on this return path" at the helper's `if k > 0 {` line,
  related location the helper's rank ensures. No helper can fix either: the body 0 never goes
  up along a hop, and the link alone drops from N - 1 to 0 at the dateline.
*/

// BEGIN SPEC
function Rank(c: Chan, N: int): int
// END SPEC
{
  // WHY: lane first, then link. The link drops from N - 1 to 0 only at the dateline, where the
  // lane goes up by one, so the rank still goes up by exactly 1 there.
  c.vl * N + c.link
}

// WHY: a statement about Route alone is not inductive: one hop later the route is a Hops that
// may already be on VL1. So the helper takes any start lane, plus the condition that a VL1 run
// never reaches the dateline again (true for routes: they are shorter than the ring).
lemma {:induction false} HopsRise(s: int, k: nat, vl: nat, N: int)
  requires 2 <= N && 0 <= s < N && vl <= 1
  requires k <= N
  requires vl == 1 ==> s + k <= N
  ensures |Hops(s, k, vl, N, true)| == k
  ensures forall j :: 0 <= j < k ==> Rank(Hops(s, k, vl, N, true)[j], N) == Rank(Chan(s, vl), N) + j
  decreases k
{
  if k > 0 {
    HopsRise(Fwd(s, 1, N), k - 1, if s == N - 1 then 1 else vl, N);
  }
}

/* SKELETON · DepRank
  1. The real work is a helper lemma, outside the spec regions, about Hops(s, k, vl, N, true)
     for EVERY start switch s, hop count k and start lane vl, not only a route's start
     (s = src, vl = 0): one hop later the lane may already be VL1.                         R2
     Its ensures, in this order:
       the length: |Hops(s, k, vl, N, true)| == k
       the ranks along the hops: hop j has rank Rank(Chan(s, vl), N) + j
         (a closed form; "each hop's rank is below the next one's" also works)
  2. Its requires: 2 <= N, 0 <= s < N, vl <= 1, k <= N, and the one that makes it true: once on
     VL1, the remaining hops never pass the dateline again. Shape: vl == 1 ==> (a bound on
     s + k). A route starts on VL0, so the call in step 4 meets it for free.                 R3
  3. For k > 0, one recursive call at the next switch and the next lane (copy the arguments of
     Hops's own recursive call, with true for dateline). An `if` with no else: k == 0 needs
     nothing. Dafny would find this induction by itself: without {:induction false} even an
     empty body verifies. Write the attribute anyway, to see the induction you rely on; the
     checkpoints below assume it.                                                             R2
  4. DepRank: Dep is an exists over the route's two ends. Name them with
     `var src, dst :| …;` (copy the body of Dep), then call the helper at Route's arguments:
     Route(src, dst, N) is Hops(src, Back(dst, src, N), 0, N, true). The index inside Follows
     needs no name: the helper's ensures covers every index.                             R4, W1
  Checkpoints. Try them on a copy with `tools/check-file <copy>`. DepRank with the `:|` line but
  no helper call (or the stub): one error, "a postcondition could not be proved on this return
  path" at DepRank's `{`, related location its ensures. Without the VL1 requires of step 2, or
  without vl <= 1: one error, the same message at the helper's `if k > 0 {` line, related
  location the rank ensures. Without k <= N: one error, "a precondition for this call could not
  be proved" at the recursive call, related location the VL1 requires. Without the recursive
  call: two errors at `if k > 0 {`, related locations the two ensures. Without the length
  ensures: two errors, "index out of range" in the rank ensures, and DepRank's postcondition.
*/

// BEGIN SPEC
lemma DepRank(a: Chan, b: Chan, N: int)
  requires 2 <= N && Dep(a, b, N)
  ensures Rank(a, N) < Rank(b, N)
// END SPEC
{
  var src, dst :| 0 <= src < N && 0 <= dst < N && Follows(Route(src, dst, N), a, b);
  HopsRise(src, Back(dst, src, N), 0, N);
}

/* SKELETON · Cycle
  1. Each ensures is a DepOneVL fact: an exists over a route's two ends, and inside it Follows,
     an exists over an index. The verifier never invents witnesses: for each edge, pick a route
     of two hops that is exactly that edge (the fourth edge, link 3 then link 0, wraps).    R5
  2. One assert per ensures, naming the route at index 0 and at index 1:
       assert RouteOneVL(src, dst, 4)[0] == … && RouteOneVL(src, dst, 4)[1] == …;
     That one line puts in the terms both exists need.                                       W2
  Checkpoints. Try them on a copy with `tools/check-file <copy>`. The stub: four errors, "a
  postcondition could not be proved on this return path" at Cycle's `{`, related locations the
  four ensures and the exists in DepOneVL. Without one of the asserts: one such error, on that
  edge's ensures. Asserting the whole route instead (`RouteOneVL(…) == [Chan(…), Chan(…)]`): the
  same one error, since the indexed terms are still missing. Asserting
  `Follows(RouteOneVL(…), …)`: one error, "assertion might not hold" on that assert, related
  location the exists in Follows.
*/

// BEGIN SPEC
lemma Cycle()
  ensures DepOneVL(Chan(0, 0), Chan(1, 0), 4)
  ensures DepOneVL(Chan(1, 0), Chan(2, 0), 4)
  ensures DepOneVL(Chan(2, 0), Chan(3, 0), 4)
  ensures DepOneVL(Chan(3, 0), Chan(0, 0), 4)
// END SPEC
{
  // WHY: the indexed terms are what both exists need; the route as a whole literal is not enough.
  assert RouteOneVL(0, 2, 4)[0] == Chan(0, 0) && RouteOneVL(0, 2, 4)[1] == Chan(1, 0);
  assert RouteOneVL(1, 3, 4)[0] == Chan(1, 0) && RouteOneVL(1, 3, 4)[1] == Chan(2, 0);
  assert RouteOneVL(2, 0, 4)[0] == Chan(2, 0) && RouteOneVL(2, 0, 4)[1] == Chan(3, 0);
  assert RouteOneVL(3, 1, 4)[0] == Chan(3, 0) && RouteOneVL(3, 1, 4)[1] == Chan(0, 0);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Rank: lane first, then link (R1). DepRank cannot be proved from the route's start alone:
    write a helper about Hops for every start lane, by induction on k (R2), with a requires that
    rules out a second pass over the dateline on VL1 (R3). Cycle: witnesses (R5, W2).
H2. Helper ensures: the length k, and the rank of hop j is Rank(Chan(s, vl), N) + j. Requires:
    vl <= 1, k <= N, and on VL1 the remaining hops stay on links s .. N - 1. DepRank: `:|` on
    src, dst, then one helper call (W1). Cycle uses the routes 0->2, 1->3, 2->0 and 3->1.
H3. function body: c.vl * N + c.link
    helper requires: vl == 1 ==> s + k <= N
    helper body: if k > 0 { <helper>(Fwd(s, 1, N), k - 1, if s == N - 1 then 1 else vl, N); }
    Cycle: assert RouteOneVL(3, 1, 4)[0] == Chan(3, 0) && RouteOneVL(3, 1, 4)[1] == Chan(0, 0);
*/
