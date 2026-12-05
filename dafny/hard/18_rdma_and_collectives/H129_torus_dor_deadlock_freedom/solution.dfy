// H129 | Deadlock freedom on a 2D torus with dimension-order routing | 45-90 min | learner-designed ranking function, three-level key, closed-form induction, {:induction false}, sequence concatenation, :| on four witnesses, induction on a sequence tail, witness for an exists over a sequence, milestones, rdma, InfiniBand virtual lanes, torus, dimension-order routing, deadlock freedom
// GOAL
//   Lossless (credit-based) InfiniBand links can deadlock: a packet holds the buffer of channel a
//   while it waits for the buffer of the next channel b on its route, a dependency a -> b. If the
//   dependencies have no cycle, no group of packets can wait on each other in a circle (the
//   Dally-Seitz argument). M221 proved the ring case; this is a k x k torus, k >= 2. Switch
//   (x, y), with 0 <= x, y < k, has one X link to (Fwd(x, 1, k), y) and one Y link to
//   (x, Fwd(y, 1, k)): a unidirectional ring in every row and every column. Fwd(i, j, k) is
//   i + j and Back(i, j, k) is i - j, each wrapped into 0 .. k - 1 by one `if` (never % by k), so
//   Back(d, s, k) is the forward distance from s to d. A channel Chan(dim, x, y, vl) is the
//   buffer of virtual lane (VL) vl on the dim link out of switch (x, y). XHops(x, y, n, vl, k,
//   dateline) is the n X hops from (x, y), starting on lane vl; with the dateline, the hop after
//   the X link out of x = k - 1 (the dateline) is on VL1. YHops is the same along a column.
//   Route(sx, sy, dx, dy, k) is dimension-order routing (DOR): X hops from sx to dx in row sy,
//   then Y hops from sy to dy in column dx, each dimension starting on VL0. RouteOneVL is the
//   same route on VL0 only. A route may be empty, and so may either part. Follows(r, a, b): b
//   comes right after a somewhere in r. Dep(a, b, k): some route has b right after a (an edge of
//   the channel dependency graph); DepOneVL is the same for RouteOneVL. ClosedWalkOneVL(w, k): w
//   has at least 2 channels, ends where it starts, and each channel DepOneVL-depends on the one
//   before it (a cycle). Write Rank(c, k), an int for each channel, and prove DepRank: every
//   dependency raises the rank. Then NoClosedWalk: a walk along Dep never comes back to its first
//   channel, so the dependency graph has no cycle. Then OneVLCycle: with one lane and k = 3 a
//   closed walk exists, so the second lane matters. The milestones XSegment and YSegment are
//   {:induction false}: automatic induction would prove them with an empty body, so their
//   induction call is yours.
//   Named subset: InfiniBand switches with data lanes VL0 and VL1 only; each switch's SL-to-VL
//   table (service level to virtual lane, per hop) puts a packet on VL0 when it enters a
//   dimension and on VL1 after that dimension's dateline. Links are lossless: each (link, VL)
//   has one buffer, and a packet moves into it only when it is free, so there is no Drop, no
//   Dup and no reordering inside a lane. The traffic is RC (reliable connected), but nothing
//   here depends on queue pairs (QPs): their states (RESET, INIT, RTR, RTS, ERR; SQD/SQE
//   omitted), the ModifyQP edges (RESET->INIT, INIT->INIT, INIT->RTR, RTR->RTS, RTS->RTS,
//   any->RESET, any->ERR) and the verb rules (PostSend only in RTS, PostRecv in INIT, RTR or
//   RTS) play no part. Not modeled: the buffers and credits themselves (this is the static
//   argument), adaptive routing, VL arbitration, VL15 (the management lane), posts in ERR
//   being flushed, memory windows (rebindable remote-access grants), zero-length requests
//   (RDMA operations that move no bytes).
//
// GUIDE
//   Entries R1–R8, W1–W3: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each function or lemma below with a hole has a SKELETON: the order in which those entries
//   are used, by milestone.

// BEGIN SPEC
function Fwd(i: int, j: int, k: int): int
  requires 0 <= i < k && 0 <= j < k
{
  if i + j < k then i + j else i + j - k
}

function Back(i: int, j: int, k: int): int
  requires 0 <= i < k && 0 <= j < k
{
  if i >= j then i - j else i - j + k
}

datatype Dim = X | Y

// the buffer of virtual lane vl on the dim link out of switch (x, y)
datatype Chan = Chan(dim: Dim, x: nat, y: nat, vl: nat)

// n hops along row y from column x, starting on lane vl; with the dateline, the hop after x = k - 1 is on VL1
function XHops(x: int, y: int, n: nat, vl: nat, k: int, dateline: bool): seq<Chan>
  requires 2 <= k && 0 <= x < k && 0 <= y < k
  decreases n
{
  if n == 0 then []
  else [Chan(X, x, y, vl)] + XHops(Fwd(x, 1, k), y, n - 1, if dateline && x == k - 1 then 1 else vl, k, dateline)
}

// n hops along column x from row y, starting on lane vl; with the dateline, the hop after y = k - 1 is on VL1
function YHops(x: int, y: int, n: nat, vl: nat, k: int, dateline: bool): seq<Chan>
  requires 2 <= k && 0 <= x < k && 0 <= y < k
  decreases n
{
  if n == 0 then []
  else [Chan(Y, x, y, vl)] + YHops(x, Fwd(y, 1, k), n - 1, if dateline && y == k - 1 then 1 else vl, k, dateline)
}

// dimension-order routing: X first, then Y, each dimension starting on VL0
function Route(sx: int, sy: int, dx: int, dy: int, k: int): seq<Chan>
  requires 2 <= k && 0 <= sx < k && 0 <= sy < k && 0 <= dx < k && 0 <= dy < k
{
  XHops(sx, sy, Back(dx, sx, k), 0, k, true) + YHops(dx, sy, Back(dy, sy, k), 0, k, true)
}

function RouteOneVL(sx: int, sy: int, dx: int, dy: int, k: int): seq<Chan>
  requires 2 <= k && 0 <= sx < k && 0 <= sy < k && 0 <= dx < k && 0 <= dy < k
{
  XHops(sx, sy, Back(dx, sx, k), 0, k, false) + YHops(dx, sy, Back(dy, sy, k), 0, k, false)
}

// b comes right after a somewhere in r
ghost predicate Follows(r: seq<Chan>, a: Chan, b: Chan)
{
  exists j :: 0 <= j < |r| - 1 && r[j] == a && r[j + 1] == b
}

ghost predicate Dep(a: Chan, b: Chan, k: int)
  requires 2 <= k
{
  exists sx, sy, dx, dy :: 0 <= sx < k && 0 <= sy < k && 0 <= dx < k && 0 <= dy < k
    && Follows(Route(sx, sy, dx, dy, k), a, b)
}

ghost predicate DepOneVL(a: Chan, b: Chan, k: int)
  requires 2 <= k
{
  exists sx, sy, dx, dy :: 0 <= sx < k && 0 <= sy < k && 0 <= dx < k && 0 <= dy < k
    && Follows(RouteOneVL(sx, sy, dx, dy, k), a, b)
}

// a cycle of one-lane dependencies
ghost predicate ClosedWalkOneVL(w: seq<Chan>, k: int)
  requires 2 <= k
{
  |w| >= 2 && w[0] == w[|w| - 1] && forall i :: 0 <= i < |w| - 1 ==> DepOneVL(w[i], w[i + 1], k)
}
// END SPEC

/* SKELETON · Rank
  1. Along a route three things happen, in this order. X hops: x goes up by 1 per hop, except at
     the X dateline, where it drops from k - 1 to 0 and the lane goes from VL0 to VL1. The turn:
     the dimension goes from X to Y and the lane back to VL0. Y hops: the same along y.
  2. So order channels by dimension first (every Y channel above every X channel: that is the
     turn), then by lane, then by the coordinate along the channel's dimension: a three-level
     key as one int. Write each level as its own `if` (linear arithmetic). Inside a dimension
     make the key grow by exactly 1 per hop: the milestones' closed forms ask for that.       R1
  Checkpoints. Try them on a copy of your finished file with `tools/check-file <copy>`. The stub
  body 0, with the solution's milestones: three errors, "a postcondition could not be proved on
  this return path", at the `if n > 0 {` line of XSegment and of YSegment (related location:
  their rank ensures) and at RouteRises's `{` (related location: its ensures). Lane and
  coordinate only, with the dimension level left out: one error, the same message at
  RouteRises's `{`. The turn is the case that needs the dimension.
*/

// BEGIN SPEC
function Rank(c: Chan, k: int): int
// END SPEC
{
  // WHY: three levels, each an `if`, so the arithmetic stays linear. Every Y channel (2k and up)
  // is above every X channel (below 2k): the turn. Inside a dimension, lane then coordinate, as
  // in M221: the drop k - 1 -> 0 at the dateline is paid for by the lane going up by k.
  (if c.dim == Y then 2 * k else 0) + (if c.vl == 1 then k else 0) + (if c.dim == X then c.x else c.y)
}

/* SKELETON · DepRank
  The milestones XSegment, YSegment and RouteRises below are one decomposition; change or
  delete them.
  1. XSegment: the ranks along X hops from ANY start column x and ANY start lane vl, not only a
     route's start (vl = 0): one hop after the dateline the rest of the hops is on VL1. Its
     ensures give the length and a closed form for hop j. Its requires rule out a second
     crossing of the dateline once on VL1 (routes are shorter than the ring).                  R3
     Body: for n > 0, one recursive call at the arguments of XHops's own recursive call, with
     true for dateline. An `if` with no else: n == 0 needs nothing.                            R2
  2. YSegment: the same along a column.                                                    R2, R3
  3. RouteRises: a route is an XHops + a YHops. Call both segment lemmas at Route's arguments.
     An index j into the concatenation is inside the X part, at the turn, or inside the Y part;
     the verifier splits these three cases by itself once both closed forms are known. The turn
     is where Rank's dimension level is needed.                                               R4
  4. DepRank: Dep is an exists over the route's four ends. Name them with
     `var sx, sy, dx, dy :| …;` (copy the body of Dep), then call RouteRises at them. The index
     inside Follows needs no name: RouteRises covers every index.                         R5, W1
  Checkpoints. Try them on a copy with `tools/check-file <copy>`. DepRank with the `:|` line but
  no call (or the stub): one error, "a postcondition could not be proved on this return path" at
  DepRank's `{`, related location its ensures. RouteRises without either segment call: one
  error, the same message at RouteRises's `{`. XSegment without the recursive call: two errors
  at its `if n > 0 {`, related locations its two ensures. XSegment without the VL1 requires
  (step 1): one error, the same message at `if n > 0 {`, related location the rank ensures.
  XSegment without n <= k: one error, "a precondition for this call could not be proved" at the
  recursive call, related location the VL1 requires.
*/

// BEGIN SPEC
lemma DepRank(a: Chan, b: Chan, k: int)
  requires 2 <= k && Dep(a, b, k)
  ensures Rank(a, k) < Rank(b, k)
// END SPEC
{
  var sx, sy, dx, dy :| 0 <= sx < k && 0 <= sy < k && 0 <= dx < k && 0 <= dy < k
    && Follows(Route(sx, sy, dx, dy, k), a, b);
  RouteRises(sx, sy, dx, dy, k);
}

// MILESTONE (optional: change or delete)
// X hops from (x, y) on lane vl: hop j has rank Rank(Chan(X, x, y, vl), k) + j, as long as a run
// on VL1 never reaches the dateline again.
lemma {:induction false} XSegment(x: int, y: int, n: nat, vl: nat, k: int)
  requires 2 <= k && 0 <= x < k && 0 <= y < k && vl <= 1
  requires n <= k
  requires vl == 1 ==> x + n <= k
  ensures |XHops(x, y, n, vl, k, true)| == n
  ensures forall j :: 0 <= j < n ==> Rank(XHops(x, y, n, vl, k, true)[j], k) == Rank(Chan(X, x, y, vl), k) + j
  decreases n
{
  if n > 0 {
    XSegment(Fwd(x, 1, k), y, n - 1, if x == k - 1 then 1 else vl, k);
  }
}

// MILESTONE (optional: change or delete)
// The same along column x.
lemma {:induction false} YSegment(x: int, y: int, n: nat, vl: nat, k: int)
  requires 2 <= k && 0 <= x < k && 0 <= y < k && vl <= 1
  requires n <= k
  requires vl == 1 ==> y + n <= k
  ensures |YHops(x, y, n, vl, k, true)| == n
  ensures forall j :: 0 <= j < n ==> Rank(YHops(x, y, n, vl, k, true)[j], k) == Rank(Chan(Y, x, y, vl), k) + j
  decreases n
{
  if n > 0 {
    YSegment(x, Fwd(y, 1, k), n - 1, if y == k - 1 then 1 else vl, k);
  }
}

// MILESTONE (optional: change or delete)
// Every two consecutive channels of a route: X segment, the turn, Y segment.
lemma RouteRises(sx: int, sy: int, dx: int, dy: int, k: int)
  requires 2 <= k && 0 <= sx < k && 0 <= sy < k && 0 <= dx < k && 0 <= dy < k
  ensures forall j :: 0 <= j < |Route(sx, sy, dx, dy, k)| - 1 ==>
    Rank(Route(sx, sy, dx, dy, k)[j], k) < Rank(Route(sx, sy, dx, dy, k)[j + 1], k)
{
  // WHY: with both closed forms known, the verifier splits j into the X part, the turn and the
  // Y part by itself; the turn holds because X ranks stay below 2k and Y ranks start at 2k.
  XSegment(sx, sy, Back(dx, sx, k), 0, k);
  YSegment(dx, sy, Back(dy, sy, k), 0, k);
}

/* SKELETON · NoClosedWalk
  The milestone WalkRank below is one decomposition; change or delete it.
  1. WalkRank: along a walk the rank goes up from the first channel to the last. Induction on
     the walk by its tail w[1..]: DepRank on the first link, and, when |w| > 2, WalkRank on
     w[1..]. Its requires (length, every link a Dep) hold for w[1..] by themselves.         R6, W2
  2. NoClosedWalk: one call to WalkRank. Equal channels have equal ranks.
  Checkpoints. Try them on a copy with `tools/check-file <copy>`. NoClosedWalk without the call
  (the stub): one error, "a postcondition could not be proved on this return path" at its `{`,
  related location its ensures. WalkRank without the DepRank call: one error, the same message
  at its `if |w| > 2 {` line, related location its ensures. WalkRank without the recursive call:
  the same one error.
*/

// BEGIN SPEC
lemma NoClosedWalk(w: seq<Chan>, k: int)
  requires 2 <= k && |w| >= 2
  requires forall i :: 0 <= i < |w| - 1 ==> Dep(w[i], w[i + 1], k)
  ensures w[0] != w[|w| - 1]
// END SPEC
{
  WalkRank(w, k);
}

// MILESTONE (optional: change or delete)
// Along a walk of dependencies the rank goes up from the first channel to the last.
lemma WalkRank(w: seq<Chan>, k: int)
  requires 2 <= k && |w| >= 2
  requires forall i :: 0 <= i < |w| - 1 ==> Dep(w[i], w[i + 1], k)
  ensures Rank(w[0], k) < Rank(w[|w| - 1], k)
  decreases |w|
{
  DepRank(w[0], w[1], k);
  if |w| > 2 {
    WalkRank(w[1..], k);
  }
}

/* SKELETON · OneVLCycle
  1. Choose the cycle: one dimension's ring, all on VL0. With k = 3 that is 3 edges, so a walk
     w of 4 channels whose last channel is its first. Bind it: `var w := [ … ];`.
  2. Each edge is a DepOneVL fact: an exists over a route's four ends, with Follows, an exists
     over an index, inside. For each edge pick a two-hop RouteOneVL that is exactly that edge
     (the last edge wraps, from coordinate 2 back to 0) and assert it at index 0 and index 1:
       assert RouteOneVL(sx, sy, dx, dy, 3)[0] == w[i] && RouteOneVL(sx, sy, dx, dy, 3)[1] == w[i + 1];
     with numbers for sx, sy, dx, dy and i. That one line puts in the terms both exists need. R8
  3. Last, assert ClosedWalkOneVL(w, 3): the ensures is an exists over a sequence, and the
     verifier never invents the sequence. The forall over the 3 edges inside it needs no forall
     statement: with the three asserts known, the verifier splits i = 0, 1, 2 by itself.     R7, W3
  Checkpoints. Try them on a copy with `tools/check-file <copy>`. The stub: one error, "a
  postcondition could not be proved on this return path" at OneVLCycle's `{`, related location
  its ensures. Without the step 3 assert: the same one error. Without one of the step 2 asserts,
  or with the route asserted as a whole (`RouteOneVL(…) == [w[1], w[2]]`): one error, "assertion
  might not hold" on the step 3 assert, related location the forall inside ClosedWalkOneVL.
*/

// BEGIN SPEC
lemma OneVLCycle()
  ensures exists w :: ClosedWalkOneVL(w, 3)
// END SPEC
{
  var w := [Chan(X, 0, 0, 0), Chan(X, 1, 0, 0), Chan(X, 2, 0, 0), Chan(X, 0, 0, 0)];
  // WHY: the indexed terms are what both exists in DepOneVL need; the route as a literal is not enough.
  assert RouteOneVL(0, 0, 2, 0, 3)[0] == w[0] && RouteOneVL(0, 0, 2, 0, 3)[1] == w[1];
  assert RouteOneVL(1, 0, 0, 0, 3)[0] == w[1] && RouteOneVL(1, 0, 0, 0, 3)[1] == w[2];
  assert RouteOneVL(2, 0, 1, 0, 3)[0] == w[2] && RouteOneVL(2, 0, 1, 0, 3)[1] == w[3];
  assert ClosedWalkOneVL(w, 3);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Rank: dimension first, then lane, then coordinate, each an `if` (R1). DepRank cannot be
    proved from a route's start alone: closed forms for X hops and Y hops from any start lane,
    by induction on n (R2), with a requires that rules out a second dateline on VL1 (R3); then
    the concatenation (R4) and `:|` on four ends (R5, W1). NoClosedWalk: induction on the walk's
    tail (R6, W2). OneVLCycle: witnesses (R7, R8, W3).
H2. Segment ensures: the length n, and hop j has rank Rank(Chan(X, x, y, vl), k) + j. Requires:
    vl <= 1, n <= k, and on VL1 the remaining hops stay at coordinates up to k - 1. RouteRises:
    both segment calls at Route's arguments. WalkRank: DepRank(w[0], w[1], k), then the
    recursive call on w[1..]. OneVLCycle: the X ring of row 0 on VL0, with the routes 0->2,
    1->0 and 2->1 in row 0.
H3. function body: (if c.dim == Y then 2 * k else 0) + (if c.vl == 1 then k else 0) + (coordinate)
    segment requires: vl == 1 ==> x + n <= k
    segment body: if n > 0 { XSegment(Fwd(x, 1, k), y, n - 1, if x == k - 1 then 1 else vl, k); }
    OneVLCycle: assert RouteOneVL(2, 0, 1, 0, 3)[0] == w[2] && RouteOneVL(2, 0, 1, 0, 3)[1] == w[3];
                assert ClosedWalkOneVL(w, 3);
*/
