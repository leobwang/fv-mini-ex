// M218 | Two-level all-reduce equals flat all-reduce | 15-20 min | nested finite sums, congruence lemma, sum over concatenation, regrouping by induction, forall statement, seq comprehension, {:induction false}, collectives, NCCL hierarchical all-reduce, InfiniBand RC
// GOAL
//   NCCL's two-level (hierarchical) all-reduce, as a spec-level model, computes the same sums as
//   a flat all-reduce over all GPUs. There are G >= 1 nodes with L >= 1 GPUs each; GPU (g, l) is
//   local rank l on node g. x[g][l] is GPU (g, l)'s input vector, cut into L shards: shard c is
//   the entry x[g][l][c] (one int per shard here), and shard c belongs to local rank c.
//   Shape(x, G, L) says x is G x L x L. ColSum(m, c) is m[0][c] + ... + m[|m| - 1][c], the sum
//   of column c of a list of vectors. Rail(y, G, L, l) is rail l: the list of the vectors of
//   GPUs (0, l), (1, l), ..., (G - 1, l), one GPU per node. Each phase is defined by its result
//   and changes only the shards stated:
//     IntraReduceScatter (inside each node): shard l of GPU (g, l) becomes ColSum(x[g], l), the
//       sum of shard l over the L GPUs of node g;
//     InterAllReduce (across nodes, on each rail): shard l of GPU (g, l) becomes
//       ColSum(Rail(y, G, L, l), l), the sum of shard l over the G GPUs of rail l;
//     IntraAllGather (inside each node): shard c of GPU (g, l) becomes shard c of GPU (g, c).
//   Hier(x, G, L) runs the three in that order. Flatten(x, L) lists all G * L vectors, node 0's
//   first: the input of the flat all-reduce, whose result in shard c is ColSum(Flatten(x, L), c).
//   Prove OneShardSuffices: if y and y' agree on shard l of every GPU (g, l), InterAllReduce
//   gives GPU (g, l) the same shard l for both (so each GPU sends only 1/L of its vector across
//   nodes). Prove HierIsFlat: after Hier, shard c of every GPU is the flat result
//   ColSum(Flatten(x, L), c).
//   Named subset. Only InterAllReduce crosses InfiniBand (IB, the network between nodes), and
//   only over RC (Reliable Connection) transport: one queue pair (QP: a send queue and a receive
//   queue at each end of one connection) between each two GPUs of a rail. QP states RESET, INIT,
//   RTR (ready to receive), RTS (ready to send), ERR; SQD and SQE (send queue drained, send queue
//   error) are omitted. ModifyQP, the verb that changes a QP's state, has the edges RESET->INIT,
//   INIT->INIT, INIT->RTR, RTR->RTS, RTS->RTS, any->RESET and any->ERR; PostSend (queue a send
//   request) is legal only in RTS, PostRecv (queue a receive buffer) in INIT, RTR or RTS. Every
//   QP is taken to be in RTS already. No channel is modeled: RC delivers each message once and in
//   order, and every phase is given by its result, so Drop, Dup and reordering do not arise. The
//   two intra-node phases run over NVLink (the GPU-to-GPU links inside a node), not over IB. Not
//   modeled: the QP state machine itself, posts in ERR being flushed, memory windows (rebindable
//   views into registered memory), zero-length requests, timing, and the algorithm on each rail
//   (ring or tree). Values are ints.
//
// GUIDE
//   Entries R1–R5, W1–W2: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each lemma below has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
// every vector in x has length L
predicate Rows(x: seq<seq<seq<int>>>, L: int)
{
  forall g, l :: 0 <= g < |x| && 0 <= l < |x[g]| ==> |x[g][l]| == L
}

// G nodes, L GPUs per node, L shards per vector
predicate Shape(x: seq<seq<seq<int>>>, G: int, L: int)
{
  1 <= G && 1 <= L && |x| == G && (forall g :: 0 <= g < G ==> |x[g]| == L) && Rows(x, L)
}

// m[0][c] + ... + m[|m| - 1][c]
ghost function ColSum(m: seq<seq<int>>, c: int): int
  requires 0 <= c && forall r :: 0 <= r < |m| ==> c < |m[r]|
{
  if |m| == 0 then 0 else ColSum(m[..|m| - 1], c) + m[|m| - 1][c]
}

// rail l: the vectors of GPUs (0, l), ..., (G - 1, l)
function Rail(y: seq<seq<seq<int>>>, G: int, L: int, l: int): seq<seq<int>>
  requires Shape(y, G, L) && 0 <= l < L
{
  seq(G, g requires 0 <= g < G => y[g][l])
}

// NCCL ReduceScatter inside node g: GPU (g, l) ends up owning the node's sum of shard l
ghost function IntraReduceScatter(x: seq<seq<seq<int>>>, G: int, L: int): seq<seq<seq<int>>>
  requires Shape(x, G, L)
  ensures Shape(IntraReduceScatter(x, G, L), G, L)
{
  seq(G, g requires 0 <= g < G =>
    seq(L, l requires 0 <= l < L =>
      seq(L, c requires 0 <= c < L =>
        if c == l then ColSum(x[g], l) else x[g][l][c])))
}

// NCCL AllReduce on rail l, over IB: GPU (g, l) ends up with the rail's sum of shard l
ghost function InterAllReduce(y: seq<seq<seq<int>>>, G: int, L: int): seq<seq<seq<int>>>
  requires Shape(y, G, L)
  ensures Shape(InterAllReduce(y, G, L), G, L)
{
  seq(G, g requires 0 <= g < G =>
    seq(L, l requires 0 <= l < L =>
      seq(L, c requires 0 <= c < L =>
        if c == l then ColSum(Rail(y, G, L, l), l) else y[g][l][c])))
}

// NCCL AllGather inside node g: GPU (g, l) copies shard c from its owner, GPU (g, c)
function IntraAllGather(z: seq<seq<seq<int>>>, G: int, L: int): seq<seq<seq<int>>>
  requires Shape(z, G, L)
  ensures Shape(IntraAllGather(z, G, L), G, L)
{
  seq(G, g requires 0 <= g < G =>
    seq(L, l requires 0 <= l < L =>
      seq(L, c requires 0 <= c < L => z[g][c][c])))
}

ghost function Hier(x: seq<seq<seq<int>>>, G: int, L: int): seq<seq<seq<int>>>
  requires Shape(x, G, L)
  ensures Shape(Hier(x, G, L), G, L)
{
  IntraAllGather(InterAllReduce(IntraReduceScatter(x, G, L), G, L), G, L)
}

// all vectors of all nodes in one list, node 0's first
function Flatten(x: seq<seq<seq<int>>>, L: int): seq<seq<int>>
  requires Rows(x, L)
  ensures forall r :: 0 <= r < |Flatten(x, L)| ==> |Flatten(x, L)[r]| == L
{
  if |x| == 0 then [] else Flatten(x[..|x| - 1], L) + x[|x| - 1]
}
// END SPEC

// WHY: the two rails are different lists (their other shards may differ), so no equation
// between them helps; only their column l agrees, and ColSum reads only that column.
lemma {:induction false} ColSumAgree(m: seq<seq<int>>, m': seq<seq<int>>, c: int)
  requires 0 <= c && |m| == |m'|
  requires forall r :: 0 <= r < |m| ==> c < |m[r]| && c < |m'[r]| && m[r][c] == m'[r][c]
  ensures ColSum(m, c) == ColSum(m', c)
{
  if |m| > 0 {
    ColSumAgree(m[..|m| - 1], m'[..|m| - 1], c);
  }
}

/* SKELETON · OneShardSuffices
  1. Shard l of GPU (g, l) after InterAllReduce is ColSum(Rail(y, G, L, l), l), and the same
     with y'. The two rails are different lists (their other shards may differ) that agree in
     column l. Write a helper lemma, outside the spec regions: two lists of vectors of the same
     length that agree in column c have the same ColSum in column c.                          R1
       shape: requires 0 <= c && |m| == |m'|
              requires forall r :: 0 <= r < |m| ==> c < |m[r]| && c < |m'[r]| && m[r][c] == m'[r][c]
              ensures ColSum(m, c) == ColSum(m', c)
  2. Give the helper {:induction false} and, for |m| > 0, one recursive call on the two
     prefixes without their last vector (an `if` with no else: |m| == 0 needs nothing).       R1
  3. OneShardSuffices: the ensures is a forall over g and l, so call the helper for every l at
     once with a forall statement, `forall l | 0 <= l < L { … }`.                             R2
     Inside it, pass the rails by name, Rail(y, G, L, l) and Rail(y', G, L, l): then the
     forall fact has a trigger, and it is about the very terms InterAllReduce mentions.       R3
  Checkpoints. Try them on a copy with `tools/check-file <copy>`. The stub (empty body): one
  error, "a postcondition could not be proved on this return path" at OneShardSuffices' `{`,
  related location its ensures. Without the recursive call (step 2): one error, the same message
  at the helper's `if |m| > 0 {` line, related location the helper's ensures. The call for one
  l only (no forall statement): the stub's error. The rails written out as
  seq(G, g requires 0 <= g < G => y[g][l]) instead of Rail(…): the warning "Could not find a
  trigger for this quantifier" at the `forall l` line (the checker treats warnings as errors),
  and the stub's error.
*/

// BEGIN SPEC
lemma OneShardSuffices(y: seq<seq<seq<int>>>, y': seq<seq<seq<int>>>, G: int, L: int)
  requires Shape(y, G, L) && Shape(y', G, L)
  requires forall g, l :: 0 <= g < G && 0 <= l < L ==> y[g][l][l] == y'[g][l][l]
  ensures forall g, l :: 0 <= g < G && 0 <= l < L ==>
    InterAllReduce(y, G, L)[g][l][l] == InterAllReduce(y', G, L)[g][l][l]
// END SPEC
{
  forall l | 0 <= l < L {
    // WHY: Rail(...) by name: written out as a comprehension, the forall fact has no trigger
    // (a warning, an error under the checker) and does not reach the ensures.
    ColSumAgree(Rail(y, G, L, l), Rail(y', G, L, l), l);
  }
}

lemma {:induction false} ColSumConcat(a: seq<seq<int>>, b: seq<seq<int>>, c: int)
  requires 0 <= c && forall r :: 0 <= r < |a| ==> c < |a[r]|
  requires forall r :: 0 <= r < |b| ==> c < |b[r]|
  ensures ColSum(a + b, c) == ColSum(a, c) + ColSum(b, c)
{
  if |b| == 0 {
    assert a + b == a;
  } else {
    // WHY: ColSum(a + b, c) unfolds to ColSum((a + b)[..|a + b| - 1], c) + ...; the verifier does
    // not see that this prefix is a + b[..|b| - 1] until it compares them element by element.
    assert (a + b)[..|a + b| - 1] == a + b[..|b| - 1];
    ColSumConcat(a, b[..|b| - 1], c);
  }
}

// WHY: stated for any m with the node sums in column c, not for the rail itself. The rail
// version has no base case (Shape needs G >= 1), and the rail of IntraReduceScatter(x[..k], k, L)
// equals the first k rows of the full rail only extensionally, so each step would need that
// equation as a further lemma; m[..k] satisfies the requires for x[..k] directly.
lemma {:induction false} Regroup(x: seq<seq<seq<int>>>, L: int, m: seq<seq<int>>, c: int)
  requires 0 <= c < L && Rows(x, L) && |m| == |x|
  requires forall g :: 0 <= g < |x| ==> c < |m[g]| && m[g][c] == ColSum(x[g], c)
  ensures ColSum(m, c) == ColSum(Flatten(x, L), c)
{
  if |x| > 0 {
    var k := |x| - 1;
    Regroup(x[..k], L, m[..k], c);
    ColSumConcat(Flatten(x[..k], L), x[k], c);
  }
}

/* SKELETON · HierIsFlat
  1. Read the goal through the phases (the verifier unfolds them by itself, with no step):
     Hier(x, G, L)[g][l][c] is shard c of GPU (g, c) after InterAllReduce, which is
     ColSum(Rail(y, G, L, c), c) with y = IntraReduceScatter(x, G, L); and row g' of that rail
     holds ColSum(x[g'], c) in column c.
     So the goal is "the sum over the nodes of the node sums is the sum over the flattened
     list". Both sides are recursive (ColSum on the rail, Flatten on x); an induction on the
     number of nodes needs two helper lemmas, outside the spec regions.                       R5
  2. Helper A, a sum over a concatenation: ColSum(a + b, c) == ColSum(a, c) + ColSum(b, c),
     with requires saying every vector of a and of b has more than c entries. Induction on b
     (ColSum peels off the LAST vector, and the last vector of a + b is b's):
     {:induction false}, then two separate branches, `if |b| == 0 { … } else { … }`:
       |b| == 0: one extensionality assert, a + b is a;                                       R4
       |b| > 0:  one extensionality assert, a + b without its last vector is
                 a + b[..|b| - 1]; then the recursive call on b[..|b| - 1].                   R4, R1
  3. Helper B, regrouping. Stated for the rail itself, the induction is awkward: Rail needs
     Shape, which needs G >= 1, so there is no base case at 0 nodes; and the rail built from
     x[..k] equals the first k rows of the full rail only element by element, which costs an
     extra lemma at every step. So state it for ANY list m whose row g holds the node sum
     ColSum(x[g], c) in column c; then m[..k] is again such a list, for x[..k]:               W2
       shape: requires 0 <= c < L && Rows(x, L) && |m| == |x|
              requires forall g :: 0 <= g < |x| ==> c < |m[g]| && m[g][c] == ColSum(x[g], c)
              ensures ColSum(m, c) == ColSum(Flatten(x, L), c)
     {:induction false}; for |x| > 0, with k := |x| - 1: the recursive call on x[..k] and m[..k],
     then helper A on Flatten(x[..k], L) and x[k].                                            R1, W1
  4. HierIsFlat: one call of helper B, with m := Rail(IntraReduceScatter(x, G, L), G, L, c).   R3
  Checkpoints. Try them on a copy with `tools/check-file <copy>`. The stub (empty body), or no
  call in step 4: one error, "a postcondition could not be proved on this return path" at
  HierIsFlat's `{`, related location its ensures. In helper A without the |b| == 0 assert: one
  error, the same message at the `if |b| == 0 {` line, related location A's ensures. Without the
  other assert, or without the recursive call: one error, the same message at the `} else {`
  line. In helper B without the recursive call, or without the call of helper A: one error, the
  same message at the `if |x| > 0 {` line, related location B's ensures.
*/

// BEGIN SPEC
lemma HierIsFlat(x: seq<seq<seq<int>>>, G: int, L: int, g: int, l: int, c: int)
  requires Shape(x, G, L)
  requires 0 <= g < G && 0 <= l < L && 0 <= c < L
  ensures Hier(x, G, L)[g][l][c] == ColSum(Flatten(x, L), c)
// END SPEC
{
  Regroup(x, L, Rail(IntraReduceScatter(x, G, L), G, L, c), c);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Both lemmas need helpers proved by induction on a list (R1). OneShardSuffices: the two rails
    agree in column l only, so you need "agree in one column => same column sum" (R1, then R2 to
    use it for every l). HierIsFlat: sum of the node sums == sum over Flatten (W1, W2).
H2. Helper for OneShardSuffices: induction on m by a recursive call on both prefixes. For
    HierIsFlat: helper A, ColSum over a + b, by induction on b with the R4 asserts; helper B,
    stated for any m whose row g holds ColSum(x[g], c), by induction on x, calling A (W2).
    Call the helpers on Rail(…) by name (R3).
H3. OneShardSuffices body:
      forall l | 0 <= l < L { <agree>(Rail(y, G, L, l), Rail(y', G, L, l), l); }
    Helper A, |b| > 0: assert (a + b)[..|a + b| - 1] == a + b[..|b| - 1]; then A(a, b[..|b| - 1], c);
    HierIsFlat body: <B>(x, L, Rail(IntraReduceScatter(x, G, L), G, L, c), c);
*/
