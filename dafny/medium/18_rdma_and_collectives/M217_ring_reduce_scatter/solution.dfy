// M217 | Ring reduce-scatter | 10-15 min | recursive spec function over steps, seq comprehension, strengthened induction hypothesis, two-part invariant, induction hypothesis at a neighbour, linear ring-index helpers, {:induction false}, collectives, NCCL ring, InfiniBand RC
// GOAL
//   The reduce-scatter half of a ring all-reduce, as NCCL (NVIDIA Collective Communications
//   Library) runs it, as a spec-level model. N >= 2 nodes, ranks 0 .. N - 1, sit on a ring.
//   Fwd(i, k, N) is i + k and Back(i, k, N) is i - k, each wrapped into 0 .. N - 1 by one `if`
//   (never `%` by N). Node i sends only to Fwd(i, 1, N) and receives only from Back(i, 1, N).
//   data[i][c] is chunk c of node i's input vector, and Square(data, N) says data is N x N.
//   RSStep(buf, N, k) is step k, all nodes at once: node i adds into its chunk Back(i, k + 1, N)
//   the value of that chunk held by node Back(i, 1, N) before the step; every other chunk stays.
//   RS(data, N, k) is the buffers after steps 0 .. k - 1. WindowSum(data, N, c, i, k) is
//   data[i][c] + data[Back(i, 1)][c] + ... + data[Back(i, k)][c]: chunk c summed over the k + 1
//   ranks i, i - 1, ..., i - k, going back round the ring. Prove ReduceScatter: after the N - 1
//   steps, node i's chunk Fwd(i, 1, N) is the window sum over all N ranks Back(i, 0), ...,
//   Back(i, N - 1), i.e. over every rank exactly once (the all-reduce problem of this topic
//   proves that it equals the column sum).
//   Named subset: InfiniBand RC (Reliable Connected) transport only, one queue pair (QP) per ring
//   link. QP states RESET, INIT, RTR (Ready To Receive), RTS (Ready To Send) and ERR (error);
//   SQD and SQE (Send Queue Drained, Send Queue Error) are omitted. The ModifyQP edges are
//   RESET->INIT, INIT->INIT, INIT->RTR, RTR->RTS, RTS->RTS, any->RESET and any->ERR; PostSend is
//   legal only in RTS, PostRecv in INIT, RTR or RTS. Every QP is taken to be in RTS already, and
//   each hop of a step is one RC SEND of one chunk. Channel: abstracted away. RC is reliable and
//   in order, so each hop is delivered within its own step: there is no Drop, no Dup and no
//   reordering, and the spec has no packets or queues at all. Not modeled: the QP state machine
//   itself, posts in ERR being flushed, memory windows, zero-length requests, timing and overlap
//   of steps. Values are ints.
//
// GUIDE
//   Entries R1–R4, W1–W2: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used.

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

predicate Square(m: seq<seq<int>>, N: int)
{
  |m| == N && forall i :: 0 <= i < N ==> |m[i]| == N
}

// one synchronous step k: node i adds the chunk Back(i, k + 1) held by its predecessor
function RSStep(buf: seq<seq<int>>, N: int, k: int): seq<seq<int>>
  requires 2 <= N && Square(buf, N) && 0 <= k < N - 1
{
  seq(N, i requires 0 <= i < N =>
    seq(N, c requires 0 <= c < N =>
      if c == Back(i, k + 1, N) then buf[i][c] + buf[Back(i, 1, N)][c] else buf[i][c]))
}

// the buffers after steps 0 .. k - 1
function RS(data: seq<seq<int>>, N: int, k: int): seq<seq<int>>
  requires 2 <= N && Square(data, N) && 0 <= k <= N - 1
  ensures Square(RS(data, N, k), N)
{
  if k == 0 then data else RSStep(RS(data, N, k - 1), N, k - 1)
}

// chunk c summed over the k + 1 ranks i, Back(i, 1), ..., Back(i, k)
ghost function WindowSum(data: seq<seq<int>>, N: int, c: int, i: int, k: int): int
  requires Square(data, N) && 0 <= c < N && 0 <= i < N && 0 <= k < N
  decreases k
{
  if k == 0 then data[i][c] else data[i][c] + WindowSum(data, N, c, Back(i, 1, N), k - 1)
}
// END SPEC

// WHY: the last step alone is not provable; this is the statement for every step count k. It is
// about every node at once: node i reads its predecessor, so the hypothesis at k - 1 is used at
// Back(i, 1) as well as at i, and with a `forall i` one recursive call gives it at both.
lemma {:induction false} Reduced(data: seq<seq<int>>, N: int, k: int)
  requires 2 <= N && Square(data, N) && 0 <= k <= N - 1
  ensures forall i :: 0 <= i < N ==>
    RS(data, N, k)[i][Back(i, k, N)] == WindowSum(data, N, Back(i, k, N), i, k)
  // WHY: without this part the first is not inductive: step k - 1 adds into chunk Back(i, k),
  // and nothing else says that chunk still held node i's input.
  ensures forall i, t :: 0 <= i < N && k < t < N ==>
    RS(data, N, k)[i][Back(i, t, N)] == data[i][Back(i, t, N)]
{
  if k > 0 {
    Reduced(data, N, k - 1);
  }
}

/* SKELETON · ReduceScatter
  1. ReduceScatter speaks about the last step only, and the verifier unfolds RS one step at a
     time: the last step alone gives it nothing to work with. Write a helper lemma, outside the
     spec regions, about the buffers after k steps for every 0 <= k <= N - 1.                R1
  2. The induction hypothesis is needed at another node than i. In step k - 1 node i reads its
     predecessor Back(i, 1, N): the reduced-chunk fact at k - 1 is used at that node, and the
     untouched-chunks fact (step 3) at node i itself. Two ways to have both: a `forall i` in the
     helper's ensures (one recursive call then covers every node), or i as a parameter and two
     recursive calls, one at i and one at Back(i, 1, N). A call on the same i alone fails.    W1
  3. Its ensures have two parts:                                                              R3
       the reduced chunk: after k steps, node i's chunk Back(i, k, N) holds the window sum of
         that chunk over the k + 1 ranks i, Back(i, 1, N), ..., Back(i, k, N);
           shape: RS(data, N, k)[i][Back(i, k, N)] == WindowSum(…)
       the untouched chunks: the chunks Back(i, t, N) that no step has reached yet still hold
         node i's input; work out which t those are (step j adds into chunk Back(i, j + 1, N));
           shape: forall t :: <which t> ==> RS(data, N, k)[i][Back(i, t, N)] == …
     The first part alone is not inductive: step k - 1 adds into chunk Back(i, k, N), and only
     the second part says what that chunk held before.
  4. Give the helper {:induction false} and, for k > 0, the recursive call(s) at k - 1 (an `if`
     with no else: k == 0 needs nothing).                                                     R2
     The ring index facts the step uses (Back(Back(i, 1), k - 1) is Back(i, k); different t give
     different chunks Back(i, t)) are linear: the verifier proves them by itself.            R4
  5. ReduceScatter: call the helper at k = N - 1. Its first part at node i is the postcondition:
     the verifier sees Back(i, N - 1, N) == Fwd(i, 1, N) by itself.                           W2
  Checkpoints. Try them on a copy with `tools/check-file <copy>`; they were measured on a helper
  with a `forall i` in each ensures and one recursive call, except the last two. The stub (empty
  body), or ReduceScatter without the call of step 5: one error, "a postcondition could not be
  proved on this return path" at ReduceScatter's `{`, related location its ensures. Without the
  untouched part (step 3): one error, the same message at the `if k > 0 {` line of the helper,
  related location the reduced-chunk ensures. The untouched part written for every chunk other
  than Back(i, k, N), or with t = k included: one error there, related location the untouched
  ensures (chunks Back(i, t) with 1 <= t < k have already changed; chunk Back(i, k) has just
  changed). Without the recursive call (step 4): two errors, the same message at the
  `if k > 0 {` line, related locations the two ensures. A one-node helper (i a parameter) with
  only the call on the same i: one error there, related location the reduced-chunk ensures; with
  only the call at Back(i, 1, N): two errors there, related locations the two ensures.
*/

// BEGIN SPEC
lemma ReduceScatter(data: seq<seq<int>>, N: int, i: int)
  requires 2 <= N && Square(data, N) && 0 <= i < N
  ensures RS(data, N, N - 1)[i][Fwd(i, 1, N)] == WindowSum(data, N, Fwd(i, 1, N), i, N - 1)
// END SPEC
{
  Reduced(data, N, N - 1);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The last step alone is not provable: generalize to every step count k (R3, W2), and make the
    hypothesis at k - 1 available at the predecessor Back(i, 1, N) (W1). After k steps, node i
    has just finished reducing its chunk Back(i, k, N).
H2. One helper lemma, induction on k by a recursive call (R2), with two ensures, each a
    `forall i`: the reduced chunk is a window sum over k + 1 ranks, and the chunks Back(i, t, N)
    with k < t < N are still the input (R3). The ring index facts come for free (R4).
    ReduceScatter is one call (W2).
H3. ensures forall i :: 0 <= i < N ==>
      RS(data, N, k)[i][Back(i, k, N)] == WindowSum(data, N, Back(i, k, N), i, k)
    ensures forall i, t :: 0 <= i < N && k < t < N ==>
      RS(data, N, k)[i][Back(i, t, N)] == data[i][Back(i, t, N)]
    body: if k > 0 { <helper>(data, N, k - 1); }    ReduceScatter: <helper>(data, N, N - 1);
*/
