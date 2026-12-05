// M222 | Ring all-reduce = reduce-scatter + all-gather | 15-20 min | two-phase composition, range sums as prefix differences, case-split induction hypothesis, decreases on one argument, forall statement, asserts that name cells in a nested comprehension, trigger at a computed index, linear ring-index helpers, GIVEN lemma, {:induction false}, collectives, NCCL ring, InfiniBand RC [R49]
// GOAL
//   Ring all-reduce, as NCCL (NVIDIA Collective Communications Library) runs it, as a spec-level
//   model: afterwards every node holds, in every chunk c, the sum of chunk c over all nodes.
//   Solve M217 (ring reduce-scatter) first: this problem reuses its definitions, and the GIVEN
//   lemma Reduced below is M217's solution, proved.
//   N >= 2 nodes, ranks 0 .. N - 1, sit on a ring. Fwd(i, k, N) is i + k and Back(i, k, N) is
//   i - k, each wrapped into 0 .. N - 1 by one `if` (never `%` by N). Node i sends only to
//   Fwd(i, 1, N) and receives only from Back(i, 1, N). data[i][c] is chunk c of node i's input
//   vector, and Square(m, N) says m is N x N.
//   Phase 1, reduce-scatter (M217): RSStep(buf, N, k) is step k, all nodes at once: node i ADDS
//   into its chunk Back(i, k + 1, N) its predecessor's copy of that chunk. RS(data, N, k) is the
//   buffers after steps 0 .. k - 1. WindowSum(data, N, c, i, k) is data[i][c] +
//   data[Back(i, 1)][c] + ... + data[Back(i, k)][c]: chunk c over the k + 1 ranks i, i - 1, ...,
//   i - k, going back round the ring. Reduced says that after k steps node i's chunk
//   Back(i, k, N) is such a window sum; after N - 1 steps that chunk is Fwd(i, 1, N) and the
//   window covers all N ranks.
//   Phase 2, all-gather: AGStep(buf, N, k) is step k: node i OVERWRITES its chunk Back(i, k, N)
//   with its predecessor's copy of that chunk. AG(buf, N, k) is the buffers after steps
//   0 .. k - 1, and AllReduce(data, N) = AG(RS(data, N, N - 1), N, N - 1).
//   ColPrefix(data, N, c, n) = data[0][c] + ... + data[n - 1][c] (the ranks below n), and
//   ColSum(data, N, c) = ColPrefix(data, N, c, N) is the column sum. Prove four lemmas:
//     WindowPrefix: every window as differences of ColPrefix, one clause per case (k <= i: the
//       window has not wrapped past rank 0; i < k: it has). Its decreases clause is yours: write
//       it on the TODO line between the spec region and the body.
//     WindowIsColumn: a window over all N ranks is the column sum (it meets every rank once).
//     Gathered: the all-gather invariant. If every node i holds the column sum in its chunk
//       Fwd(i, 1, N) (what reduce-scatter leaves), then after k steps that chunk still holds it,
//       and so does every chunk Back(i, t, N) with t < k.
//     AllReduceCorrect: node i's chunk c after both phases is ColSum(data, N, c).
//   WindowPrefix and Gathered carry {:induction false}: without it, Dafny's automatic induction
//   would make their recursive call for you.
//   Named subset: InfiniBand RC (Reliable Connected) transport only, one queue pair (QP) per ring
//   link. QP states RESET, INIT, RTR (Ready To Receive), RTS (Ready To Send) and ERR (error);
//   SQD and SQE (Send Queue Drained, Send Queue Error) are omitted. The ModifyQP (state change)
//   edges are RESET->INIT, INIT->INIT, INIT->RTR, RTR->RTS, RTS->RTS, any->RESET and any->ERR;
//   PostSend (queue a send) is legal only in RTS, PostRecv (queue a receive buffer) in INIT, RTR
//   or RTS. Every QP is taken to be in RTS already, and each hop of a step is one RC SEND of one
//   chunk. Channel: abstracted away. RC is reliable and in order, so each hop is delivered within
//   its own step: there is no Drop, no Dup and no reordering, and the spec has no packets or
//   queues at all. Not modeled: the QP state machine itself, posts in ERR being flushed, memory
//   windows, zero-length requests, timing and overlap of steps. Values are ints.
//
// GUIDE
//   Entries R1–R6, W1–W2: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemmas below have SKELETONs: the order in which those entries are used.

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

// reduce-scatter step k: node i adds the chunk Back(i, k + 1) held by its predecessor
function RSStep(buf: seq<seq<int>>, N: int, k: int): seq<seq<int>>
  requires 2 <= N && Square(buf, N) && 0 <= k < N - 1
{
  seq(N, i requires 0 <= i < N =>
    seq(N, c requires 0 <= c < N =>
      if c == Back(i, k + 1, N) then buf[i][c] + buf[Back(i, 1, N)][c] else buf[i][c]))
}

// the buffers after reduce-scatter steps 0 .. k - 1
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

// chunk c summed over the ranks 0 .. n - 1
ghost function ColPrefix(data: seq<seq<int>>, N: int, c: int, n: int): int
  requires Square(data, N) && 0 <= c < N && 0 <= n <= N
{
  if n == 0 then 0 else ColPrefix(data, N, c, n - 1) + data[n - 1][c]
}

ghost function ColSum(data: seq<seq<int>>, N: int, c: int): int
  requires Square(data, N) && 0 <= c < N
{
  ColPrefix(data, N, c, N)
}

// all-gather step k: node i overwrites its chunk Back(i, k) with its predecessor's copy
function AGStep(buf: seq<seq<int>>, N: int, k: int): seq<seq<int>>
  requires 2 <= N && Square(buf, N) && 0 <= k < N - 1
{
  seq(N, i requires 0 <= i < N =>
    seq(N, c requires 0 <= c < N =>
      if c == Back(i, k, N) then buf[Back(i, 1, N)][c] else buf[i][c]))
}

// the buffers after all-gather steps 0 .. k - 1
function AG(buf: seq<seq<int>>, N: int, k: int): seq<seq<int>>
  requires 2 <= N && Square(buf, N) && 0 <= k <= N - 1
  ensures Square(AG(buf, N, k), N)
{
  if k == 0 then buf else AGStep(AG(buf, N, k - 1), N, k - 1)
}

function AllReduce(data: seq<seq<int>>, N: int): seq<seq<int>>
  requires 2 <= N && Square(data, N)
  ensures Square(AllReduce(data, N), N)
{
  AG(RS(data, N, N - 1), N, N - 1)
}
// END SPEC

// GIVEN (M217's ReduceScatter invariant, with its proof): after k reduce-scatter steps, node i's
// chunk Back(i, k) is the window sum over k + 1 ranks, and the chunks no step has reached yet are
// still the input.
lemma {:induction false} Reduced(data: seq<seq<int>>, N: int, k: int)
  requires 2 <= N && Square(data, N) && 0 <= k <= N - 1
  ensures forall i :: 0 <= i < N ==>
    RS(data, N, k)[i][Back(i, k, N)] == WindowSum(data, N, Back(i, k, N), i, k)
  ensures forall i, t :: 0 <= i < N && k < t < N ==>
    RS(data, N, k)[i][Back(i, t, N)] == data[i][Back(i, t, N)]
{
  if k > 0 {
    Reduced(data, N, k - 1);
  }
}

/* SKELETON · WindowPrefix
  1. Induction on the window length k: for k > 0, one recursive call at (Back(i, 1, N), k - 1),
     the rest of the window after rank i. An `if` with no else: k == 0 needs nothing.          R2
     The call gives both ensures for the rest. At i == 0 the rest starts at rank N - 1 and has
     not wrapped, so the wrapped clause at i follows from the not-wrapped one at the call; and
     each prefix difference loses its top rank by one unfolding, with no lemma.                R3
  2. On the TODO line: `decreases k`. The default measure is all the parameters in order, and
     the call moves i from 0 up to N - 1.                                                      R1
  Checkpoints. Try them on a copy with `tools/check-file <copy>`. The stub (empty body): two
  errors, "a postcondition could not be proved on this return path" at the body's `{`, related
  locations the two ensures. Without `decreases k` (step 2): one error, "cannot prove
  termination; try supplying a decreases clause", at the recursive call. Without the recursive
  call: the stub's two errors, now at the `if k > 0 {` line.
*/

// BEGIN SPEC
// every window as prefix differences: ranks i - k .. i, or (wrapped) 0 .. i plus i - k + N .. N - 1
lemma {:induction false} WindowPrefix(data: seq<seq<int>>, N: int, c: int, i: int, k: int)
  requires 2 <= N && Square(data, N) && 0 <= c < N && 0 <= i < N && 0 <= k < N
  ensures k <= i ==>
    WindowSum(data, N, c, i, k) == ColPrefix(data, N, c, i + 1) - ColPrefix(data, N, c, i - k)
  ensures i < k ==>
    WindowSum(data, N, c, i, k)
      == ColPrefix(data, N, c, i + 1) + (ColSum(data, N, c) - ColPrefix(data, N, c, i - k + N))
// END SPEC
  // WHY: the recursive call moves i from 0 up to N - 1, so the default measure (all parameters in
  // order) does not go down; k alone does.
  decreases k
{
  if k > 0 {
    WindowPrefix(data, N, c, Back(i, 1, N), k - 1);
  }
}

/* SKELETON · WindowIsColumn
  1. One call of WindowPrefix at k = N - 1. For i == N - 1 the not-wrapped clause is the goal;
     otherwise the wrapped one is, once the two prefixes at i + 1 cancel (linear).             W1
  Checkpoints. Try them on a copy with `tools/check-file <copy>`. The stub (empty body): one
  error, "a postcondition could not be proved on this return path" at WindowIsColumn's `{`,
  related location its ensures.
*/

// BEGIN SPEC
lemma WindowIsColumn(data: seq<seq<int>>, N: int, c: int, i: int)
  requires 2 <= N && Square(data, N) && 0 <= c < N && 0 <= i < N
  ensures WindowSum(data, N, c, i, N - 1) == ColSum(data, N, c)
// END SPEC
{
  WindowPrefix(data, N, c, i, N - 1);
}

/* SKELETON · Gathered
  1. Induction on k, shaped like the GIVEN Reduced: for k > 0, a recursive call at k - 1.      W2
  2. After the call, two forall statements, one per ensures, each with that ensures at k as its
     own `ensures`:
       forall i | 0 <= i < N ensures … { … }
       forall i, t | 0 <= i < N && 0 <= t < k ensures … { … }
     Step k - 1 wrote chunk Back(i, k - 1, N) of node i, with node Back(i, 1, N)'s copy.     W2
  3. Inside, asserts that name chunks (each a linear fact about Fwd/Back):                     R4
       in the first: the reduced chunk is not the chunk step k - 1 wrote;
       in the second, inside `if t < k - 1 { … }`: chunk Back(i, t, N) is not that chunk;
       in the second, after that `if` (a separate statement, not nested in it, and with no `if`
       of its own: it is always true): the chunk node i read from its predecessor, named as
       that node's reduced chunk, is chunk i. Step 0 copies the predecessor's reduced chunk,
       and the requires knows it only under that name.                                         W2
     The second ensures alone is inductive; the first is what AllReduceCorrect needs for t = N - 1.
  Checkpoints. Try them on a copy with `tools/check-file <copy>`. The stub (empty body): two
  errors, "a postcondition could not be proved on this return path" at Gathered's `{`, related
  locations the two ensures. With the recursive call but no forall statements: the same two
  errors at the `if k > 0 {` line. Without the recursive call: two errors, "possible violation
  of postcondition of forall statement", one at each forall statement's `ensures`. Without any
  one of the three asserts of step 3: one such error, at the `ensures` of the forall statement
  that holds it.
*/

// BEGIN SPEC
// the all-gather invariant: the reduced chunk survives, and chunks Back(i, t), t < k, are gathered
lemma {:induction false} Gathered(data: seq<seq<int>>, buf: seq<seq<int>>, N: int, k: int)
  requires 2 <= N && Square(data, N) && Square(buf, N) && 0 <= k <= N - 1
  requires forall i :: 0 <= i < N ==> buf[i][Fwd(i, 1, N)] == ColSum(data, N, Fwd(i, 1, N))
  ensures forall i :: 0 <= i < N ==> AG(buf, N, k)[i][Fwd(i, 1, N)] == ColSum(data, N, Fwd(i, 1, N))
  ensures forall i, t :: 0 <= i < N && 0 <= t < k ==>
    AG(buf, N, k)[i][Back(i, t, N)] == ColSum(data, N, Back(i, t, N))
// END SPEC
{
  if k > 0 {
    Gathered(data, buf, N, k - 1);
    forall i | 0 <= i < N
      ensures AG(buf, N, k)[i][Fwd(i, 1, N)] == ColSum(data, N, Fwd(i, 1, N))
    {
      // WHY: AGStep's condition is evaluated only on terms in the proof: name the chunk written.
      assert Fwd(i, 1, N) != Back(i, k - 1, N);
    }
    forall i, t | 0 <= i < N && 0 <= t < k
      ensures AG(buf, N, k)[i][Back(i, t, N)] == ColSum(data, N, Back(i, t, N))
    {
      if t < k - 1 {
        assert Back(i, t, N) != Back(i, k - 1, N);
      }
      // WHY: step 0 copies the predecessor's reduced chunk; the requires knows it only as
      // chunk Fwd(Back(i, 1), 1) of node Back(i, 1).
      assert Fwd(Back(i, 1, N), 1, N) == i;
    }
  }
}

/* SKELETON · AllReduceCorrect
  1. The GIVEN Reduced at k = N - 1, then a forall statement that calls WindowIsColumn at every
     node j, for chunk Fwd(j, 1, N). Together they give Gathered's requires for
     buf = RS(data, N, N - 1) (Back(j, N - 1, N) == Fwd(j, 1, N) is known by itself).          R5
  2. Gathered at k = N - 1.
  3. Chunk c of node i is Back(i, t, N) for t = Back(i, c, N): gathered in step t if t < N - 1,
     the reduced chunk Fwd(i, 1, N) if t == N - 1. Assert that Back(i, t, N) is c, with that t
     written out, and the verifier picks the right ensures of Gathered by itself.          R6, W2
  Checkpoints. Try them on a copy with `tools/check-file <copy>`. The stub (empty body), or
  no Gathered call (step 2), or no assert of step 3: one error, "a postcondition could not be
  proved on this return path" at AllReduceCorrect's `{`, related location its ensures. Without
  Reduced, or without the forall statement of step 1: one error, "a precondition for this call
  could not be proved" at the Gathered call, related location Gathered's `requires forall`.
*/

// BEGIN SPEC
lemma AllReduceCorrect(data: seq<seq<int>>, N: int, i: int, c: int)
  requires 2 <= N && Square(data, N) && 0 <= i < N && 0 <= c < N
  ensures AllReduce(data, N)[i][c] == ColSum(data, N, c)
// END SPEC
{
  Reduced(data, N, N - 1);
  forall j | 0 <= j < N {
    WindowIsColumn(data, N, Fwd(j, 1, N), j);
  }
  Gathered(data, RS(data, N, N - 1), N, N - 1);
  // WHY: Gathered's second ensures is about chunks Back(i, t); chunk c is Back(i, t) for this t.
  assert Back(i, Back(i, c, N), N) == c;
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. WindowPrefix and Gathered are inductions on k with one recursive call each; WindowPrefix's
    call also moves i, so it needs `decreases k` (R1, R2). WindowIsColumn is one call (W1).
    AllReduceCorrect starts Gathered from what reduce-scatter leaves, Reduced plus WindowIsColumn
    at every node (R5), and ends by naming chunk c (R6).
H2. Gathered's step: after the recursive call, two forall statements, one per ensures, with three
    asserts about Back(i, k - 1, N), the chunk step k - 1 wrote, and Fwd(Back(i, 1, N), 1, N), the
    reduced chunk of the predecessor (R4, W2). AllReduceCorrect's last line names chunk c as
    Back(i, t, N) for t = Back(i, c, N) (R6).
H3. In Gathered:
      first forall:   assert Fwd(i, 1, N) != Back(i, k - 1, N);
      second forall:  if t < k - 1 { assert Back(i, t, N) != Back(i, k - 1, N); }
                      assert Fwd(Back(i, 1, N), 1, N) == i;
    In AllReduceCorrect:
      forall j | 0 <= j < N { WindowIsColumn(data, N, Fwd(j, 1, N), j); }
      assert Back(i, Back(i, c, N), N) == c;
*/
