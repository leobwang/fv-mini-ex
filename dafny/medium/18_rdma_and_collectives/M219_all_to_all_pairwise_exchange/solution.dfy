// M219 | All-to-all by pairwise exchange | 15-20 min | array2, array2 initializer, nested for loops, invariant tracking a recursive spec function, strengthened lemma indexed by ring distance, exists witness, ghost predicate around an exists, linear ring-index helpers, collectives, MoE all-to-all, InfiniBand RC
// GOAL
//   The all-to-all collective (the expert-parallel token exchange of a mixture-of-experts layer),
//   as a spec-level model. N >= 2 nodes, ranks 0 .. N - 1, sit on a ring. Fwd(i, k, N) is i + k
//   and Back(i, k, N) is i - k, each wrapped into 0 .. N - 1 by one `if` (never `%` by N). inp is
//   an N x N array2 (2-D array): inp[i, j] is node i's block for node j. The pairwise-exchange
//   schedule has N steps s = 0 .. N - 1: in step s every node i sends inp[i, Fwd(i, s, N)] to
//   node Fwd(i, s, N), which stores it in its slot for i (step 0 is each node's copy to itself).
//   The ghost function Held(inp, j, i, s, N) is what node j's slot for node i holds after steps
//   0 .. s - 1: 0 until i's block for j arrives, inp[i, j] from then on.
//   (1) StepIsPermutation: in every step s the map i |-> Fwd(i, s, N) is a permutation, i.e. a
//   perfect matching between senders and receivers (not pairwise swaps: node i sends to i + s
//   and receives from i - s). It is one-to-one (no two senders hit one receiver: no incast) and
//   onto (Receives(j, s, N): some node sends to j). Receives is a ghost predicate so that the
//   `forall j` in the ensures has a trigger.
//   (2) Delivers: after all N steps every slot is filled, Held(inp, j, i, N, N) == inp[i, j]:
//   node j holds every node's block for it, so the schedule really is an all-to-all.
//   (3) AllToAll(inp, N, steps): run the first `steps` steps of the schedule (0 <= steps <= N;
//   steps = N is the whole collective, fewer is what has arrived when an expert starts computing
//   on its first blocks while the exchange goes on) on a fresh array2 out, where out[j, i] is
//   node j's slot for node i, step loop outside and node loop inside. Prove
//   out[j, i] == Held(inp, j, i, steps, N). Held is ghost, so code cannot call it. The spec sees
//   only what out holds at the end, not the loop order: write the schedule's loops anyway
//   (cheatsheet Traps).
//   Named subset: InfiniBand RC (Reliable Connected) transport only, one queue pair (QP) per
//   ordered pair of nodes. QP states RESET, INIT, RTR (Ready To Receive), RTS (Ready To Send) and
//   ERR (error); SQD and SQE (Send Queue Drained, Send Queue Error) are omitted. ModifyQP, the
//   verb that moves a QP between states, has the edges RESET->INIT, INIT->INIT, INIT->RTR,
//   RTR->RTS, RTS->RTS, any->RESET and any->ERR; PostSend is legal only in RTS, PostRecv in INIT,
//   RTR or RTS. Every QP is taken to be in RTS already, and each transfer of a step is one RC
//   RDMA WRITE: a one-sided write of one block into the receiver's memory region (a buffer
//   registered with its network card), with no receive posted. Channel: abstracted away. RC is
//   reliable and in order, so each transfer lands within its own step: there is no Drop, no Dup
//   and no reordering, and the spec has no packets or queues at all. Not modeled: the QP state
//   machine itself, requests posted in ERR (they complete with an error and do nothing), memory
//   windows, zero-length requests, timing and overlap of steps. Values are ints.
//
// GUIDE
//   Entries R1–R4, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The two lemmas and the method below have SKELETONs: the order in which those entries are
//   used.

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

// node j receives a block in step s: some node sends to it
ghost predicate Receives(j: int, s: int, N: int)
  requires 0 <= s < N
{
  exists i :: 0 <= i < N && Fwd(i, s, N) == j
}

// what node j's slot for node i holds after steps 0 .. s - 1 (0: nothing has arrived yet)
ghost function Held(inp: array2<int>, j: int, i: int, s: int, N: int): int
  reads inp
  requires inp.Length0 == N && inp.Length1 == N && 0 <= j < N && 0 <= i < N && 0 <= s <= N
{
  if s == 0 then 0
  else if Fwd(i, s - 1, N) == j then inp[i, j]
  else Held(inp, j, i, s - 1, N)
}
// END SPEC

/* SKELETON · StepIsPermutation
  1. One-to-one needs nothing: Fwd is linear (one `if`), and the verifier proves the first
     ensures by itself.                                                                       R1
  2. Onto: a `forall j | 0 <= j < N ensures Receives(j, s, N) { … }` statement. The verifier
     never invents the sender. Name it in the body with one `assert` saying that it sends to j:
     step s goes s places forward, so the sender is s places back from j.                    R1
  Checkpoints. Try them on a copy with `tools/check-file <copy>`. The stub (empty body): one
  error, "a postcondition could not be proved on this return path" at the lemma's `{`, related
  location the Receives ensures (the one-to-one ensures is already proved). The forall statement
  with an empty body: one error, "possible violation of postcondition of forall statement" at its
  `ensures Receives(j, s, N)`, related location the `exists` in the body of Receives.
*/

// BEGIN SPEC
lemma StepIsPermutation(N: int, s: int)
  requires 2 <= N && 0 <= s < N
  ensures forall i1, i2 :: 0 <= i1 < N && 0 <= i2 < N && Fwd(i1, s, N) == Fwd(i2, s, N) ==> i1 == i2
  ensures forall j :: 0 <= j < N ==> Receives(j, s, N)
// END SPEC
{
  forall j | 0 <= j < N
    ensures Receives(j, s, N)
  {
    // WHY: the verifier never invents the sender; naming it puts the witness in the proof
    assert Fwd(Back(j, s, N), s, N) == j;
  }
}

// WHY: Delivers speaks about step N only, and Held unfolds one step at a time; this is the
// statement for every step count s, indexed by the ring distance Back(j, i, N) from i to j (the
// step in which i sends to j). Dafny proves it by automatic induction on s.
lemma HeldAfter(inp: array2<int>, N: int, i: int, j: int, s: int)
  requires 2 <= N && inp.Length0 == N && inp.Length1 == N
  requires 0 <= i < N && 0 <= j < N && 0 <= s <= N
  ensures Held(inp, j, i, s, N) == if Back(j, i, N) < s then inp[i, j] else 0
{
}

/* SKELETON · Delivers
  1. Delivers speaks about step N only, and the verifier unfolds Held one step at a time: from
     Held(inp, j, i, N, N) it gets Held(inp, j, i, N - 1, N), about which it knows nothing.
     Write a helper lemma, outside the spec regions, about Held after s steps, for every
     0 <= s <= N.                                                                             R2
  2. The helper's ensures says which slots are filled after s steps. Index it by the ring
     distance from sender i to receiver j, which is the step in which i sends to j: j - i
     wrapped into 0 .. N - 1, that is Back(j, i, N) (no new function needed).                 R2
       shape: Held(inp, j, i, s, N) == if <distance> < s then … else …
  3. The helper's body can stay empty: Dafny proves a lemma like this by induction on s by
     itself (automatic induction).                                                           R2
  4. Delivers: a `forall i, j | 0 <= i < N && 0 <= j < N ensures Held(inp, j, i, N, N) == …`
     statement whose body calls the helper at s = N. Every distance is below N.               R1, R2
  Checkpoints. Try them on a copy with `tools/check-file <copy>`. The stub (empty body): one
  error, "a postcondition could not be proved on this return path" at Delivers' `{`, related
  location its ensures. The forall statement without the helper call: one error, "possible
  violation of postcondition of forall statement" at its `ensures`. The distance the wrong way
  round (Back(i, j, N)) in the helper: one error, "a postcondition could not be proved on this
  return path" at the helper's `{`, related location its ensures. `<= s` for `< s`: the same
  error.
*/

// BEGIN SPEC
lemma Delivers(inp: array2<int>, N: int)
  requires 2 <= N && inp.Length0 == N && inp.Length1 == N
  ensures forall i, j :: 0 <= i < N && 0 <= j < N ==> Held(inp, j, i, N, N) == inp[i, j]
// END SPEC
{
  forall i, j | 0 <= i < N && 0 <= j < N
    ensures Held(inp, j, i, N, N) == inp[i, j]
  {
    HeldAfter(inp, N, i, j, N);
  }
}

/* SKELETON · AllToAll
  1. Allocate out as a fresh N x N array2 whose cells all start at 0, which is Held after 0
     steps: `new int[N, N]((_, _) => 0)`. It is fresh, so writing out never changes inp.     R3
  2. The step loop `for s := 0 to steps`, and inside it the node loop `for i := 0 to N`. Body:
     the receiver d := Fwd(i, s, N), then out[d, i] := inp[i, d];                              W1
  3. The outer invariant: every slot of out is Held after s steps.                            W1
       shape: forall i, j :: 0 <= i < N && 0 <= j < N ==> out[j, i] == Held(inp, j, i, s, N)
  4. The node loop writes out, so at its head every cell of out is forgotten (R4). Two inner
     invariants, the shape of step 3 split by sender: the senders i' < i have done step s, so
     their slots are Held after s + 1 steps; the senders i <= i' < N have not, so theirs are
     still Held after s steps.                                                                R4, W1
  5. Nothing after the loops: the outer invariant at s = steps is the postcondition. For the
     write, the verifier unfolds Held(…, s + 1, N) one step by itself; Delivers is not
     needed here.                                                                             W1
  Checkpoints. Try them on a copy with `tools/check-file <copy>`. The stub (empty body): two
  errors, "a postcondition could not be proved on this return path" (related location the
  fresh(out) ensures) and "out-parameter 'out' … might be uninitialized". The loops of step 2
  with no invariants: one error, "a postcondition could not be proved on this return path" at
  AllToAll's `{`, related location the out[j, i] ensures. A plain `new int[N, N]` (no
  initializer): one error, "this loop invariant could not be proved on entry" on the outer
  invariant. Without the outer invariant: two errors, the same postcondition error as with no
  invariants and "this loop invariant could not be proved on entry" on the second inner
  invariant (senders not yet done).
  Without the first inner invariant (senders done): one error, "this invariant could not be
  proved to be maintained by the loop" on the outer invariant. Without the second inner
  invariant: one error, the same message on the first inner invariant.
*/

// BEGIN SPEC
method AllToAll(inp: array2<int>, N: int, steps: int) returns (out: array2<int>)
  requires 2 <= N && inp.Length0 == N && inp.Length1 == N && 0 <= steps <= N
  ensures fresh(out) && out.Length0 == N && out.Length1 == N
  ensures forall i, j :: 0 <= i < N && 0 <= j < N ==> out[j, i] == Held(inp, j, i, steps, N)
// END SPEC
{
  // WHY: Held after 0 steps is 0; a plain new int[N, N] has cells the verifier knows nothing
  // about
  out := new int[N, N]((_, _) => 0);
  for s := 0 to steps
    invariant forall i, j :: 0 <= i < N && 0 <= j < N ==> out[j, i] == Held(inp, j, i, s, N)
  {
    for i := 0 to N
      // WHY: the node loop writes out, so without these lines every cell of out is forgotten at
      // its head; together they say which senders have done step s.
      invariant forall i', j :: 0 <= i' < i && 0 <= j < N ==> out[j, i'] == Held(inp, j, i', s + 1, N)
      invariant forall i', j :: i <= i' < N && 0 <= j < N ==> out[j, i'] == Held(inp, j, i', s, N)
    {
      var d := Fwd(i, s, N);
      out[d, i] := inp[i, d];
    }
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. StepIsPermutation: only onto needs work, and it needs a witness (R1). Delivers: the last step
    alone is not provable; generalize to every step count s, by ring distance (R2). AllToAll: out
    starts as Held after 0 steps (R3), the loops follow Held step by step, and a nested loop that
    writes an array must restate what the outer loop knows (R4, W1).
H2. Onto: the sender to j in step s is Back(j, s, N); assert that it sends to j inside a forall
    statement (R1). Delivers: a helper lemma saying slot (j, i) is filled after s steps exactly
    when Back(j, i, N) < s, called at s = N inside a forall statement (R2). AllToAll: every cell
    starts at 0 (R3); the outer invariant says out is Held after s steps, and two inner ones split
    the senders into done (s + 1) and not yet (s) (R4, W1).
H3. forall j | 0 <= j < N ensures Receives(j, s, N) { assert Fwd(Back(j, s, N), s, N) == j; }
    helper ensures Held(inp, j, i, s, N) == if Back(j, i, N) < s then inp[i, j] else 0
    invariant forall i, j :: 0 <= i < N && 0 <= j < N ==> out[j, i] == Held(inp, j, i, s, N)
    (inner: that line with i' for i, split into 0 <= i' < i at s + 1 and i <= i' < N at s)
*/
