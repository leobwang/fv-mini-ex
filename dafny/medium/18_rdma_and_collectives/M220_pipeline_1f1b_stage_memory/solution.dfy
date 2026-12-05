// M220 | 1F1B: per-stage activation bound | 15-20 min | seq comprehension with partial lambdas, seq concatenation, prefix induction with a closed form, seq extensionality, forall statement, witness for `in`, collectives, pipeline parallelism, 1F1B, InfiniBand RC
// GOAL
//   Pipeline parallelism with the 1F1B schedule (PipeDream-Flush, as in Megatron-LM), as a
//   spec-level model of the op order on ONE stage. A model is cut into S >= 1 stages 0 .. S - 1,
//   and a batch into M microbatches 0 .. M - 1. Stage s (0 <= s < S) runs, for each microbatch m,
//   a forward op F(m), which stores m's activations on the stage, and later a backward op B(m),
//   which frees them. Warmup(S, s, M) is w = min(S - 1 - s, M). Order(S, s, M) is stage s's 1F1B
//   order: w warm-up forwards F(0) .. F(w - 1), then M - w steady pairs F(w + j), B(j) for
//   j = 0 .. M - w - 1, then the w cool-down backwards B(M - w) .. B(M - 1); 2 * M ops in all.
//   InFlight(ops) is (number of F) - (number of B) in ops: the activations the stage holds after
//   running ops. Prove (a) ActivationBound: after every prefix of Order(S, s, M), 0 <= InFlight
//   <= S - s (GPipe, all forwards then all backwards, would hold M); (b) BackwardAfterForward:
//   every B(m) in the order comes after F(m); (c) BoundAttained: when M >= S, stage 0 holds S
//   activations after its first S ops, so the bound in (a) is reached and is not vacuous.
//   Named subset (context only: nothing below is used by the proofs). Neighbouring stages talk
//   over InfiniBand with RC (Reliable Connection) transport only: one queue pair (QP: a send queue
//   and a receive queue at each end of a connection) per neighbour pair. Activations go to stage
//   s + 1 and gradients back to stage s - 1, each as one SEND message into a receive buffer posted
//   by the other side. A QP's states are RESET, INIT (initialised), RTR (ready to receive), RTS
//   (ready to send) and ERR (error); the drain states SQD/SQE are omitted. ModifyQP, the call
//   that moves a QP between states, has the edges RESET->INIT, INIT->INIT, INIT->RTR, RTR->RTS,
//   RTS->RTS, any->RESET and any->ERR. PostSend (queue a send) is legal only in RTS, PostRecv
//   (post a receive buffer) in INIT, RTR or RTS. Every QP is taken to be in RTS already.
//   Channel: each QP carries messages in FIFO order, and RC makes it reliable, so Drop (a message
//   lost), Dup (a message delivered twice) and reordering do not occur. This problem never looks
//   inside it, since it fixes only the order of ops on one stage. Not modeled: the QP state
//   machine itself, posts in ERR being flushed, memory windows, zero-length requests, and time
//   (each op would take one cycle; when each op can run, across stages, is a separate problem).
//
// GUIDE
//   Entries R1–R5, W1–W3: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemmas below have SKELETONs: the order in which those entries are used.

// BEGIN SPEC
datatype Op = F(m: nat) | B(m: nat)

// w = min(S - 1 - s, M): the warm-up forwards of stage s
function Warmup(S: nat, s: nat, M: nat): nat
  requires s < S
{
  if S - 1 - s < M then S - 1 - s else M
}

// the 1F1B (PipeDream-Flush) order of stage s: warm-up, steady 1F1B pairs, cool-down
function Order(S: nat, s: nat, M: nat): seq<Op>
  requires s < S
{
  var w := Warmup(S, s, M);
  seq(w, i requires 0 <= i < w => F(i))
  + seq(2 * (M - w), i requires 0 <= i < 2 * (M - w) =>
      if i % 2 == 0 then F(w + i / 2) else B(i / 2))
  + seq(w, i requires 0 <= i < w => B(M - w + i))
}

// activations held after running ops: (number of F) - (number of B)
ghost function InFlight(ops: seq<Op>): int
{
  if |ops| == 0 then 0
  else InFlight(ops[..|ops| - 1]) + (if ops[|ops| - 1].F? then 1 else -1)
}
// END SPEC

// WHY: the bound is not inductive by itself (after the warm-up InFlight goes up AND down); the
// exact value after every prefix is, in three regimes: warm-up, steady pairs, cool-down.
lemma Held(S: nat, s: nat, M: nat, k: nat)
  requires s < S && k <= |Order(S, s, M)|
  ensures var w := Warmup(S, s, M);
    InFlight(Order(S, s, M)[..k])
      == if k <= w then k else if k <= 2 * M - w then w + (k - w) % 2 else 2 * M - k
{
  if k > 0 {
    Held(S, s, M, k - 1);
    var o := Order(S, s, M);
    // WHY: InFlight peels off the LAST op; it unfolds on o[..k] only after this step
    assert o[..k][..k - 1] == o[..k - 1];
  }
}

/* SKELETON · ActivationBound
  1. The bound alone is not inductive: after the warm-up InFlight goes up on every F and down on
     every B, and "at most S - s before" says nothing about the next op. Write a helper lemma,
     outside the spec regions, with parameters S, s, M, k, requires s < S and
     k <= |Order(S, s, M)|, that gives the EXACT value of InFlight(Order(S, s, M)[..k]). With
     w = Warmup(S, s, M) it has three regimes, one `if … then … else` in the ensures:   R1, W1
       warm-up,  k <= w:                 k (only forwards so far)
       steady,   w < k <= 2 * M - w:     w, or w + 1 just after the F of a pair (k - w odd)
       cool-down, k > 2 * M - w:         the backwards still to run, 2 * M - k
     shape: ensures var w := Warmup(S, s, M); InFlight(Order(S, s, M)[..k]) == if k <= w …
  2. Prove the helper by induction on k: for k > 0, one recursive call at k - 1 (an `if` with no
     else: k == 0 needs nothing).                                                             R3
  3. In the same branch, after the call: the extensionality step on the prefix (name the order
     o first, with var o := Order(S, s, M);). InFlight peels off the LAST op, so it unfolds on
     o[..k] only after that step. Which op o[k - 1] is (which segment of the concatenation,
     which F or B) the verifier works out by itself.                                     R2, R1
  4. ActivationBound: a forall statement over k, with the range of the ensures, whose body is
     one call of the helper at k. Every regime lies in 0 .. w + 1, and w + 1 <= S - s: the
     verifier does that arithmetic by itself.                                            R4, W2
  Checkpoints. Try them on a copy with `tools/check-file <copy>`. The stub (empty body), or
  ActivationBound without the forall statement: one error, "a postcondition could not be proved
  on this return path" at ActivationBound's `{`, related location its ensures. Without the
  extensionality step (step 3): one error, the same message at the helper's `if k > 0 {` line,
  related location the helper's ensures. The same single error without the recursive call
  (step 2), and with the steady regime written as w + 1 throughout. A forall statement with an
  empty body adds a warning, "Could not find a trigger for this quantifier", which the checker
  counts as an error.
*/

// BEGIN SPEC
lemma ActivationBound(S: nat, s: nat, M: nat)
  requires s < S
  ensures forall k: int :: 0 <= k <= |Order(S, s, M)| ==>
    0 <= InFlight(Order(S, s, M)[..k]) <= S - s
// END SPEC
{
  forall k | 0 <= k <= |Order(S, s, M)| {
    Held(S, s, M, k);
  }
}

/* SKELETON · BackwardAfterForward
  1. Name the order and the warm-up (var o := Order(S, s, M); var w := Warmup(S, s, M);), then
     a forall statement over j and m with the range of the ensures and
     `ensures F(m) in o[..j]`. Write m: nat (here Dafny also infers nat if you leave the type
     out, but m: int fails).                                                                 W3
  2. In its body, the witness: the position p of F(m), and assert o[p] == F(m);. F(m) is the
     warm-up op at position m when m < w, and otherwise the F of a steady pair, at position
     w + 2 * (m - w). The verifier never invents p, but once it has o[p] it sees p < j by
     itself: B(m) is the second op of a later steady pair, or in the cool-down.          R5, W3
  Checkpoints. The stub (empty body): one error, "a postcondition could not be proved on this
  return path" at BackwardAfterForward's `{`, related location its ensures. Without the witness
  assert: one error, "possible violation of postcondition of forall statement" at the forall's
  `ensures`. With p := m for every m (the warm-up position only): one error, "assertion might not
  hold" at the witness assert. Without the `ensures` of the forall statement: a warning, "the
  conclusion of the body of this forall statement will not be known outside the forall
  statement" (counted as an error), and the stub's postcondition error.
*/

// BEGIN SPEC
lemma BackwardAfterForward(S: nat, s: nat, M: nat)
  requires s < S
  ensures forall j: int, m: nat :: 0 <= j < |Order(S, s, M)| && Order(S, s, M)[j] == B(m) ==>
    F(m) in Order(S, s, M)[..j]
// END SPEC
{
  var o := Order(S, s, M);
  var w := Warmup(S, s, M);
  forall j: int, m: nat | 0 <= j < |o| && o[j] == B(m) ensures F(m) in o[..j] {
    // WHY: the verifier never invents the index of F(m): the warm-up op, or the F of a steady pair
    var p := if m < w then m else 2 * m - w;
    assert o[p] == F(m);
  }
}

/* SKELETON · BoundAttained
  1. One call of the ActivationBound helper at s = 0 and k = S. With M >= S the warm-up of stage
     0 is w = S - 1, op S - 1 is the F of the first steady pair, and the helper's value there is
     w + 1 = S.                                                                               W2
  Checkpoints. Without the call (the stub): one error, "a postcondition could not be proved on
  this return path" at BoundAttained's `{`, related location its ensures.
*/

// BEGIN SPEC
lemma BoundAttained(S: nat, M: nat)
  requires 0 < S <= M
  ensures InFlight(Order(S, 0, M)[..S]) == S
// END SPEC
{
  Held(S, 0, M, S);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. "At most S - s" is not inductive. Prove the exact value of InFlight after every prefix
    instead (W1): one helper lemma, induction on k (R3) with the prefix step (R2), three regimes.
    ActivationBound and BoundAttained are then calls of it (R4, W2). BackwardAfterForward needs a
    witness position for F(m) (R5, W3).
H2. Helper body: if k > 0 { <helper>(S, s, M, k - 1); then the R2 step on o[..k] }.
    ActivationBound: forall k | 0 <= k <= |Order(S, s, M)| { <helper>(S, s, M, k); }.
    BackwardAfterForward: F(m) sits at position m (m < w) or w + 2 * (m - w).
H3. lemma Held(S: nat, s: nat, M: nat, k: nat)
      requires s < S && k <= |Order(S, s, M)|
      ensures var w := Warmup(S, s, M);
        InFlight(Order(S, s, M)[..k])
          == if k <= w then k else if k <= 2 * M - w then w + (k - w) % 2 else 2 * M - k
    (step: assert o[..k][..k - 1] == o[..k - 1];)
    witness: var p := if m < w then m else 2 * m - w; assert o[p] == F(m);
*/
