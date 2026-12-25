// E128 | Verb gating on a queue pair | 2-3 min | two out-parameters, if statement, datatype update, set display membership, RDMA verbs, InfiniBand QP states
// GOAL
//   Model: InfiniBand RC (reliable connected) transport only. A queue pair (QP) is one end of a
//   connection: its state, a send queue sq and a receive queue rq. A queue holds the work
//   requests (WRs) posted to it, here int ids, oldest first. States: RESET, INIT, RTR (ready to
//   receive), RTS (ready to send) and ERR only (SQD and SQE are not modeled). A verb checks the
//   state before it queues anything: PostSend (ibv_post_send) is legal only in RTS, PostRecv
//   (ibv_post_recv) in INIT, RTR or RTS. Receives may be posted before the connection is up so
//   that the peer's first SEND never meets an empty receive queue. Each method returns the new
//   QP qp' and a flag ok: ok exactly when the post is legal; then wr is appended at the END of
//   its queue and nothing else changes; otherwise qp' == qp. The model refuses every post in
//   RESET and ERR (real verbs accept a post in ERR and flush it at once with an error
//   completion; that is not modeled).
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The methods below have a SKELETON each: the order in which those entries are used.

// BEGIN SPEC
datatype QPState = RESET | INIT | RTR | RTS | ERR
datatype QP = QP(state: QPState, sq: seq<int>, rq: seq<int>)
// END SPEC

/* SKELETON · PostSend
  1. The flag first: ok is the legality test, computed by code from qp.state.               R1
  2. Then the refusal answer, qp' := qp. It is already right whenever ok is false.          R1
  3. Only if ok: replace it by qp with wr added at the end of sq, one datatype update
     that names only the field that changes.                                                R2
  Checkpoints. The empty body: five errors. Three are "a postcondition could not be proved on
  this return path", one per ensures; the other two are "out-parameter … might be
  uninitialized", for ok and for qp' (an out-parameter must be assigned on every path). Steps 1–2
  without step 3: one such error, related location ok ==> qp' == qp.(sq := qp.sq + [wr]). The same
  error for wr added at the front ([wr] + qp.sq). A test that also lets RTR post: one such error,
  related location ok == (qp.state == RTS).
*/

// BEGIN SPEC
method PostSend(qp: QP, wr: int) returns (qp': QP, ok: bool)
  ensures ok == (qp.state == RTS)
  ensures ok ==> qp' == qp.(sq := qp.sq + [wr])
  ensures !ok ==> qp' == qp
// END SPEC
{
  ok := qp.state == RTS;
  qp' := qp;
  if ok { qp' := qp.(sq := qp.sq + [wr]); }
}

/* SKELETON · PostRecv
  1. The flag: three states accept a receive, so the test is membership of qp.state in a
     set display of those three.                                                            R3
  2. The refusal answer qp' := qp, then the update under if ok, as in PostSend, but of rq.  R1, R2
  Checkpoints. Testing qp.state == RTS only: one error "a postcondition could not be proved
  on this return path", related location ok == (qp.state in {INIT, RTR, RTS}). Updating sq
  instead of rq: the same error, related location ok ==> qp' == qp.(rq := qp.rq + [wr]).
  The update without the if: the same error, related location !ok ==> qp' == qp.
*/

// BEGIN SPEC
method PostRecv(qp: QP, wr: int) returns (qp': QP, ok: bool)
  ensures ok == (qp.state in {INIT, RTR, RTS})
  ensures ok ==> qp' == qp.(rq := qp.rq + [wr])
  ensures !ok ==> qp' == qp
// END SPEC
{
  ok := qp.state in {INIT, RTR, RTS};
  qp' := qp;
  if ok { qp' := qp.(rq := qp.rq + [wr]); }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. ok is a test on qp.state alone; compute it first (R1). When ok is false the answer is qp
    itself, unchanged.
H2. Assign qp' := qp, then `if ok { … }` with a datatype update of the one queue (R2), as in
    W1. PostRecv's test is membership in a set display of three states (R3).
H3. PostSend: ok := qp.state == RTS; qp' := qp; if ok { qp' := qp.(sq := qp.sq + [wr]); }
    PostRecv: ok := qp.state in {INIT, RTR, RTS}; then the same two lines with rq.
*/
