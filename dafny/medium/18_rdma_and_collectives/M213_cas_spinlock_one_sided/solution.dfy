// M213 | Spinlock from one-sided CAS | 12-18 min | ghost predicate Next, such-that on a step label, shared destructor, forall statement, trigger, given inductive invariant, ownership token, rdma, InfiniBand RC, CMP_SWAP
// GOAL
//   Three clients (Client = 0, 1, 2) share a spinlock: a lock word in a server's memory that
//   they take and release with one-sided RDMA verbs (the server's NIC executes them; no server
//   code runs). InfiniBand subset: RC (Reliable Connection) transport only. Each client reaches
//   the server through a QP (queue pair: the connection's send and receive queues). QP states:
//   RESET, INIT, RTR (ready to receive), RTS (ready to send), ERR (error); SQD (send queue
//   drained) and SQE (send queue error) are omitted. The ModifyQP (change-state verb) edges are
//   RESET->INIT, INIT->INIT, INIT->RTR, RTR->RTS, RTS->RTS, any->RESET and any->ERR. PostSend
//   (queue a request) is legal only in RTS, PostRecv (queue a receive buffer) in INIT, RTR or
//   RTS. Here every client's QP is connected and stays in RTS, so posting is always legal and
//   the QP state is not modelled. Two verbs: CMP_SWAP (an 8-byte atomic compare-and-swap that
//   returns the original value) and RDMA WRITE. Not modelled: posts in ERR being flushed,
//   memory windows, zero-length requests, WRITE completions, and the 2^64 wrap (the word is an
//   unbounded int). Channel model, a reliable FIFO per QP: q[c] is the queue of requests client
//   c posted that the responder has not executed yet, oldest first. RC retransmission hides
//   loss and duplication (no Drop, no Dup), and a QP's requests execute in post order (no
//   reordering inside a QP); requests of different QPs interleave arbitrarily. CMP_SWAPs are
//   atomic with respect to each other (IBV_ATOMIC_HCA: atomics through one NIC are atomic), and
//   the 8-byte aligned WRITE is modelled as a single store, so each Exec step changes the word
//   in one indivisible step. The word is 0 when free and c + 1 when
//   client c holds it. pc[c] is Idle, Trying or Holding; resp[c] is Some(original word), the
//   CAS response on its way back to c, or None. Steps: Issue(c) (Idle -> Trying, post Cas, a
//   CMP_SWAP 0 -> c + 1); Exec(c) (the oldest request of q[c] executes; a WriteZero sets the
//   word to 0); GetResp(c) (original 0: Holding, else back to Idle); Release(c) (Holding ->
//   Idle, post WriteZero, an RDMA WRITE of 0 that c does not wait for). Next(s, s'): some step
//   leads from s to s'. Safe(s): at most one client is Holding. The inductive invariant Inv is
//   given and frozen. ClientOk(s, c): c is in one of its six possible local states. Owns(s, c):
//   c is Holding, or its successful CAS response is on its way, or its release WRITE is still
//   queued. Inv: ClientOk for every client, and the ownership token: Owns(s, c) iff the word is
//   c + 1. InitInv (Init ==> Inv) is given with its proof. Prove InvSafe (Inv ==> Safe) and
//   InvStep (Inv and one Next step ==> Inv after it).
//
// GUIDE
//   Entries R1–R4, W1–W2: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemmas below have SKELETONs: the order in which those entries are used.

// BEGIN SPEC
const N := 3
type Client = c: int | 0 <= c < N

datatype PC = Idle | Trying | Holding
datatype Req = Cas | WriteZero
datatype Option<T> = None | Some(v: T)

// word: the lock word in the server's memory; 0 means free, c + 1 means held by client c.
// For each client c: pc[c] its program counter, q[c] the requests its QP has posted that the
// responder has not executed yet (oldest first), resp[c] the CAS response on its way back.
datatype State = State(word: int, pc: seq<PC>, q: seq<seq<Req>>, resp: seq<Option<int>>)

ghost predicate WF(s: State)
{
  |s.pc| == N && |s.q| == N && |s.resp| == N
}

ghost predicate Init(s: State)
{
  s == State(0, [Idle, Idle, Idle], [[], [], []], [None, None, None])
}

datatype Step = Issue(c: Client) | Exec(c: Client) | GetResp(c: Client) | Release(c: Client)

ghost predicate NextStep(s: State, s': State, st: Step)
{
  && WF(s)
  && match st
     // c posts CMP_SWAP(compare 0, swap c + 1) on its QP and starts waiting
     case Issue(c) =>
       && s.pc[c] == Idle
       && s' == s.(pc := s.pc[c := Trying], q := s.q[c := s.q[c] + [Cas]])
     // the responder executes the OLDEST request of c's QP, atomically on the word
     case Exec(c) =>
       && |s.q[c]| > 0
       && if s.q[c][0] == Cas then
            s' == s.(word := if s.word == 0 then c + 1 else s.word,
                     q := s.q[c := s.q[c][1..]],
                     resp := s.resp[c := Some(s.word)])
          else
            s' == s.(word := 0, q := s.q[c := s.q[c][1..]])
     // the CAS response (the original word) reaches c: 0 means the swap happened
     case GetResp(c) =>
       && s.resp[c].Some?
       && s' == s.(pc := s.pc[c := if s.resp[c].v == 0 then Holding else Idle],
                   resp := s.resp[c := None])
     // the holder posts an RDMA WRITE of 0 to the word and moves on without waiting
     case Release(c) =>
       && s.pc[c] == Holding
       && s' == s.(pc := s.pc[c := Idle], q := s.q[c := s.q[c] + [WriteZero]])
}

ghost predicate Next(s: State, s': State)
{
  exists st :: NextStep(s, s', st)
}

ghost predicate Safe(s: State)
{
  && WF(s)
  && forall c: Client, d: Client :: s.pc[c] == Holding && s.pc[d] == Holding ==> c == d
}

// ---- the inductive invariant (given) ----

// the six local states a client can be in: its program counter, queue and response agree
ghost predicate ClientOk(s: State, c: Client)
  requires WF(s)
{
  match s.pc[c]
  case Idle    => s.resp[c] == None && (s.q[c] == [] || s.q[c] == [WriteZero])
  case Trying  => || (s.resp[c] == None && (s.q[c] == [Cas] || s.q[c] == [WriteZero, Cas]))
                  || (s.resp[c].Some? && s.q[c] == [])
  case Holding => s.resp[c] == None && s.q[c] == []
}

// c owns the lock in one of three forms: it holds it, its successful CAS response is on its
// way to it, or its release WRITE has not executed yet
ghost predicate Owns(s: State, c: Client)
  requires WF(s)
{
  s.pc[c] == Holding || s.resp[c] == Some(0) || WriteZero in s.q[c]
}

ghost predicate Inv(s: State)
{
  && WF(s)
  && (forall c: Client :: ClientOk(s, c))
  && (forall c: Client :: Owns(s, c) <==> s.word == c + 1)
}

lemma InitInv(s: State)
  requires Init(s)
  ensures Inv(s)
{}
// END SPEC

/* SKELETON · InvSafe
  1. Safe's second conjunct is a forall over two clients. Prove it with a forall statement over
     c and d: its range (after |) is "both are Holding", its ensures is c == d. WF(s) comes
     from Inv with no step.                                                                  R1
  2. In its body: a Holding client owns the lock, and the token clause of Inv then says the
     word is c + 1. But that clause is a forall, used only at terms Owns(s, ..) already in the
     proof, and the goal mentions only s.pc. Mention Owns at both c and d.                 R2, W1
  Checkpoints, each on a copy of the solution. Empty body: one error, "a postcondition could
  not be proved on this return path", related locations ensures Safe(s) and the forall line
  of Safe. Without step 2: one error, "possible violation of postcondition of forall
  statement", at the forall statement's ensures c == d.
  Try a checkpoint on a copy: tools/check-file <copy>
*/

// BEGIN SPEC
lemma InvSafe(s: State)
  requires Inv(s)
  ensures Safe(s)
// END SPEC
{
  forall c: Client, d: Client | s.pc[c] == Holding && s.pc[d] == Holding
    ensures c == d
  {
    // WHY: Inv's token clause fires only at Owns(s, _) terms; the goal mentions only s.pc.
    assert Owns(s, c) && Owns(s, d);
  }
}

/* SKELETON · InvStep
  1. Next(s, s') is an exists over step labels. Name the step with :|. Every Step constructor
     has a field c (the acting client), so st.c needs no case split and no guard.            R3
  2. The acting client may change the word, and the token clause of every client d mentions
     the word. Before anything else, mention the token clause of the OLD state at st.c: what
     the old Inv says about the actor tells the verifier who held the lock before the step.  R4
  3. Inv(s') is WF(s') (no step needed) and two foralls over clients. Prove both with ONE
     forall statement over d whose ensures is the conjunction of the two bodies at s', d.   R1
  4. In its body, the old facts at d: mention ClientOk(s, d) and the token clause of s at d.
     No case split on the step: the verifier unfolds NextStep's four cases by itself.    R2, W2
  Checkpoints, each on a copy of the solution. Empty body: two errors, "a postcondition could
  not be proved on this return path" at InvStep's `{`, related locations ensures Inv(s') and
  the ClientOk line of Inv (one error) and the Owns line of Inv (the other). Without step 2:
  one error, "possible violation of postcondition of forall statement", at the Owns part of
  the forall statement's ensures. Without the token-clause mention of step 4: the same single
  error. Without the ClientOk mention of step 4: five errors (Dafny shows at most five), all
  "possible violation of postcondition of forall statement" on the ensures line; with the
  ensures laid out as in step 3, four point into the cases of ClientOk and one at its Owns
  part (another layout can show other locations).
  Try a checkpoint on a copy: tools/check-file <copy>
*/

// BEGIN SPEC
lemma InvStep(s: State, s': State)
  requires Inv(s) && Next(s, s')
  ensures Inv(s')
// END SPEC
{
  var st :| NextStep(s, s', st);
  // WHY: the actor's step may change the word; its old token clause says who held it before.
  assert Owns(s, st.c) <==> s.word == st.c + 1;
  forall d: Client
    ensures ClientOk(s', d) && (Owns(s', d) <==> s'.word == d + 1)
  {
    // WHY: the old foralls are used only at the terms ClientOk(s, d) and Owns(s, d).
    assert ClientOk(s, d);
    assert Owns(s, d) <==> s.word == d + 1;
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Both lemmas are about a forall fact (the token clause) that fires only at terms you
    mention (R2). InvSafe: one forall statement over two clients (R1, W1). InvStep: name the
    step (R3), mention the actor's old token clause (R4), then one forall statement (W2).
H2. InvSafe: in the forall statement's body, assert that both clients own the lock.
    InvStep: var st :| NextStep(s, s', st); then the old token clause at st.c, then a forall
    statement over d whose body asserts ClientOk(s, d) and the old token clause at d.
H3. InvSafe:  forall c: Client, d: Client | s.pc[c] == Holding && s.pc[d] == Holding
                ensures c == d
              { assert Owns(s, c) && Owns(s, d); }
    InvStep:  assert Owns(s, st.c) <==> s.word == st.c + 1;
              forall d: Client
                ensures ClientOk(s', d) && (Owns(s', d) <==> s'.word == d + 1)
              { … }
*/
