// H119 | Invalidation protocol over FIFO channels | 75-120 min | inductive invariant, FIFO channel, set of messages, sequence positions, seq comprehension, induction over a run, exists witness, stepping-stone asserts, milestones, memory hierarchy
// GOAL
//   Server-driven client caching with invalidations, as in Chubby: the server remembers which
//   clients hold a copy, and a write waits until each of them has acknowledged an invalidation
//   (Chubby also lets a client lease run out instead; no leases here; AFS callbacks also track
//   holders). ONE key and 3 clients (Client: an int in 0..2). The server holds the committed
//   value, holders (the clients it has sent the current value to since the last write; a client
//   sent an older value may still hold it until that write's invalidation reaches it) and pend,
//   the write in progress: Some(PW(v, waiting)) while the new value v waits for an
//   acknowledgement (Ack) from each client in waiting. Client c's copy is cache[c] (None: no
//   copy). Channel model: server-to-client channels are reliable per-client FIFO seq<Msg>
//   (toC[c], oldest first: no loss, duplication or reordering; a client receives toC[c][0]).
//   Client-to-server messages form an unordered set<CMsg> (toS), and each client has
//   at most one message of each kind in flight (FillReq(c) and Ack(c) carry only c). No timing,
//   no crashes. WF(s): one cache entry and one queue per client. Ops (Enabled says when each may
//   run, Next gives the next state, Out what it returns):
//     Read(c)       on a hit, returns cache[c].          Miss(c)    on a miss, sends FillReq(c).
//     Fill(c)       no write pending: takes FillReq(c), adds c to holders, queues Reply(value).
//     RecvReply(c)  installs the Reply at the head.      Evict(c)   drops a copy (c stays a holder).
//     RecvInval(c)  the head is Inval (an invalidation): drops c's copy and sends Ack(c).
//     Write(v)      no write pending: pend := Some(PW(v, holders)); queues an Inval behind
//                   everything already queued to each holder (a seq comprehension); holders := {}.
//     RecvAck(c)    takes Ack(c) and removes c from waiting.
//     Commit        waiting is empty: v becomes the committed value, pend := None.
//   Runs(s, ops): every op is enabled where it runs; After(s, ops): the state at the end. The NF
//   ("no FIFO") variant is the same protocol over a channel that delivers the NEWEST message
//   first: there RecvReply and RecvInval take the LAST message of toC[c].
//   1. Prove ReadsAreCurrent: in every state that a run reaches from a start state (committed
//      value v; nothing cached, queued, pending or held), a Read returns the committed value. You
//      write the inductive invariant Inv (a hole). The MILESTONEs are optional lemmas over it;
//      InvRun carries {:induction false} (Dafny would otherwise prove it by its own induction),
//      so its proof is the recursive call you write.
//   2. Prove NoFifoIsStale: without FIFO, some run from a start state leaves a client caching a
//      value that differs from the committed one (Stale). You give the run.
//
// GUIDE
//   Entries R1–R6, W1–W2: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each declaration with a hole below has a SKELETON: the order in which those entries are
//   used. Each MILESTONE has its own short SKELETON.

// BEGIN SPEC
const NC: int := 3
type Client = c: int | 0 <= c < NC

datatype Option<T> = None | Some(val: T)

// Server to client (FIFO, per client): a Reply carrying the value, or an invalidation.
datatype Msg = Reply(v: int) | Inval
// Client to server (unordered set): a request for the value, or an acknowledgement of an Inval.
datatype CMsg = FillReq(c: Client) | Ack(c: Client)
// A write in progress: the new value v, and the clients whose Ack the server still waits for.
datatype PW = PW(v: int, waiting: set<Client>)

// value: the committed value. holders: the clients sent the current value since the last write.
// pend: the write in progress. cache[c]: client c's copy. toC[c]: the FIFO queue to client c
// (oldest first). toS: the client-to-server messages in flight.
datatype Sys = Sys(value: int, holders: set<Client>, pend: Option<PW>,
                   cache: seq<Option<int>>, toC: seq<seq<Msg>>, toS: set<CMsg>)

// One cache entry and one queue per client.
ghost predicate WF(s: Sys)
{
  |s.cache| == NC && |s.toC| == NC
}

datatype Op = Read(c: Client) | Miss(c: Client) | Fill(c: Client) | RecvReply(c: Client)
            | RecvInval(c: Client) | Evict(c: Client) | Write(v: int) | RecvAck(c: Client)
            | Commit

// A client receives the OLDEST message of its queue, toC[c][0]. Fill and Write wait while a
// write is pending; Commit waits for every Ack.
ghost predicate Enabled(s: Sys, op: Op)
  requires WF(s)
{
  match op
  case Read(c) => s.cache[c].Some?
  case Miss(c) => s.cache[c].None? && FillReq(c) !in s.toS
  case Fill(c) => FillReq(c) in s.toS && s.pend.None?
  case RecvReply(c) => |s.toC[c]| > 0 && s.toC[c][0].Reply?
  case RecvInval(c) => |s.toC[c]| > 0 && s.toC[c][0].Inval?
  case Evict(c) => s.cache[c].Some?
  case Write(_) => s.pend.None?
  case RecvAck(c) => Ack(c) in s.toS && s.pend.Some?
  case Commit => s.pend.Some? && s.pend.val.waiting == {}
}

ghost function Next(s: Sys, op: Op): (s': Sys)
  requires WF(s) && Enabled(s, op)
  ensures WF(s')
{
  match op
  case Read(_) => s
  case Miss(c) => s.(toS := s.toS + {FillReq(c)})
  case Fill(c) =>
    s.(holders := s.holders + {c}, toC := s.toC[c := s.toC[c] + [Reply(s.value)]],
       toS := s.toS - {FillReq(c)})
  case RecvReply(c) =>
    s.(cache := s.cache[c := Some(s.toC[c][0].v)], toC := s.toC[c := s.toC[c][1..]])
  case RecvInval(c) =>
    s.(cache := s.cache[c := None], toC := s.toC[c := s.toC[c][1..]], toS := s.toS + {Ack(c)})
  case Evict(c) => s.(cache := s.cache[c := None])
  case Write(v) =>
    s.(pend := Some(PW(v, s.holders)), holders := {},
       toC := seq(NC, i requires 0 <= i < NC =>
                        if i in s.holders then s.toC[i] + [Inval] else s.toC[i]))
  case RecvAck(c) =>
    s.(pend := Some(s.pend.val.(waiting := s.pend.val.waiting - {c})), toS := s.toS - {Ack(c)})
  case Commit => s.(value := s.pend.val.v, pend := None)
}

// What a step returns: a Read the cached value.
ghost function Out(s: Sys, op: Op): Option<int>
  requires WF(s) && Enabled(s, op)
{
  if op.Read? then Some(s.cache[op.c].val) else None
}

// A run applies ops in order. Runs: every op is enabled where it runs. After: the state at the end.
ghost predicate Runs(s: Sys, ops: seq<Op>)
  requires WF(s)
  decreases |ops|
{
  ops == [] || (Enabled(s, ops[0]) && Runs(Next(s, ops[0]), ops[1..]))
}

ghost function After(s: Sys, ops: seq<Op>): (s': Sys)
  requires WF(s) && Runs(s, ops)
  ensures WF(s')
  decreases |ops|
{
  if ops == [] then s else After(Next(s, ops[0]), ops[1..])
}

// No FIFO: the same protocol over a channel that delivers the NEWEST message first. A client
// receives the LAST message of its queue; every other op is as above.
ghost predicate EnabledNF(s: Sys, op: Op)
  requires WF(s)
{
  match op
  case RecvReply(c) => |s.toC[c]| > 0 && s.toC[c][|s.toC[c]| - 1].Reply?
  case RecvInval(c) => |s.toC[c]| > 0 && s.toC[c][|s.toC[c]| - 1].Inval?
  case _ => Enabled(s, op)
}

ghost function NextNF(s: Sys, op: Op): (s': Sys)
  requires WF(s) && EnabledNF(s, op)
  ensures WF(s')
{
  match op
  case RecvReply(c) =>
    var q := s.toC[c];
    s.(cache := s.cache[c := Some(q[|q| - 1].v)], toC := s.toC[c := q[..|q| - 1]])
  case RecvInval(c) =>
    var q := s.toC[c];
    s.(cache := s.cache[c := None], toC := s.toC[c := q[..|q| - 1]], toS := s.toS + {Ack(c)})
  case _ => Next(s, op)
}

ghost predicate RunsNF(s: Sys, ops: seq<Op>)
  requires WF(s)
  decreases |ops|
{
  ops == [] || (EnabledNF(s, ops[0]) && RunsNF(NextNF(s, ops[0]), ops[1..]))
}

ghost function AfterNF(s: Sys, ops: seq<Op>): (s': Sys)
  requires WF(s) && RunsNF(s, ops)
  ensures WF(s')
  decreases |ops|
{
  if ops == [] then s else AfterNF(NextNF(s, ops[0]), ops[1..])
}

// Some client caches a value that differs from the committed value.
ghost predicate Stale(s: Sys)
  requires WF(s)
{
  exists c: Client :: s.cache[c].Some? && s.cache[c].val != s.value
}
// END SPEC

/* SKELETON · Inv
  Yours to write: a predicate that holds at the start states, is kept by every enabled step, and
  makes every Read return the committed value. Write one conjunct per line, each starting with
  &&: an error's related location then names one line. Nine lines in the solution, in five
  roles. Every per-client line is a forall over clients. Type its binder, `forall c: Client ::`
  (R1): c indexes a sequence, or is passed to Ack(c) with nothing else saying it is a Client.
  The value bound by Reply(x) needs no type.
  1. Cached copies. A cached value is the committed value (InvSafe needs this line). And a
     cached copy is covered: its client is a holder, or an Inval is on its way to it.
                                                                                      R1, R4
  2. Replies in flight. The same two facts for every Reply(x) in toC[c]: RecvReply turns the
     head Reply into a cached copy.                                                  R2, R4
  3. Invals. An Inval in toC[c] is the queue's LAST message and occurs there once: a position
     fact, written with `in` and a slice (R2). And while one is queued, a write is pending and
     c is in its waiting set.                                                         R2, R4
  4. Acks. Ack(c) in toS: a write is pending and c is in its waiting set; and no Inval is
     queued to c (one or the other, never both).                                         R4
  5. One more line, found from the failing step. Ask what Commit does to a copy that is
     covered only because its client is a holder.                                        R4
  The start states satisfy Inv with no step, and the frozen lemmas need nothing else from it.
  Checkpoints (a copy of the solution with one change). Inv = true: one error, "a
  postcondition could not be proved on this return path" at InvSafe's ensures. Without step 5:
  two errors at InvStep's opening brace, related locations the two value lines (Reply value,
  cached value). Step 3's position line written as "if an Inval is queued, the last message is
  Inval": one error in InvStep, related location the Ack line "no Inval queued to c" (it
  allows two Invals). Without that position line: two errors, related locations the same Ack
  line and the Reply "covered" line. `forall c ::` (no type) on the cached-value line: "index
  out of range" on that line, plus two errors that follow from it; on the Ack line "no Inval
  queued to c": one error, "value does not satisfy the subset constraints of 'Client'" at
  Ack(c) (on the other Ack line, `c in` the waiting set types c, and it verifies).
  Try a checkpoint on a copy: tools/check-file <copy>.
*/
ghost predicate Inv(s: Sys)
  requires WF(s)
{
  && (s.pend.Some? ==> s.holders == {})
  && (forall c: Client :: Inval in s.toC[c] ==> Inval !in s.toC[c][..|s.toC[c]| - 1])
  && (forall c: Client :: Inval in s.toC[c] ==> s.pend.Some? && c in s.pend.val.waiting)
  && (forall c: Client :: Ack(c) in s.toS ==> s.pend.Some? && c in s.pend.val.waiting)
  && (forall c: Client :: Ack(c) in s.toS ==> Inval !in s.toC[c])
  && (forall c: Client, x :: Reply(x) in s.toC[c] ==> x == s.value)
  && (forall c: Client, x :: Reply(x) in s.toC[c] ==> c in s.holders || Inval in s.toC[c])
  && (forall c: Client :: s.cache[c].Some? ==> s.cache[c].val == s.value)
  && (forall c: Client :: s.cache[c].Some? ==> c in s.holders || Inval in s.toC[c])
}

// MILESTONE (optional: change or delete)
// Every enabled step keeps Inv.
/* SKELETON · InvStep (milestone)
  1. Nothing to write once Inv is right: the body stays empty, and the verifier unfolds Next
     and Inv for every op by itself. While Inv is incomplete, the error sits at the opening
     brace and its related location names the line that broke, but not the op that broke it.
     To see the op, write `match op` with one empty case per op (case Read(c) => … case
     Commit =>): the error moves to the case of that op.                                 R4
  Checkpoints. Inv without the Ack line "no Inval queued to c": one error at the opening
  brace, related location the Inval line "a write is pending and c is waiting". With the
  match: the same error at `case RecvAck(c) =>`. Without step 5 of Inv, with the match: two
  errors at `case Commit =>`.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/
lemma InvStep(s: Sys, op: Op)
  requires WF(s) && Inv(s) && Enabled(s, op)
  ensures Inv(Next(s, op))
{
}

// MILESTONE (optional: change or delete)
// Under Inv, a Read returns the committed value.
/* SKELETON · InvSafe (milestone)
  1. Nothing to write: the cached-value line of Inv is the claim.                        R1
  Checkpoint. Inv without the cached-value line: one error, "a postcondition could not be
  proved on this return path" at the ensures.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/
lemma InvSafe(s: Sys, c: Client)
  requires WF(s) && Inv(s) && Enabled(s, Read(c))
  ensures Out(s, Read(c)) == Some(s.value)
{
}

// MILESTONE (optional: change or delete)
// Inv at the start of a run gives Inv at its end.
/* SKELETON · InvRun (milestone)
  1. Stated for EVERY state with Inv, not just the start states: after the first op the
     state is no longer a start state, so a hypothesis about start states says nothing there.
     decreases |ops| is there because the default measure starts with s, and a step does not
     make s smaller.                                                                     R5
  2. if ops != [] { … }: InvStep at s and ops[0] (Inv at the next state), then the recursive
     call on Next(s, ops[0]) and ops[1..].                                            R5, W2
  Checkpoints. Without the recursive call: five errors, "a postcondition could not be proved
  on this return path" at `if ops != [] {`, related locations five lines of Inv. Without
  decreases |ops|: "cannot prove termination; try supplying a decreases clause" at the
  recursive call. Without the InvStep call: it still verifies once Inv is complete (the
  verifier reads Inv's body at the call); the call makes a missing line show up in InvStep.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/
lemma {:induction false} InvRun(s: Sys, ops: seq<Op>)
  requires WF(s) && Inv(s) && Runs(s, ops)
  ensures Inv(After(s, ops))
  decreases |ops|
{
  if ops != [] {
    InvStep(s, ops[0]);
    InvRun(Next(s, ops[0]), ops[1..]);
  }
}

/* SKELETON · ReadsAreCurrent
  1. Name the start state s0 (as in the ensures). Inv(s0) holds with no step.
  2. InvRun at s0 and ops: Inv at the end of the run.                                    W2
  3. Name the end state s := After(s0, ops); if Enabled(s, Read(c)), call InvSafe(s, c).
  Checkpoints. The empty body (the stub): one error, "a postcondition could not be proved on
  this return path" at the ensures. Without the InvRun call: five errors, "a precondition for
  this call could not be proved" at the InvSafe call, related locations lines of Inv. Without
  the InvSafe call: it still verifies once Inv is complete.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
lemma ReadsAreCurrent(v: int, ops: seq<Op>, c: Client)
  requires Runs(Sys(v, {}, None, [None, None, None], [[], [], []], {}), ops)
  ensures var s := After(Sys(v, {}, None, [None, None, None], [[], [], []], {}), ops);
          Enabled(s, Read(c)) ==> Out(s, Read(c)) == Some(s.value)
// END SPEC
{
  var s0 := Sys(v, {}, None, [None, None, None], [[], [], []], {});
  InvRun(s0, ops);
  var s := After(s0, ops);
  if Enabled(s, Read(c)) {
    InvSafe(s, c);
  }
}

/* SKELETON · NoFifoIsStale
  1. The run, the race that FIFO prevents, on client 0, seven ops: a miss and its fill (a
     Reply carrying v is queued); a write of a DIFFERENT value (v + 1), which queues an Inval
     behind that Reply; newest-first delivery hands client 0 the Inval before the Reply; its
     Ack reaches the server; the write commits; only now does the old Reply arrive. Name it:
     var ops := [ … ];                                                              (M202 W2)
  2. Name the states: s0 the start state, then s1 … s7, each the NextNF step of the one
     before at ops[0] … ops[6].                                                     (M202 W2)
  3. Stepping stones from the end of the run back to its start: RunsNF at each suffix (s6
     with ops[6..], …, s0 with ops), then AfterNF at each suffix, equal to s7. Some turn out
     redundant; together they verify. If they run out of resource, write the first one as
     `assert {:split_here} …;`: it starts a new batch of proof work, with a resource limit of
     its own.                                                                       (M202 W2)
  4. The witness for Stale's own exists: assert what client 0 caches in s7.               R6
  Checkpoints. The empty body (the stub): one error, "a postcondition could not be proved on
  this return path" at the ensures. Steps 1–3 without step 4: the same error. Step 4 with
  only the RunsNF and AfterNF asserts at s0: two errors, "assertion might not hold" on both.
  Written-out states instead of the NextNF chain (s2 := Sys(v, {0}, …), with one assert
  NextNF(s1, ops[1]) == s2; per step): two errors, "assertion might not hold", at the Fill and
  Write steps; a stepping stone for client 0's queue before each step's equality fixes them
  (assert NextNF(s1, ops[1]).toC[0] == [Reply(v)];).
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
lemma NoFifoIsStale(v: int)
  ensures exists ops :: RunsNF(Sys(v, {}, None, [None, None, None], [[], [], []], {}), ops)
                     && Stale(AfterNF(Sys(v, {}, None, [None, None, None], [[], [], []], {}), ops))
// END SPEC
{
  var s0 := Sys(v, {}, None, [None, None, None], [[], [], []], {});
  var ops := [Miss(0), Fill(0), Write(v + 1), RecvInval(0), RecvAck(0), Commit, RecvReply(0)];
  var s1 := NextNF(s0, ops[0]);
  var s2 := NextNF(s1, ops[1]);
  var s3 := NextNF(s2, ops[2]);
  var s4 := NextNF(s3, ops[3]);
  var s5 := NextNF(s4, ops[4]);
  var s6 := NextNF(s5, ops[5]);
  var s7 := NextNF(s6, ops[6]);
  // WHY {:split_here}: only for speed: it starts a new batch of proof work, with a resource limit of
  // its own, once the seven states are computed.
  assert {:split_here} RunsNF(s6, ops[6..]);
  assert RunsNF(s5, ops[5..]);
  assert RunsNF(s4, ops[4..]);
  assert RunsNF(s3, ops[3..]);
  assert RunsNF(s2, ops[2..]);
  assert RunsNF(s1, ops[1..]);
  assert RunsNF(s0, ops);
  assert AfterNF(s6, ops[6..]) == s7;
  assert AfterNF(s5, ops[5..]) == s7;
  assert AfterNF(s4, ops[4..]) == s7;
  assert AfterNF(s3, ops[3..]) == s7;
  assert AfterNF(s2, ops[2..]) == s7;
  assert AfterNF(s1, ops[1..]) == s7;
  assert AfterNF(s0, ops) == s7;
  assert s7.cache[0] == Some(v);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Inv follows the failing step, as in the guide's PackOk (R4): InvSafe asks for the
    cached-value line; RecvReply turns a queued Reply into a cached copy, so say the same of
    Replies; Commit changes the value, so every copy and Reply must be on its way out by then,
    which is what the Invals and Acks promise. NoFifoIsStale is M202's W2 with a longer run and
    one more witness (R6).
H2. A copy or Reply is covered: its client is a holder, or an Inval is queued behind it. An
    Inval queued to c means the write is pending and c is waiting; Ack(c) means the same, with
    the Inval consumed. Commit needs waiting == {}, so then nothing is covered by an Inval, and
    (role 5) a pending write means no holders. The run: Miss(0), Fill(0), Write(v + 1),
    RecvInval(0), RecvAck(0), Commit, RecvReply(0).
H3. The lines the roles do not spell out:
          && (s.pend.Some? ==> s.holders == {})
          && (forall c: Client :: Inval in s.toC[c] ==> Inval !in s.toC[c][..|s.toC[c]| - 1])
          && (forall c: Client :: Ack(c) in s.toS ==> Inval !in s.toC[c])
          && (forall c: Client, x :: Reply(x) in s.toC[c] ==> c in s.holders || Inval in s.toC[c])
    InvRun: if ops != [] { InvStep(s, ops[0]); InvRun(Next(s, ops[0]), ops[1..]); }
    NoFifoIsStale: … assert AfterNF(s0, ops) == s7; assert s7.cache[0] == Some(v);
*/
