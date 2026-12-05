// H084 | Selective repeat: in-order delivery and a bounded buffer | 60-100 min | state machine, set network, map, recursive function, inductive invariant, induction on a function, set cardinality, binding if, trace induction, forall statement, milestones
// GOAL
//   Selective repeat (SR) is a reliable-delivery protocol: the receiver keeps packets that arrive
//   out of order in a buffer, and acknowledges each packet number separately. Here the window is
//   W = 4 and packet numbers are unbounded naturals (no wrap-around). The application stream is
//   input (a constant field of the state): packet k carries the payload input[k], for
//   k < |input|. Messages are Data(sn, v) (packet number sn with payload v) and Ack(sn).
//   Channel model: SetNetwork. net is the set of every message ever sent; sending adds to it,
//   receiving needs m in net and never removes it (so messages may be lost, duplicated, reordered
//   or delayed).
//   Sender: sb is its window base, acked the set of numbers it has seen acknowledged.
//   Receiver: Rcv(rb, buf, out). rb is the next number it expects, out what it has delivered to
//   the application (in order), and buf (a map from packet number to payload) the packets it
//   holds out of order. The receive window is rb, ..., rb + W - 1. DeliverRun(r) delivers the
//   contiguous run of buffered packets from rb: while rb is in buf, append buf[rb] to out, remove
//   rb from buf, add 1 to rb.
//   Init: sb = 0, acked = {}, the receiver Rcv(0, map[], []), net = {}; input is any sequence.
//   Actions (Next is one of them):
//     SendData(k)  send Data(k, input[k]) for a k in the send window sb, ..., sb + W - 1 that is
//                  below |input| and not acked (sending again is a retransmission).
//     RecvData(m)  take a Data m in net with m.sn < rb + W. If m.sn >= rb, buffer it and run
//                  DeliverRun; below rb it is a duplicate and changes nothing. Either way send
//                  Ack(m.sn).
//     RecvAck(m)   take an Ack m in net and add m.sn to acked.
//     Slide        if sb is acked, move the send window up by one (sb := sb + 1).
//   Safety: out is a prefix of input (out <= input: what is delivered is the stream, in order),
//   the buffer holds at most W packets (|buf.Keys| <= W), and sb <= rb (the sender never slides
//   past what the receiver has delivered). IsTrace(t): t is a run from Init. Prove TraceSafe:
//   every state of every run is Safe. You write the inductive invariant Inv (a hole); the
//   MILESTONEs are optional lemmas over it. TraceSafe carries {:induction false}, so Dafny tries
//   no induction of its own: the induction over the trace is yours.
//
// GUIDE
//   Entries R1–R7, W1–W2: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each declaration with a hole below has a SKELETON: the order in which those entries are
//   used. Each MILESTONE has its own short SKELETON.

// BEGIN SPEC
const W := 4

datatype Msg = Data(sn: nat, v: int) | Ack(sn: nat)

datatype Rcv = Rcv(rb: nat, buf: map<nat, int>, out: seq<int>)

datatype State = State(input: seq<int>, sb: nat, acked: set<nat>, rcv: Rcv, net: set<Msg>)

// Deliver the contiguous run of buffered packets starting at rb.
function DeliverRun(r: Rcv): Rcv
  decreases |r.buf.Keys|
{
  if r.rb in r.buf then DeliverRun(Rcv(r.rb + 1, r.buf - {r.rb}, r.out + [r.buf[r.rb]]))
  else r
}

ghost predicate Init(s: State)
{
  s.sb == 0 && s.acked == {} && s.rcv == Rcv(0, map[], []) && s.net == {}
}

ghost predicate SendData(s: State, s': State, k: nat)
{
  && s.sb <= k < s.sb + W
  && k < |s.input|
  && k !in s.acked
  && s' == s.(net := s.net + {Data(k, s.input[k])})
}

ghost predicate RecvData(s: State, s': State, m: Msg)
{
  && m in s.net
  && m.Data?
  && m.sn < s.rcv.rb + W
  && s' == s.(rcv := if s.rcv.rb <= m.sn then DeliverRun(s.rcv.(buf := s.rcv.buf[m.sn := m.v]))
                     else s.rcv,
              net := s.net + {Ack(m.sn)})
}

ghost predicate RecvAck(s: State, s': State, m: Msg)
{
  && m in s.net
  && m.Ack?
  && s' == s.(acked := s.acked + {m.sn})
}

ghost predicate Slide(s: State, s': State)
{
  && s.sb in s.acked
  && s' == s.(sb := s.sb + 1)
}

ghost predicate Next(s: State, s': State)
{
  || (exists k: nat :: SendData(s, s', k))
  || (exists m: Msg :: RecvData(s, s', m))
  || (exists m: Msg :: RecvAck(s, s', m))
  || Slide(s, s')
}

ghost predicate Safety(s: State)
{
  && s.rcv.out <= s.input
  && |s.rcv.buf.Keys| <= W
  && s.sb <= s.rcv.rb
}

ghost predicate IsTrace(t: seq<State>)
{
  |t| >= 1 && Init(t[0]) && forall k :: 0 <= k < |t| - 1 ==> Next(t[k], t[k + 1])
}
// END SPEC

/* SKELETON · Inv
  Yours to write: a predicate that holds at Init, is kept by every action, and gives Safety.
  Write one conjunct per line, each starting with &&: an error's related location then names
  one line. Roles:
  1. What the receiver has delivered: how far rb can be, and what out is, in terms of input.
     out <= input alone is not kept: a delivery appends buf[rb], so you must know which
     payload that is. Put the bound on rb first: a later conjunct that slices input needs it.
  2. What the buffer holds: where its numbers lie (the receive window), that they are real
     packets with their true payloads, and what DeliverRun guarantees about rb.         R1
  3. What a Data message in flight carries.
  4. What an Ack tells the sender, whether it is still in flight or already in acked. Slide
     must keep sb <= rb: which fact about the receiver does an acked sb give you?
  5. sb <= rb itself (a Safety part that no other conjunct implies).
  Init ==> Inv needs no step: TraceInv's base case shows it. To find a missing conjunct, read
  the errors: "this proposition could not be proved" names the conjunct an action broke.
  Checkpoints (the solution with one conjunct deleted). Without role 2's fact about rb: one
  error in InvNext, "a postcondition could not be proved on this return path" at its binding
  if, related location the role-5 conjunct. Without role 4's conjunct for Acks in flight:
  the same error, related location role 4's conjunct for acked. Without role 4's conjunct
  for acked: the same error, related location the role-5 conjunct. Without role 3, or
  without the payload part of role 2: one error, "a precondition for this call could not be
  proved" at the DeliverRunOk call, related location the milestone's second requires.
  Without the window part of role 2: that error, and the same message at the SubCard call
  in InvSafe (related location requires a <= b). Inv = true with the solution's bodies: six
  errors, four "a precondition for this call could not be proved" (three at the
  DeliverRunOk call, one at the SubCard call) and two postcondition errors in InvSafe
  (out <= input and sb <= rb).
*/
ghost predicate Inv(s: State)
{
  && s.rcv.rb <= |s.input|
  && s.rcv.out == s.input[..s.rcv.rb]
  && s.rcv.rb !in s.rcv.buf
  && (forall k :: k in s.rcv.buf ==> s.rcv.rb <= k < s.rcv.rb + W)
  && (forall k :: k in s.rcv.buf ==> k < |s.input| && s.rcv.buf[k] == s.input[k])
  && (forall m :: m in s.net && m.Data? ==> m.sn < |s.input| && m.v == s.input[m.sn])
  // WHY: an Ack(k) means the receiver had k: delivered (k < rb) or buffered. This is what
  // stops Slide from passing rb, together with rb !in buf.
  && (forall m :: m in s.net && m.Ack? ==> m.sn < s.rcv.rb || m.sn in s.rcv.buf)
  && (forall k :: k in s.acked ==> k < s.rcv.rb || k in s.rcv.buf)
  && s.sb <= s.rcv.rb
}

// MILESTONE (optional: change or delete)
// What DeliverRun does to a receiver whose buffer holds true payloads.
/* SKELETON · DeliverRunOk (milestone)
  1. Induction that follows DeliverRun: when rb is in buf, call the lemma on the receiver
     DeliverRun calls itself on. Dafny unfolds DeliverRun(r) one level by itself.        R2
  2. That call does not make (r, input) smaller: give the lemma DeliverRun's own measure.  R3
  3. The statement below covers out and the buffer. InvNext needs one more fact about the
     run: which numbers the receiver "has" (delivered or buffered), before and after. Add it
     as a second ensures when InvNext's errors point at your Ack conjuncts.              R1
  Checkpoints. An empty body (the stub): five errors, "a postcondition could not be proved on
  this return path" at the opening brace, related locations both comparisons of
  r.rb <= r'.rb <= |input|, r'.out == input[..r'.rb], r'.rb !in r'.buf and the buffer
  clause. Without the recursive call (the rest as in the solution): five errors with the
  same message at `if r.rb in r.buf {`, related locations r'.rb <= |input|, r'.out ==
  input[..r'.rb], r'.rb !in r'.buf, the buffer clause and step 3's ensures (r.rb <= r'.rb
  is no longer among them). Without step 2: "cannot prove termination; try supplying a
  decreases clause" at the recursive call.
  Without step 3 (the rest as in the solution): two errors in InvNext, "a postcondition
  could not be proved on this return path" at `if s.rcv.rb <= m.sn {`, related locations
  role 4's two conjuncts (Acks in flight, acked).
*/
lemma {:induction false} DeliverRunOk(r: Rcv, input: seq<int>)
  requires r.rb <= |input| && r.out == input[..r.rb]
  requires forall k :: k in r.buf ==> r.rb <= k < |input| && r.buf[k] == input[k]
  ensures var r' := DeliverRun(r);
    && r.rb <= r'.rb <= |input|
    && r'.out == input[..r'.rb]
    && r'.rb !in r'.buf
    && (forall k :: k in r'.buf ==> k in r.buf && r'.rb < k && r'.buf[k] == r.buf[k])
  ensures var r' := DeliverRun(r);
    forall k :: k < r.rb || k in r.buf ==> k < r'.rb || k in r'.buf
  // WHY: the call passes Rcv(rb + 1, ...), which is not smaller than r; the buffer is.
  decreases |r.buf.Keys|
{
  if r.rb in r.buf {
    DeliverRunOk(Rcv(r.rb + 1, r.buf - {r.rb}, r.out + [r.buf[r.rb]]), input);
  }
}

// MILESTONE (optional: change or delete)
// Every action keeps Inv.
/* SKELETON · InvNext (milestone)
  1. Only RecvData needs a step. Next hides its message in an exists: name it with a binding
     if, and inside it (when the packet is buffered) call DeliverRunOk on the receiver that
     DeliverRun is applied to. The other actions need nothing.                           R4
  Checkpoint. An empty body (with a right Inv): five errors, "a postcondition could not be
  proved on this return path" at the opening brace, related locations the conjuncts of Inv
  that RecvData changes (Dafny reports at most five per lemma).
*/
lemma InvNext(s: State, s': State)
  requires Inv(s) && Next(s, s')
  ensures Inv(s')
{
  if m: Msg :| RecvData(s, s', m) {
    if s.rcv.rb <= m.sn {
      DeliverRunOk(s.rcv.(buf := s.rcv.buf[m.sn := m.v]), s.input);
    }
  }
}

// MILESTONE (optional: change or delete)
// A subset is no bigger than the set it is in.
/* SKELETON · SubCard (milestone)
  1. Dafny does not prove this alone. Induction on a: pick an element of a nonempty a, and
     call the lemma on smaller sets. Which sets keep the requires?                       R5
  Checkpoints. An empty body (the stub): one error, "a postcondition could not be proved on
  this return path", related location the ensures. Without the recursive call, or with a
  call that removes the element from a only: the same error at the if.
*/
lemma {:induction false} SubCard(a: set<nat>, b: set<nat>)
  requires a <= b
  ensures |a| <= |b|
{
  if a != {} {
    var x :| x in a;
    SubCard(a - {x}, b - {x});
  }
}

// MILESTONE (optional: change or delete)
// Inv gives Safety.
/* SKELETON · InvSafe (milestone)
  1. The prefix and sb <= rb parts follow from Inv with no step. For the buffer bound: W is a
     constant, so the receive window is a set literal of 4 numbers; Dafny knows its size and,
     from your window conjunct, that buf.Keys is inside it. SubCard does the rest.       W1
  Checkpoint. An empty body (with a right Inv): one error, "a postcondition could not be
  proved on this return path", related location |s.rcv.buf.Keys| <= W.
*/
lemma InvSafe(s: State)
  requires Inv(s)
  ensures Safety(s)
{
  var lo := s.rcv.rb;
  SubCard(s.rcv.buf.Keys, {lo, lo + 1, lo + 2, lo + 3});
}

// MILESTONE (optional: change or delete)
// Inv holds at every state of a run.
/* SKELETON · TraceInv (milestone)
  1. Induction on k: t[0] satisfies Init, which gives Inv with no step. For k > 0, the
     recursive call at k - 1, then InvNext across t[k - 1] to t[k].                 R6, W2
  Checkpoints (with a right Inv). An empty body: five errors, "a postcondition could not be
  proved on this return path" at the opening brace, related locations conjuncts of Inv.
  Without the recursive call: five errors, "a precondition for this call could not be
  proved" at the InvNext call. Without the InvNext call: five postcondition errors at
  `if k > 0 {`.
*/
lemma {:induction false} TraceInv(t: seq<State>, k: nat)
  requires IsTrace(t) && k < |t|
  ensures Inv(t[k])
{
  if k > 0 {
    TraceInv(t, k - 1);
    InvNext(t[k - 1], t[k]);
  }
}

/* SKELETON · TraceSafe
  1. A forall statement over the indices of t: at each k, Inv from TraceInv, then Safety
     from InvSafe. With two calls in the body, give the forall statement an ensures clause
     (Traps).                                                                             R7
  Checkpoints. An empty body (the stub): one error, "a postcondition could not be proved on
  this return path", related location the ensures. The forall statement with an empty body:
  three errors, "possible violation of postcondition of forall statement" at its ensures,
  related locations the three parts of Safety. Without the forall's ensures clause: two
  warnings at the forall ("the conclusion of the body of this forall statement will not be
  known outside the forall statement" and "Could not find a trigger"), which the checker
  rejects, and the stub's error. Without the TraceInv call: five errors, "a precondition for
  this call could not be proved" at the InvSafe call. Try your own body on a copy with
  tools/check-file <copy>.
*/

// BEGIN SPEC
lemma {:induction false} TraceSafe(t: seq<State>)
  requires IsTrace(t)
  ensures forall k :: 0 <= k < |t| ==> Safety(t[k])
// END SPEC
{
  forall k | 0 <= k < |t|
    ensures Safety(t[k])
  {
    TraceInv(t, k);
    InvSafe(t[k]);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The milestones are the plan: Inv (five roles), DeliverRunOk by induction along
    DeliverRun (R2, R3), InvNext with one binding if (R4), SubCard by picking an element
    (R5), InvSafe with a set literal (W1), TraceInv by induction on k (R6) and a forall (R7).
H2. Inv in words: rb <= |input| and out == input[..rb]; rb is not in buf; every buffered
    number is in [rb, rb + W), below |input|, and holds input at that number; every Data in
    net carries input at its number; every Ack in net, and every number in acked, is below rb
    or in buf; sb <= rb. DeliverRunOk's extra ensures: a number below the old rb or in the old
    buf is below the new rb or in the new buf.
H3. Inv conjuncts:
      (forall m :: m in s.net && m.Ack? ==> m.sn < s.rcv.rb || m.sn in s.rcv.buf)
      (forall k :: k in s.acked ==> k < s.rcv.rb || k in s.rcv.buf)
    DeliverRunOk: decreases |r.buf.Keys|, and
      if r.rb in r.buf { DeliverRunOk(Rcv(r.rb + 1, r.buf - {r.rb}, r.out + [r.buf[r.rb]]), input); }
    InvNext:  if m: Msg :| RecvData(s, s', m) { if s.rcv.rb <= m.sn { DeliverRunOk(…); } }
    InvSafe:  SubCard(s.rcv.buf.Keys, {lo, lo + 1, lo + 2, lo + 3}) with lo := s.rcv.rb.
*/
