// H083 | Go-Back-N with 3-bit sequence numbers | 40-90 min | state machine, lossy FIFO channel, inductive invariant design, ghost constructor field, modular arithmetic, pairwise invariant, induction along a trace, milestones
// GOAL
//   Go-Back-N (GBN) over 3-bit sequence numbers. A sender streams the constant sequence input to a
//   receiver, which appends what it accepts to out. Packets are numbered 0, 1, 2, ... (unbounded),
//   but a number k travels as its wire number k % N with N = 8 (x % N is Euclidean: 0 <= x % N < N
//   even for negative x). Sender state: base (the oldest number not yet acknowledged), nxt (the
//   next number to send) and hi (one above the highest number ever sent), all nats. The window is
//   W = 7: only numbers below base + W are ever sent. A data message D(w, v, k) carries the wire
//   number w, the payload v and the true number k as a ghost field (it exists only for the proof:
//   no step reads it). An ack A(w, a) carries the number a the receiver expects next (a cumulative
//   ack) as a ghost field, and that number's wire number w. Channel model: LossyFifo. dc (data,
//   sender to receiver) and ac (acks, receiver to sender) are sequences; sending appends (c + [m]),
//   receiving takes the head c[0] and leaves c[1..], and DropAt(c, c', j) removes the element at
//   index j (so messages may be lost, but the channel never duplicates or reorders them; copies
//   come only from retransmission). Init: base = nxt = hi = 0, out and both channels empty, any
//   input. Steps. Send: when nxt < base + W and nxt < |input|, append D(nxt % N, input[nxt], nxt)
//   to dc and set hi := Max(hi, nxt + 1) and nxt := nxt + 1, both computed from the old nxt.
//   Timeout (always enabled): go back, nxt := base. RecvData: dequeue the head of dc; if its w is
//   |out| % N, append its payload to out; either way append A(|out| % N, |out|) to ac, for the new
//   out. RecvAck: dequeue the head of ac and decode it as a = base + (w - base) % N, the one number
//   in base .. base + 7 with wire number w; if a <= hi, then base := a and nxt := Max(nxt, a), else
//   ignore it. DropData(j), DropAck(j): lose one message. Next is one step of any kind. Safety:
//   out <= input (out is a prefix of input) and base <= |out| (every acknowledged packet was
//   delivered). IsTrace(t): t is a sequence of states that starts at Init and takes one Next step
//   at a time. Prove TraceSafe: every state of every trace is safe. TraceSafe carries
//   {:induction false}, which turns off Dafny's automatic induction, so the induction along the
//   trace is a call you write. Safety alone is not inductive, so the proof goes through an
//   invariant Inv that you design: a hole, outside the spec. The five lemmas after it are
//   MILESTONES over it.
//
// GUIDE
//   Entries R1–R6, W1–W2 (a queue with a moving floor, a 12-hour clock, a counter machine): one per
//   construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used. Each MILESTONE
//   has its own short plan.

// BEGIN SPEC
const N := 8
const W := 7

type Wire = x: int | 0 <= x < N

datatype DMsg = D(w: Wire, v: int, ghost k: nat)
datatype AMsg = A(w: Wire, ghost a: nat)

datatype State = State(
  input: seq<int>,
  base: nat,
  nxt: nat,
  hi: nat,
  out: seq<int>,
  dc: seq<DMsg>,
  ac: seq<AMsg>)

function Max(a: int, b: int): int { if a < b then b else a }

ghost predicate DropAt<T>(c: seq<T>, c': seq<T>, j: int)
{
  0 <= j < |c| && c' == c[..j] + c[j + 1..]
}

ghost predicate Init(s: State)
{
  s.base == 0 && s.nxt == 0 && s.hi == 0 && s.out == [] && s.dc == [] && s.ac == []
}

ghost predicate Send(s: State, s': State)
{
  && s.nxt < s.base + W
  && s.nxt < |s.input|
  && s' == s.(dc := s.dc + [D(s.nxt % N, s.input[s.nxt], s.nxt)],
              nxt := s.nxt + 1, hi := Max(s.hi, s.nxt + 1))
}

ghost predicate Timeout(s: State, s': State)
{
  s' == s.(nxt := s.base)
}

ghost predicate RecvData(s: State, s': State)
{
  && s.dc != []
  && var out' := if s.dc[0].w == |s.out| % N then s.out + [s.dc[0].v] else s.out;
     s' == s.(dc := s.dc[1..], out := out', ac := s.ac + [A(|out'| % N, |out'|)])
}

ghost predicate RecvAck(s: State, s': State)
{
  && s.ac != []
  && var a := s.base + (s.ac[0].w - s.base) % N;
     if a <= s.hi then s' == s.(ac := s.ac[1..], base := a, nxt := Max(s.nxt, a))
     else s' == s.(ac := s.ac[1..])
}

ghost predicate DropData(s: State, s': State, j: nat)
{
  DropAt(s.dc, s'.dc, j) && s' == s.(dc := s'.dc)
}

ghost predicate DropAck(s: State, s': State, j: nat)
{
  DropAt(s.ac, s'.ac, j) && s' == s.(ac := s'.ac)
}

ghost predicate Next(s: State, s': State)
{
  || Send(s, s')
  || Timeout(s, s')
  || RecvData(s, s')
  || RecvAck(s, s')
  || (exists j: nat :: DropData(s, s', j))
  || (exists j: nat :: DropAck(s, s', j))
}

ghost predicate Safety(s: State)
{
  s.out <= s.input && s.base <= |s.out|
}

ghost predicate IsTrace(t: seq<State>)
{
  |t| >= 1 && Init(t[0]) && forall k :: 0 <= k < |t| - 1 ==> Next(t[k], t[k + 1])
}
// END SPEC

// THE INVARIANT: a hole. Write its body; any Inv that makes the milestones and TraceSafe go
// through is fine. Its roles, one or more conjuncts each:
//   - Safety itself;
//   - the order of the sender's counters (base, nxt, hi, |input|);
//   - the sender's window;
//   - the receiver against the sender;
//   - every data message in dc (the per-data conjunct);
//   - the order of dc (how an earlier and a later message in dc compare);
//   - every ack in ac (the per-ack conjunct);
//   - the order of ac.
// Which facts each role needs, and which formula states each one, is the problem.
// Checkpoints: see the SKELETON below.
ghost predicate Inv(s: State)
{
  && Safety(s)
  && s.base <= s.nxt <= s.hi <= |s.input|
  && |s.out| <= s.hi <= s.base + W
  && (forall i :: 0 <= i < |s.dc| ==> DataOk(s, s.dc[i]))
  // WHY: the FIFO order. After the head (number |out|) is accepted, this keeps every later
  // message within W of the new |out|; without it an old copy could match the next wire number.
  && (forall i, j :: 0 <= i < j < |s.dc| ==> s.dc[i].k < s.dc[j].k + W)
  && (forall i :: 0 <= i < |s.ac| ==> AckOk(s, s.ac[i]))
  // WHY: base becomes the head ack's number, so every later ack must be at least that.
  && (forall i, j :: 0 <= i < j < |s.ac| ==> s.ac[i].a <= s.ac[j].a)
}

// A data message: already sent, its wire number and payload are those of its ghost number, and
// the receiver is at most W past it (the window's lower end).
ghost predicate DataOk(s: State, m: DMsg)
{
  && m.k < s.hi
  && m.k < |s.input|
  && m.w == m.k % N
  && m.v == s.input[m.k]
  && |s.out| <= m.k + W
}

// An ack: its wire number is its ghost number's, which lies between base and |out|.
ghost predicate AckOk(s: State, m: AMsg)
{
  m.w == m.a % N && s.base <= m.a <= |s.out|
}

// MILESTONE (optional: change or delete)
// The start state satisfies Inv.
lemma InvInit(s: State)
  requires Init(s)
  ensures Inv(s)
{
}

// MILESTONE (optional: change or delete)
// The wire match is the true match: a data message the receiver accepts carries the number it
// expects. No step lemma needs to call it (the verifier redoes this arithmetic inside the RecvData
// step), but it checks that Inv bounds the head's ghost number on both sides of |out|. Once Inv
// does (R3), the body is empty.
lemma AcceptIsNext(s: State)
  requires Inv(s) && s.dc != [] && s.dc[0].w == |s.out| % N
  ensures s.dc[0].k == |s.out|
{
}

// MILESTONE (optional: change or delete)
// Ack decoding is right: the head ack decodes to the number it was sent for. The same kind of
// check for the RecvAck step: once Inv bounds the ack's ghost number from base up (R4), the body
// is empty.
lemma AckIsTrue(s: State)
  requires Inv(s) && s.ac != []
  ensures s.base + (s.ac[0].w - s.base) % N == s.ac[0].a
{
}

// One lemma per step. Once Inv is right, every body is empty.
lemma SendStep(s: State, s': State)
  requires Inv(s) && Send(s, s')
  ensures Inv(s')
{
}

lemma TimeoutStep(s: State, s': State)
  requires Inv(s) && Timeout(s, s')
  ensures Inv(s')
{
}

lemma RecvDataStep(s: State, s': State)
  requires Inv(s) && RecvData(s, s')
  ensures Inv(s')
{
}

lemma RecvAckStep(s: State, s': State)
  requires Inv(s) && RecvAck(s, s')
  ensures Inv(s')
{
}

lemma DropDataStep(s: State, s': State, j: nat)
  requires Inv(s) && DropData(s, s', j)
  ensures Inv(s')
{
}

lemma DropAckStep(s: State, s': State, j: nat)
  requires Inv(s) && DropAck(s, s', j)
  ensures Inv(s')
{
}

// MILESTONE (optional: change or delete)
// One step keeps Inv. Split Next into its six steps, with one lemma per step (SKELETON step 5).
lemma InvNext(s: State, s': State)
  requires Inv(s) && Next(s, s')
  ensures Inv(s')
{
  // WHY: the six steps in one proof run out of resource; one small lemma per step does not.
  if Send(s, s') {
    SendStep(s, s');
  } else if Timeout(s, s') {
    TimeoutStep(s, s');
  } else if RecvData(s, s') {
    RecvDataStep(s, s');
  } else if RecvAck(s, s') {
    RecvAckStep(s, s');
  } else if exists j: nat :: DropData(s, s', j) {
    var j: nat :| DropData(s, s', j);
    DropDataStep(s, s', j);
  } else {
    var j: nat :| DropAck(s, s', j);
    DropAckStep(s, s', j);
  }
}

// MILESTONE (optional: change or delete)
// Inv gives Safety.
lemma InvSafe(s: State)
  requires Inv(s)
  ensures Safety(s)
{
}

// Inv at every index of a trace, by induction on k (E108's InvAt).
lemma InvAt(t: seq<State>, k: int)
  requires IsTrace(t) && 0 <= k < |t|
  ensures Inv(t[k])
{
  if k == 0 {
    InvInit(t[0]);
  } else {
    InvAt(t, k - 1);
    InvNext(t[k - 1], t[k]);
  }
}

/* SKELETON · TraceSafe
  Safety talks about out and base only, and one RecvData step can break it from a safe state (a
  message in dc that Safety says nothing about can carry any payload). So prove an invariant of
  every reachable state, its obligations, and carry it along the trace. The milestones above are
  that plan: prove them first, or your own versions of them.
  1. Inv, with the roles in its comment. Write each per-message fact by index,
     forall i :: 0 <= i < |c| ==> P(c[i]), not by membership (m in c ==> P(m)): only the index
     form survives c + [m], c[1..] and DropAt.                                                R1
     Every wire-number check is a question "which of the numbers that could be here has this
     wire number?", with one answer only inside a window of fewer than N numbers. Inv's job is
     to keep every message's ghost number inside such a window, bounded on both sides by
     quantities the steps keep up to date. A lower bound that moves up when a head is taken is
     what the two order roles are for.                                                     R2, W1
  2. InvInit: once Inv is right there is nothing to write.
  3. AcceptIsNext: the RecvData step's arithmetic on its own. Nothing to write once Inv has the
     window: two numbers fewer than N apart with the same wire number are equal. Prove it before
     the step lemmas: when it fails, Inv lacks a window bound, and it says so more directly
     than a step lemma does.                                                                  R3
  4. AckIsTrue: the same for RecvAck, with base at the bottom of the window and fewer than N
     numbers above it. A general modulus m in place of N runs out of resource: keep N.     R4, R5
  5. InvNext. An empty body runs out of resource. Split Next into its six steps (M127's R3: one
     `if` per step, `var j: nat :|` for the two drops) and write one lemma per step, with
     requires Inv(s) and that step, ensures Inv(s'), called in its branch. Once Inv is right
     every step lemma's body is empty. A split whose branches call nothing still runs out of
     resource: the six branches together are too much for one proof.
  6. InvSafe: once Inv is right there is nothing to write.
  7. Your own InvAt(t, k): Inv at index k of a trace, by induction on k, as in E108.          R6
     Then TraceSafe is one forall statement with an ensures, calling InvAt and InvSafe.       W2
  Checkpoints (each one change to a working proof). Every error below is "a postcondition could
  not be proved on this return path" unless it says otherwise; "the RecvData step" means your
  lemma for that step, and the related location named is the part of Inv (or Safety) it reports.
  - The stub as given (Inv still `true`, empty bodies): five errors, at AcceptIsNext, AckIsTrue,
    InvSafe twice (the two halves of Safety) and TraceSafe. InvInit and InvNext already verify,
    because any lemma about `true` does: they are not done until Inv is.
  - Inv := Safety alone: four errors, at AcceptIsNext, AckIsTrue, the RecvData step
    (out <= input) and the RecvAck step (base <= |out|).
  - One role missing from a working Inv (named as in Inv's comment):
      the order of dc: one error, the RecvData step, at the per-data conjunct;
      the per-data conjunct (all of it): AcceptIsNext, the Send step at the order of dc, and the
      RecvData step twice (out <= input; the receiver-against-sender conjunct);
      the sender's window: five errors, AcceptIsNext, AckIsTrue, the Send step twice (per-data,
      and the order of dc) and the RecvData step (out <= input);
      the receiver against the sender: AckIsTrue, and the Send step at the per-data conjunct;
      the order of the sender's counters: the Send step twice (per-data, and the order of dc);
      the order of ac: one error, the RecvAck step, at the per-ack conjunct;
      the per-ack conjunct (all of it): AckIsTrue, the RecvData step at the order of ac, and the
      RecvAck step (base <= |out|).
    With one fact missing inside a per-message conjunct, the errors are at the decoding
    milestone that needs it and at the step lemmas that use it, each with the conjunct that
    step can no longer re-establish as its related location.
  - The order of dc written as plain sortedness, the way R2's queue is: one error, the Send step,
    at the order of dc (after a Timeout, Send appends a number below some already in dc).
  - The per-data facts by membership (m in s.dc ==> …) instead of by index: six errors, at
    AcceptIsNext, the Send step, the RecvData step three times and the DropData step.
  - W := 7 changed to 8 (in a copy: it is in the spec): AcceptIsNext, AckIsTrue and the RecvData
    step three times. A window as big as the number space breaks both decodings.
  - InvNext with an empty body, or split with no lemma calls in its branches: "Verification out
    of resource (InvNext)". (Leaving out any single call still verifies: one branch on its own
    is small. All six together are what is too much.)
  - Your InvAt without its recursive call: "a precondition for this call could not be proved" at
    the InvNext call, several times (up to five), each with a related location in Inv.
  - TraceSafe empty: one error. Its forall statement with an empty body: two errors "possible
    violation of postcondition of forall statement", at the two halves of Safety.
*/

// BEGIN SPEC
lemma {:induction false} TraceSafe(t: seq<State>)
  requires IsTrace(t)
  ensures forall k :: 0 <= k < |t| ==> Safety(t[k])
// END SPEC
{
  forall k | 0 <= k < |t| ensures Safety(t[k]) {
    InvAt(t, k);
    InvSafe(t[k]);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. A wire-number check asks "which number that could be here has this wire number?". It has one
    answer only when those numbers lie in a window of fewer than N = 8 (R3, R4). So Inv keeps
    every message's ghost number in such a window. For acks: base <= a <= |out| <= hi, and hi is
    at most base + W. For data around |out|: from above through hi; from below through the FIFO
    order, since after the head (number |out|) is delivered the order bounds every message behind
    it (R2, W1). dc is not sorted, so its order fact is weaker than R2's: choose it to be exactly
    what a message behind the head needs to meet the per-data lower bound for the new |out|. The
    same kind of order on ac keeps every later ack above the new base.
H2. Inv: Safety; base <= nxt <= hi <= |input|; |out| <= hi <= base + W; for every index i of dc
    (R1): its k is below hi and |input|, its w is k % N, its v is input[k], and |out| <= k + W;
    for every pair i < j in dc: dc[i].k < dc[j].k + W; for every index i of ac: w == a % N and
    base <= a <= |out|; for every pair i < j in ac: ac[i].a <= ac[j].a. Then InvInit,
    AcceptIsNext, AckIsTrue and InvSafe are empty. InvNext: M127's split, one empty lemma per
    step. TraceSafe: InvAt (E108, R6) in a forall statement (W2).
H3. ghost predicate DataOk(s: State, m: DMsg) {
      && m.k < s.hi && m.k < |s.input| && m.w == m.k % N && m.v == s.input[m.k]
      && |s.out| <= m.k + W }
    In Inv:  && (forall i :: 0 <= i < |s.dc| ==> DataOk(s, s.dc[i]))
             && (forall i, j :: 0 <= i < j < |s.dc| ==> s.dc[i].k < s.dc[j].k + W)
             && (forall i, j :: 0 <= i < j < |s.ac| ==> s.ac[i].a <= s.ac[j].a)
    InvNext: if Send(s, s') { SendStep(s, s'); } else if … else if exists j: nat :: DropData(s,
    s', j) { var j: nat :| DropData(s, s', j); DropDataStep(s, s', j); } else { var j: nat :|
    DropAck(s, s', j); DropAckStep(s, s', j); }
    TraceSafe: forall k | 0 <= k < |t| ensures Safety(t[k]) { InvAt(t, k); InvSafe(t[k]); }
*/
