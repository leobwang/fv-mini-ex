// H124 | RC transport with 24-bit PSNs over a lossy fabric | 60-90 min | state machine, step labels, ghost true counters refined by 24-bit registers, two multiset channels, window arguments for % by a literal, arithmetic helper lemma, inductive invariant design, one lemma per step, induction along a trace, milestones, rdma, InfiniBand RC, 24-bit PSN wrap-around
// GOAL
//   One InfiniBand RC (reliable connected) queue pair (QP) streams SEND messages from a
//   requester to a responder over a fabric that loses, duplicates and reorders packets, with
//   24-bit PSNs (packet sequence numbers). IB subset: RC only; QP states RESET, INIT, RTR, RTS,
//   ERR (the send-queue-drain states SQD/SQE omitted), changed by the ModifyQP verb along
//   RESET->INIT, INIT->INIT, INIT->RTR, RTR->RTS, RTS->RTS, any->RESET, any->ERR; PostSend is
//   legal in RTS, PostRecv in INIT/RTR/RTS. Both QPs stay in RTS here, so QP state is not
//   modeled; nor are posts in ERR being flushed, memory windows, zero-length requests, opcodes
//   other than SEND, NAKs (a packet ahead of the expected PSN is dropped silently) and timers (a
//   retransmission may happen at any time). Message k (k = 0, 1, 2, ...) has the true PSN k, an
//   unbounded count, but travels as k % PSN_MOD with PSN_MOD = 2^24 (x % PSN_MOD is Euclidean:
//   in [0, PSN_MOD) even for negative x); Psn is that range. State: sent (the messages the
//   application posted, in order); the requester's 24-bit registers una24 (oldest unacknowledged
//   PSN) and nxt24 (next new PSN), with their true values una and nxt as ghost fields; the
//   responder's 24-bit ePSN (expected PSN) e24, its true value E (ghost), and delivered (the
//   payloads it accepted, in order). Packets are DataPkt(psn24, payload, ghost t) and
//   AckPkt(psn24, ghost t), t being the true PSN (for an ACK: every PSN up to t was delivered).
//   Ghost fields exist only for the proof: Respond and AckIn, the two receiving steps, read only
//   24-bit fields and payloads. Channel model (a): data and acks are multisets of packets in
//   flight (ghost, because their packets have a ghost field); DropData/DropAck remove one copy
//   (loss, including a corrupted packet the receiver discards), DupData/DupAck add one, and any
//   packet in flight may arrive next (reordering). Init: every counter and register 0, delivered
//   and both channels empty, any sent. Steps (Step, NextStep): Transmit sends message nxt with
//   PSN nxt24, when nxt < |sent|, nxt - una < WINDOW = 2^22 and FabricLifetime(s). Retransmit(t)
//   resends message t, for una <= t < nxt, with PSN (una24 + (t - una)) % PSN_MOD. Deliver(p):
//   Respond classifies p.psn24 against e24 with Classify24 (E130's: Expected if equal, Duplicate
//   if it is one of the PSN_HALF = 2^23 PSNs just before e24, Ahead otherwise; ClassifyInt is the
//   same comparison on true PSNs). Expected appends the payload, advances e24 and E, and ACKs PSN
//   e24 (the new ePSN - 1); Duplicate re-ACKs PSN (e24 - 1) % PSN_MOD and changes nothing else;
//   Ahead is dropped. AckArrive(a): ACKs are cumulative; with d = (a.psn24 - una24) % PSN_MOD, if
//   d < (nxt24 - una24) % PSN_MOD the ACK covers d + 1 more messages (una += d + 1, una24 :=
//   (a.psn24 + 1) % PSN_MOD); otherwise it is stale and ignored. FabricLifetime is the fabric
//   assumption that makes 24 bits enough: no packet stays in flight while LIFETIME = 2^22 newer
//   PSNs are sent (every DataPkt in flight has t > nxt - LIFETIME, every AckPkt t >= nxt -
//   LIFETIME). Real IB gets it from a bounded packet lifetime; no endpoint could compute it. The
//   send steps read the true counters for readability (a real requester computes the same from
//   its registers). Contrast with H083 (Go-Back-N, 3-bit numbers): there a FIFO channel made
//   wrap-around safe; here the fabric reorders, and bounded lifetime plus Classify24's half-space
//   rule make it safe. Safe(s): E <= |sent|, delivered == sent[..E] (in order, each message
//   exactly once), una <= E (every acknowledged message was delivered) and e24 == E % PSN_MOD.
//   IsTrace(t): t starts at Init and takes one Next step at a time. Prove TraceSafe: every state
//   of every trace is Safe. TraceSafe carries {:induction false}, which turns off Dafny's
//   automatic induction, so the induction along the trace is a lemma you write. Safe is not
//   inductive: you design an invariant Inv (a hole, outside the spec); the five lemmas after it
//   are MILESTONES over it. Init, Next and the predicates built on them are ghost.
//
// GUIDE
//   Entries R1–R5, W1–W2 (a jar of deli tickets, a 2-digit ticket board, a counter machine): one
//   per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used. Each MILESTONE
//   has its own short plan.

// BEGIN SPEC
// InfiniBand RC, 24-bit PSNs.
const PSN_MOD: int := 0x100_0000    // 2^24: how many PSN values there are
const PSN_HALF: int := 0x80_0000    // 2^23 = PSN_MOD / 2
const WINDOW: int := 0x40_0000      // 2^22: at most this many messages sent and not acknowledged
const LIFETIME: int := 0x40_0000    // 2^22: the fabric's packet lifetime, counted in new PSNs

type Psn = x: int | 0 <= x < PSN_MOD

datatype Kind = Expected | Duplicate | Ahead

// The responder's PSN check: p against the ePSN e, both 24-bit.
function Classify24(p: int, e: int): Kind
  requires 0 <= p < PSN_MOD && 0 <= e < PSN_MOD
{
  if p == e then Expected else if (e - p) % PSN_MOD <= PSN_HALF then Duplicate else Ahead
}

// The same classification on true (unwrapped) PSNs.
ghost function ClassifyInt(t: int, e: int): Kind
{
  if t == e then Expected else if t < e then Duplicate else Ahead
}

datatype DataPkt = DataPkt(psn24: Psn, payload: int, ghost t: nat)
datatype AckPkt = AckPkt(psn24: Psn, ghost t: int)

datatype State = State(
  sent: seq<int>,
  una24: Psn, nxt24: Psn, ghost una: nat, ghost nxt: nat,
  e24: Psn, ghost E: nat, delivered: seq<int>,
  ghost data: multiset<DataPkt>, ghost acks: multiset<AckPkt>)

datatype Step = Transmit | Retransmit(t: nat) | Deliver(p: DataPkt) | AckArrive(a: AckPkt)
              | DropData(p: DataPkt) | DupData(p: DataPkt) | DropAck(a: AckPkt) | DupAck(a: AckPkt)

ghost predicate Init(s: State)
{
  && s.una24 == 0 && s.nxt24 == 0 && s.una == 0 && s.nxt == 0
  && s.e24 == 0 && s.E == 0 && s.delivered == []
  && s.data == multiset{} && s.acks == multiset{}
}

// The fabric assumption: no packet is still in flight once LIFETIME newer PSNs have been sent.
ghost predicate FabricLifetime(s: State)
{
  && (forall p :: p in s.data ==> p.t > s.nxt - LIFETIME)
  && (forall a :: a in s.acks ==> a.t >= s.nxt - LIFETIME)
}

// The responder receives p. It reads only p.psn24, p.payload and its own 24-bit e24.
ghost predicate Respond(s: State, s': State, p: DataPkt)
{
  var data' := s.data - multiset{p};
  match Classify24(p.psn24, s.e24)
  case Expected =>
    s' == s.(data := data', delivered := s.delivered + [p.payload],
             e24 := (s.e24 + 1) % PSN_MOD, E := s.E + 1,
             acks := s.acks + multiset{AckPkt(s.e24, s.E)})
  case Duplicate =>
    s' == s.(data := data', acks := s.acks + multiset{AckPkt((s.e24 - 1) % PSN_MOD, s.E - 1)})
  case Ahead =>
    s' == s.(data := data')
}

// The requester receives a. It reads only a.psn24 and its own 24-bit registers.
ghost predicate AckIn(s: State, s': State, a: AckPkt)
{
  var d := (a.psn24 - s.una24) % PSN_MOD;
  var acks' := s.acks - multiset{a};
  if d < (s.nxt24 - s.una24) % PSN_MOD then
    s' == s.(acks := acks', una := s.una + d + 1, una24 := (a.psn24 + 1) % PSN_MOD)
  else
    s' == s.(acks := acks')
}

ghost predicate NextStep(s: State, s': State, st: Step)
{
  match st
  case Transmit =>
    && s.nxt < |s.sent| && s.nxt - s.una < WINDOW && FabricLifetime(s)
    && s' == s.(data := s.data + multiset{DataPkt(s.nxt24, s.sent[s.nxt], s.nxt)},
                nxt := s.nxt + 1, nxt24 := (s.nxt24 + 1) % PSN_MOD)
  case Retransmit(t) =>
    && s.una <= t < s.nxt && t < |s.sent|
    && s' == s.(data := s.data + multiset{DataPkt((s.una24 + (t - s.una)) % PSN_MOD, s.sent[t], t)})
  case Deliver(p)   => p in s.data && Respond(s, s', p)
  case AckArrive(a) => a in s.acks && AckIn(s, s', a)
  case DropData(p)  => p in s.data && s' == s.(data := s.data - multiset{p})
  case DupData(p)   => p in s.data && s' == s.(data := s.data + multiset{p})
  case DropAck(a)   => a in s.acks && s' == s.(acks := s.acks - multiset{a})
  case DupAck(a)    => a in s.acks && s' == s.(acks := s.acks + multiset{a})
}

ghost predicate Next(s: State, s': State)
{
  exists st :: NextStep(s, s', st)
}

ghost predicate Safe(s: State)
{
  && s.E <= |s.sent| && s.delivered == s.sent[..s.E]
  && s.una <= s.E
  && s.e24 == s.E % PSN_MOD
}

ghost predicate IsTrace(t: seq<State>)
{
  |t| >= 1 && Init(t[0]) && forall k :: 0 <= k < |t| - 1 ==> Next(t[k], t[k + 1])
}
// END SPEC

// What a data packet in flight says: its true PSN is one of the last LIFETIME sent, its payload
// is that message, and its 24-bit PSN is the true one mod PSN_MOD.
ghost predicate DataOK(s: State, p: DataPkt)
{
  // WHY: the lower bound is what FabricLifetime keeps; without it an old copy could carry the
  // same 24-bit PSN as the message the responder expects now.
  && s.nxt - LIFETIME <= p.t < s.nxt
  && p.t < |s.sent| && p.payload == s.sent[p.t]
  && p.psn24 == p.t % PSN_MOD
}

// What an ACK in flight says: it acknowledges only delivered PSNs, and it is not much older
// than nxt.
ghost predicate AckOK(s: State, a: AckPkt)
{
  && s.nxt - LIFETIME - 1 <= a.t < s.E
  && a.psn24 == a.t % PSN_MOD
}

// THE INVARIANT: a hole. Write its body; any Inv that makes the milestones and TraceSafe go
// through is fine. Its roles, one or more conjuncts each:
//   - Safe itself;
//   - the order of the true counters (una, E, nxt, the window, |sent|);
//   - each 24-bit register against its true counter;
//   - every data packet in flight (the per-data conjunct);
//   - every ACK in flight (the per-ack conjunct).
// Which facts each role needs, and which formula states each one, is the problem.
// Checkpoints: see the SKELETON below.
ghost predicate Inv(s: State)
{
  && Safe(s)
  && s.E <= s.nxt <= s.una + WINDOW && s.nxt <= |s.sent|
  && s.una24 == s.una % PSN_MOD && s.nxt24 == s.nxt % PSN_MOD
  && (forall p :: p in s.data ==> DataOK(s, p))
  && (forall a :: a in s.acks ==> AckOK(s, a))
}

// MILESTONE (optional: change or delete)
// The start state satisfies Inv.
lemma InvInit(s: State)
  requires Init(s)
  ensures Inv(s)
{
}

// MILESTONE (optional: change or delete)
// The responder's 24-bit check is the true check: for a data packet in flight, Classify24 on
// the wire PSNs says what ClassifyInt says on the true ones. It fails while Inv lacks a window
// around E for data packets (R2). The Deliver step lemma calls it.
lemma DataClassify(s: State, p: DataPkt)
  requires Inv(s) && p in s.data
  ensures Classify24(p.psn24, s.e24) == ClassifyInt(p.t, s.E)
{
  WrapAgrees(p.t, s.E);
}

// MILESTONE (optional: change or delete)
// The requester's 24-bit ACK test is the true test: an ACK in flight passes it exactly when it
// acknowledges something new (una <= a.t), and then d is the true distance a.t - una. A stale
// ACK has d near PSN_MOD, far above the window (R3). The AckArrive step lemma calls it.
lemma AckDecode(s: State, a: AckPkt)
  requires Inv(s) && a in s.acks
  ensures var d := (a.psn24 - s.una24) % PSN_MOD;
          && (d < (s.nxt24 - s.una24) % PSN_MOD <==> s.una <= a.t)
          && (s.una <= a.t ==> d == a.t - s.una)
{
  DistDecode(a.t, s.una, s.nxt);
}

// The arithmetic, over plain ints, away from the big state (R2, R3, R4).

// Inside a window of PSN_HALF on either side, Classify24 on the residues is the true comparison.
lemma WrapAgrees(t: int, e: int)
  requires 0 <= t && 0 <= e && -PSN_HALF <= t - e < PSN_HALF
  ensures Classify24(t % PSN_MOD, e % PSN_MOD) == ClassifyInt(t, e)
{
}

// For lo <= hi <= lo + WINDOW and a t at most LIFETIME + 1 below hi: the 24-bit distance from lo
// to t is below the distance from lo to hi exactly when lo <= t, and then it is t - lo.
lemma DistDecode(t: int, lo: int, hi: int)
  requires 0 <= lo <= hi <= lo + WINDOW && hi - LIFETIME - 1 <= t < hi
  ensures var d := (t % PSN_MOD - lo % PSN_MOD) % PSN_MOD;
          && (d < (hi % PSN_MOD - lo % PSN_MOD) % PSN_MOD <==> lo <= t)
          && (lo <= t ==> d == t - lo)
{
  // WHY: the empty body also verifies, but its resource use swings up to the limit when
  // anything nearby changes; the two calls turn each 24-bit distance into one % of a true one.
  ModSub(t, lo);
  ModSub(hi, lo);
}

lemma ModAdd(x: int, k: int)
  ensures (x % PSN_MOD + k) % PSN_MOD == (x + k) % PSN_MOD
{
}

lemma ModSub(x: int, y: int)
  ensures (x % PSN_MOD - y % PSN_MOD) % PSN_MOD == (x - y) % PSN_MOD
{
}

lemma TransmitStep(s: State, s': State)
  requires Inv(s) && NextStep(s, s', Transmit)
  ensures Inv(s')
{
  // WHY: the empty body verifies too, but sometimes runs out of resource: nxt24 becomes
  // (nxt24 + 1) % PSN_MOD, with nxt24 == nxt % PSN_MOD.
  ModAdd(s.nxt, 1);
}

lemma RetransmitStep(s: State, s': State, t: nat)
  requires Inv(s) && NextStep(s, s', Retransmit(t))
  ensures Inv(s')
{
  // WHY: the same; the resent PSN is (una24 + (t - una)) % PSN_MOD, with una24 == una % PSN_MOD.
  ModAdd(s.una, t - s.una);
}

lemma DeliverStep(s: State, s': State, p: DataPkt)
  requires Inv(s) && p in s.data && Respond(s, s', p)
  ensures Inv(s')
{
  DataClassify(s, p);   // which of Respond's three answers happens
  if p.t == s.E {
    ModAdd(s.E, 1);     // e24 becomes (e24 + 1) % PSN_MOD
    assert s.sent[..s.E + 1] == s.sent[..s.E] + [s.sent[s.E]];
  } else if p.t < s.E {
    ModAdd(s.E, -1);    // the re-ACK carries (e24 - 1) % PSN_MOD
  }
}

lemma AckStep(s: State, s': State, a: AckPkt)
  requires Inv(s) && a in s.acks && AckIn(s, s', a)
  ensures Inv(s')
{
  AckDecode(s, a);
  ModAdd(a.t, 1);   // una24 becomes (a.psn24 + 1) % PSN_MOD, with a.psn24 == a.t % PSN_MOD
}

// MILESTONE (optional: change or delete)
// One step keeps Inv. Name the step, then one lemma per step (SKELETON step 5).
lemma InvNext(s: State, s': State)
  requires Inv(s) && Next(s, s')
  ensures Inv(s')
{
  var st :| NextStep(s, s', st);
  // WHY: with no calls, the eight cases in one proof run out of resource.
  match st
  case Transmit => TransmitStep(s, s');
  case Retransmit(t) => RetransmitStep(s, s', t);
  case Deliver(p) => DeliverStep(s, s', p);
  case AckArrive(a) => AckStep(s, s', a);
  case _ =>
}

// MILESTONE (optional: change or delete)
// Inv gives Safe.
lemma InvSafe(s: State)
  requires Inv(s)
  ensures Safe(s)
{
}

lemma InvAt(t: seq<State>, k: nat)
  requires IsTrace(t) && k < |t|
  ensures Inv(t[k])
{
  if k == 0 { InvInit(t[0]); } else { InvAt(t, k - 1); InvNext(t[k - 1], t[k]); }
}

/* SKELETON · TraceSafe
  Safe talks about delivered, una and e24 only, and one Deliver step can break it from a safe
  state: a packet in flight that Safe says nothing about can carry any payload, and an old copy
  can carry the very 24-bit PSN the responder expects. So prove an invariant of every reachable
  state, its obligations, and carry it along the trace. The milestones above are that plan:
  prove them first, or your own versions of them.
  1. Inv, with the roles in its comment. A per-packet fact is a forall over the channel by
     membership, forall p :: p in s.data ==> P(s, p): taking out or adding a copy keeps it with
     no step (R1). Give P its own ghost predicate. Every 24-bit check asks "which of the true
     PSNs that could be here has these 24 bits?", which has one answer only inside a window.
     Inv's job is to keep every packet's ghost t inside such a window, bounded on both sides by
     counters the steps keep up to date. A lower bound has to survive Transmit, which raises
     nxt: read FabricLifetime for what it guarantees.                                   R1, W1
  2. InvInit: once Inv is right there is nothing to write.
  3. DataClassify. State the window fact over plain ints as your own lemma: E130's Agrees, two
     ints t, e >= 0 less than PSN_HALF apart (R2). Call it with p.t and s.E. Its precondition
     is what Inv must give about p.t - E, on both sides. (With a right Inv an empty body also
     verifies, but it uses most of the resource limit; with the call it is quick.)          R2
  4. AckDecode: the same from the lower bound una (R3). Your own lemma over plain ints t, lo, hi
     with 0 <= lo <= hi <= lo + WINDOW and hi - LIFETIME - 1 <= t < hi: t at most LIFETIME + 1
     below hi, AND below hi (only delivered, so sent, PSNs are acknowledged; without t < hi the
     lemma is false at t == hi). It ensures both halves of AckDecode's ensures with t % PSN_MOD
     for a.psn24, lo % PSN_MOD for una24 and hi % PSN_MOD for nxt24. Call it with a.t, s.una,
     s.nxt. A stale ACK (t < lo) lands far above the window. An empty AckDecode body runs out
     of resource. Your distance lemma's empty body verifies, but its resource use swings with
     small changes elsewhere, up to the limit; it is quick with the % fact for a difference,
     ModSub(x, y): ensures (x % PSN_MOD - y % PSN_MOD) % PSN_MOD == (x - y) % PSN_MOD, empty
     body, called at (t, lo) and (hi, lo).                                                  R3
  5. InvNext. Name the step (var st :| NextStep(s, s', st); match st) and write one lemma per
     step label that changes a counter or adds a packet: Transmit, Retransmit, Deliver,
     AckArrive. Each has requires Inv(s) && NextStep(s, s', <that label>) (or the same case
     written out, such as p in s.data && Respond(s, s', p): both work), ensures Inv(s'), and is
     called in its case; the four drop/dup cases need no call. Then feed each lemma its
     arithmetic, as calls. Every 24-bit value a step writes needs the % fact that ties it to
     its true counter:
       Transmit: the % fact for the new nxt24;
       Retransmit(t): the % fact for the resent PSN (una24 + (t - una)) % PSN_MOD;
       Deliver: DataClassify first (it settles which of Respond's three answers happens),
         then one if / else if on the true PSN: when p.t == s.E, the % fact for the new e24
         and the extensionality assert for sent[..E + 1] (M020's R3); when p.t < s.E, the %
         fact for the re-ACK's PSN; no branch for Ahead;
       AckArrive: AckDecode, then the % fact for the new una24.
     The % fact is one lemma, ModAdd(x, k): ensures (x % PSN_MOD + k) % PSN_MOD == (x + k) %
     PSN_MOD, empty body, called at (s.nxt, 1), (s.una, t - s.una), (s.E, 1), (s.E, -1) and
     (a.t, 1). The Transmit and Retransmit lemmas often verify with empty bodies, but their
     resource use swings with small changes anywhere in the file and can hit the limit:
     "Verification out of resource" there with a right Inv means a missing call.            R4
  6. InvSafe: with Safe(s) a conjunct of Inv, nothing to write.
  7. Your own InvAt(t, k): Inv at index k of a trace, by induction on k (R5): at k == 0 InvInit,
     else the recursive call and InvNext on the last step. TraceSafe is then one forall
     statement calling InvAt and InvSafe (W2).                                          R5, W2
  Checkpoints, each one change to a working proof laid out as above (DataClassify calling your
  window lemma, AckDecode your distance lemma, one lemma per step). A step lemma's error is "a
  postcondition could not be proved on this return path"; its related location (after `ensures
  Inv(s')`) names the conjunct of Inv that step breaks.
  - The stub as given (Inv still `true`, empty bodies): eight errors, in DataClassify (one),
    AckDecode (two, one per half of its ensures), InvSafe (four: Safe's first line twice, since
    it holds two facts, then una <= E and e24 == E % PSN_MOD) and TraceSafe (one). InvInit and
    InvNext already verify, because any lemma about `true` does: they are not done until Inv is.
  - Inv := Safe(s) alone: fourteen errors. DataClassify and AckDecode fail, and so do the calls
    to your two arithmetic lemmas ("a precondition for this call could not be proved"); the
    Deliver step fails at Safe's first line and on its extensionality assert; the AckArrive
    step at una <= E.
  - One role missing from a working Inv (named as in Inv's comment):
      the order of the true counters: the precondition error at your window lemma's call (two)
      and at your distance lemma's call (three), and the Retransmit step at the per-data
      conjunct;
      the 24-bit registers: "Verification out of resource (AckDecode)", and the Transmit and
      Retransmit steps at the per-data conjunct;
      the per-data conjunct: DataClassify, its window-lemma call (two), the Deliver step (three)
      and its extensionality assert (two);
      the per-ack conjunct: AckDecode (two), its distance-lemma call (two) and the AckArrive
      step at una <= E.
  - Only the lower bound missing from the per-data facts (p.t >= nxt - LIFETIME): one error, the
    precondition at your window lemma's call. Only the lower bound missing from the per-ack
    facts: one error, the precondition at your distance lemma's call.
  - The Deliver lemma without its DataClassify call, or with that call alone: "Verification out
    of resource" in it. The AckArrive lemma without its AckDecode call: the same. The Transmit
    or Retransmit lemma without its ModAdd call, or your distance lemma without its ModSub
    calls: no error on this layout, only the resource swing described in steps 4 and 5.
  - InvNext with an empty body, or a match whose cases call nothing: "Verification out of
    resource (InvNext)".
  - Your InvAt without its recursive call: "a precondition for this call could not be proved"
    at the InvNext call, five times (the most Dafny shows for one lemma), with related locations
    in Inv.
  - TraceSafe empty: one error. Its forall statement with an empty body: four errors "possible
    violation of postcondition of forall statement", one per fact of Safe.
  - In a copy, FabricLifetime taken out of Transmit's guard (it is in the spec): the Transmit
    step fails twice, at the per-data and at the per-ack conjunct. With just the acks line of
    the FabricLifetime predicate deleted (its data line kept), or replaced by `&& true`: one
    error, the Transmit step at the per-ack conjunct. Old ACKs need the lifetime rule as much
    as old data.
  Try a checkpoint on a copy: tools/check-file <copy>
*/

// BEGIN SPEC
lemma {:induction false} TraceSafe(t: seq<State>)
  requires IsTrace(t)
  ensures forall k :: 0 <= k < |t| ==> Safe(t[k])
// END SPEC
{
  forall k | 0 <= k < |t| ensures Safe(t[k]) {
    InvAt(t, k);
    InvSafe(t[k]);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Safe is the conclusion, not the invariant. Ask what the two receiving steps read: Respond
    reads p.psn24 and p.payload, AckIn reads a.psn24 and the requester's registers. Each needs a
    per-packet conjunct saying what those mean (R1), and each 24-bit comparison needs a window
    around the true value (R2 for data around E, R3 for ACKs from una up): bounded above by nxt
    (data) or E (ACKs), below by nxt - LIFETIME (ACKs: one less), which FabricLifetime keeps true
    when nxt moves.
    Then the steps need their arithmetic handed to them as lemma calls (R4).
H2. Inv: Safe(s); E <= nxt <= una + WINDOW and nxt <= |sent|; una24 == una % PSN_MOD and
    nxt24 == nxt % PSN_MOD; every p in data has nxt - LIFETIME <= p.t < nxt, p.t < |sent|,
    p.payload == sent[p.t] and p.psn24 == p.t % PSN_MOD; every a in acks has
    nxt - LIFETIME - 1 <= a.t < E and a.psn24 == a.t % PSN_MOD. DataClassify: E130's Agrees
    over plain ints, called at (p.t, s.E). AckDecode: a DistDecode(t, lo, hi) over plain ints,
    called at (a.t, s.una, s.nxt), its body calling ModSub. InvNext: one lemma per step label,
    the Transmit and Retransmit ones calling ModAdd, the Deliver one calling DataClassify and
    ModAdd, the AckArrive one calling AckDecode and ModAdd.
H3. ghost predicate DataOK(s: State, p: DataPkt) {
      && s.nxt - LIFETIME <= p.t < s.nxt
      && p.t < |s.sent| && p.payload == s.sent[p.t] && p.psn24 == p.t % PSN_MOD }
    ghost predicate AckOK(s: State, a: AckPkt) {
      && s.nxt - LIFETIME - 1 <= a.t < s.E && a.psn24 == a.t % PSN_MOD }
    lemma DistDecode(t: int, lo: int, hi: int)
      requires 0 <= lo <= hi <= lo + WINDOW && hi - LIFETIME - 1 <= t < hi
      ensures var d := (t % PSN_MOD - lo % PSN_MOD) % PSN_MOD;
              && (d < (hi % PSN_MOD - lo % PSN_MOD) % PSN_MOD <==> lo <= t)
              && (lo <= t ==> d == t - lo)
    { ModSub(t, lo); ModSub(hi, lo); }
    Transmit lemma: ModAdd(s.nxt, 1);  Retransmit(t) lemma: ModAdd(s.una, t - s.una);
    Deliver lemma: DataClassify(s, p); if p.t == s.E { ModAdd(s.E, 1); assert s.sent[..s.E + 1]
    == s.sent[..s.E] + [s.sent[s.E]]; } else if p.t < s.E { ModAdd(s.E, -1); }
    AckArrive lemma: AckDecode(s, a); ModAdd(a.t, 1);
*/
