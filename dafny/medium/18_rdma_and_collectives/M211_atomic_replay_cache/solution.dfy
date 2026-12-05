// M211 | Duplicate atomics are replayed, not re-executed | 12-18 min | state machine, step labels, learner-written inductive invariant, multiset channel, map, such-that, seq extensionality, trace witness, rdma, InfiniBand RC, FETCH_ADD
// GOAL
//   The responder of an RDMA queue pair (QP) executing remote FETCH_ADD atomics while the requester
//   retransmits. IB (InfiniBand) subset: RC (reliable connected) transport only; QP states RESET,
//   INIT, RTR (ready to receive), RTS (ready to send), ERR (error), with SQD (send queue drain) and
//   SQE (send queue error) omitted. ModifyQP (the verb that moves a QP between states) has the
//   edges RESET->INIT, INIT->INIT, INIT->RTR, RTR->RTS, RTS->RTS, any->RESET and any->ERR; PostSend
//   (post a send work request) is legal only in RTS, PostRecv (post a receive buffer) in INIT, RTR
//   or RTS. Here both QPs stay in RTS throughout, so the QP state is not part of the model. Not
//   modeled: posts in ERR being flushed, memory windows, zero-length requests, CMP_SWAP, NAKs, the
//   bound on how many results a real responder saves (here it saves all of them), and the 2^64 wrap
//   of a real FETCH_ADD (the word is an unbounded int). The application issues FETCH_ADDs on one
//   word, numbered 0, 1, 2, ... by their PSN (packet sequence number, an unbounded nat here):
//   request p adds adds[p] to the word. A State holds two constants, adds and w0 (the word's
//   initial value), the responder's word, its expected PSN e and cache (cache[p] is the value
//   request p read), and the two channels reqs (requests Req(psn, add)) and resps (responses
//   Resp(psn, orig)). Channels: each channel is a multiset of packets in flight; DropReq/DropResp
//   remove one copy (loss), DupReq/DupResp add one (duplication), and any packet in it may be taken
//   next (reordering). Init: word == w0, e == 0, the cache and both channels empty (adds and w0 are
//   arbitrary). Each atomic executes in one step at the responder. Steps (Step, NextStep): Send(p)
//   puts Req(p, adds[p]) in reqs, for any p < |adds| (a new request or a retransmission).
//   Deliver(r) takes one copy of r out of reqs and Respond handles it. If r.psn == e, Execute reads
//   the word (orig), adds r.add, saves orig in cache[r.psn] and answers Resp(r.psn, orig), and e
//   goes up by one. A duplicate (r.psn < e) is answered from the cache, Resp(r.psn, cache[r.psn]),
//   and is NOT executed again (if its result is not in the cache, it is ignored). If r.psn > e the
//   request is ignored. Next(s, s'): some step leads from s to s'. Sum(s) is the sum of the
//   elements of s. Safe(s): e <= |adds|, word == w0 + Sum(adds[..e]) (each request below e was
//   executed exactly once), and every response in flight for PSN p has p < |adds| and carries w0 +
//   Sum(adds[..p]), the value the word had just before request p. Safe is NOT inductive. Write the
//   body of the ghost predicate Inv, a stronger invariant, and prove InvStep: every step keeps Inv.
//   The frozen lemmas InitInv (Init ==> Inv) and InvSafe (Inv ==> Safe) have empty bodies, so they
//   must follow from your Inv by themselves. ./check accepts your own declarations outside the spec
//   regions. Then show why the cache is needed: NaiveRespond is the same responder without it,
//   executing a duplicate again. NaiveDoubleCounts returns a trace of that responder
//   (NaiveIsTrace(t): t[0] satisfies Init, and every two consecutive states are one NaiveNext step
//   apart) that adds adds[0] twice and breaks Safe. Init, Next and the predicates built on them are
//   ghost: code cannot call them.
//
// GUIDE
//   Entries R1–R5, W1–W2: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The predicate and the two lemmas below have a SKELETON each: the order in which those
//   entries are used.

// BEGIN SPEC
datatype Req = Req(psn: nat, add: int)
datatype Resp = Resp(psn: nat, orig: int)

datatype State = State(adds: seq<int>, w0: int,
                       word: int, e: nat, cache: map<nat, int>,
                       reqs: multiset<Req>, resps: multiset<Resp>)

datatype Step = Send(p: nat) | Deliver(r: Req)
              | DropReq(r: Req) | DupReq(r: Req) | DropResp(q: Resp) | DupResp(q: Resp)

ghost function Sum(s: seq<int>): int
{
  if |s| == 0 then 0 else Sum(s[..|s| - 1]) + s[|s| - 1]
}

ghost predicate Init(s: State)
{
  && s.word == s.w0 && s.e == 0 && s.cache == map[]
  && s.reqs == multiset{} && s.resps == multiset{}
}

// The responder executes FETCH_ADD r: it reads the word (orig), adds r.add, saves orig in the
// cache and answers with it. (Respond also advances e.)
function Execute(s: State, r: Req): State
{
  s.(word := s.word + r.add, cache := s.cache[r.psn := s.word],
     reqs := s.reqs - multiset{r}, resps := s.resps + multiset{Resp(r.psn, s.word)})
}

// What the responder does with a request r taken from reqs.
ghost predicate Respond(s: State, s': State, r: Req)
{
  if r.psn == s.e then s' == Execute(s, r).(e := s.e + 1)
  else if r.psn < s.e && r.psn in s.cache then
    s' == s.(reqs := s.reqs - multiset{r}, resps := s.resps + multiset{Resp(r.psn, s.cache[r.psn])})
  else s' == s.(reqs := s.reqs - multiset{r})
}

// The same responder without the replay rule: a duplicate is executed again.
ghost predicate NaiveRespond(s: State, s': State, r: Req)
{
  if r.psn == s.e then s' == Execute(s, r).(e := s.e + 1)
  else if r.psn < s.e then s' == Execute(s, r)
  else s' == s.(reqs := s.reqs - multiset{r})
}

ghost predicate NextStep(s: State, s': State, st: Step)
{
  match st
  case Send(p)     => p < |s.adds| && s' == s.(reqs := s.reqs + multiset{Req(p, s.adds[p])})
  case Deliver(r)  => r in s.reqs && Respond(s, s', r)
  case DropReq(r)  => r in s.reqs && s' == s.(reqs := s.reqs - multiset{r})
  case DupReq(r)   => r in s.reqs && s' == s.(reqs := s.reqs + multiset{r})
  case DropResp(q) => q in s.resps && s' == s.(resps := s.resps - multiset{q})
  case DupResp(q)  => q in s.resps && s' == s.(resps := s.resps + multiset{q})
}

ghost predicate Next(s: State, s': State)
{
  exists st :: NextStep(s, s', st)
}

ghost predicate NaiveNextStep(s: State, s': State, st: Step)
{
  match st
  case Deliver(r) => r in s.reqs && NaiveRespond(s, s', r)
  case _          => NextStep(s, s', st)
}

ghost predicate NaiveNext(s: State, s': State)
{
  exists st :: NaiveNextStep(s, s', st)
}

ghost predicate NaiveIsTrace(t: seq<State>)
{
  |t| >= 1 && Init(t[0]) && forall k :: 0 <= k < |t| - 1 ==> NaiveNext(t[k], t[k + 1])
}

ghost predicate Safe(s: State)
{
  && s.e <= |s.adds|
  && s.word == s.w0 + Sum(s.adds[..s.e])
  && forall q :: q in s.resps ==> q.psn < |s.adds| && q.orig == s.w0 + Sum(s.adds[..q.psn])
}
// END SPEC

/* SKELETON · Inv
  Inv is a conjunction, one conjunct per line with a leading &&, so a line can be commented out.
  1. InvSafe has an empty body, so one conjunct is Safe(s) itself. Each conjunct beyond Safe(s)
     is a fact that some step READS from the state and that Safe does not give.
  2. Execute adds r.add to the word, so InvStep must know that a request in flight carries the
     right operand, adds[r.psn], and that its PSN is a real request (r.psn < |adds|: this is
     also what keeps e <= |adds|). A forall over the multiset reqs.                          R1
  3. A replay answers with cache[r.psn], and Safe demands w0 + Sum(adds[..p]) of every response
     for PSN p. So every saved value must be that one: a forall over the keys of cache, guarded
     by `p in s.cache` before the lookup s.cache[p]. Sum(s.adds[..p]) needs p <= |s.adds|, so
     state a bound on p first in the same conjunct (p < s.e is true and is enough).           R2
  Checkpoints, each on a copy of the solution (Inv's body edited, InvStep as solved). Inv := the
  step-1 conjunct alone: two errors in InvStep, "a postcondition could not be proved on this
  return path", related locations ensures Inv(s'), the `&& Safe(s)` line of Inv and the
  `forall q :: q in s.resps` line of Safe, and "a precondition for this call could not be
  proved" at the SumSnoc call (SKELETON of InvStep), related location `requires 0 <= k < |a|`.
  Without the step-2 conjunct: the same two errors, but the postcondition's last related
  location is the word line of Safe. The step-2 conjunct without `r.add == s.adds[r.psn]`: only
  that postcondition error, at the word line. Without the step-3 conjunct: only the
  postcondition error, at the resps line of Safe. The step-3 conjunct with no bound on p: one
  error, "upper bound below lower bound or above length of sequence" at s.adds[..p] in Inv.
  Inv := true, as in the stub: three errors in InvSafe, one per line of Safe, and the
  precondition error at the SumSnoc call.
  Try a checkpoint on a copy: tools/check-file <copy>
*/

// BEGIN SPEC
ghost predicate Inv(s: State)
// END SPEC
{
  && Safe(s)
  // WHY: Execute adds r.add, so the operand in flight must be the right one.
  && (forall r :: r in s.reqs ==> r.psn < |s.adds| && r.add == s.adds[r.psn])
  // WHY: a replay answers from the cache, so every saved result must be the one Safe demands.
  && (forall p :: p in s.cache ==> p < s.e && s.cache[p] == s.w0 + Sum(s.adds[..p]))
}

// BEGIN SPEC
lemma InitInv(s: State)
  requires Init(s)
  ensures Inv(s)
{}

lemma InvSafe(s: State)
  requires Inv(s)
  ensures Safe(s)
{}
// END SPEC

/* SKELETON · InvStep
  1. Next(s, s') says some step label exists. Name it: var st :| NextStep(s, s', st);         R3
     Naming the step is the general method: it lets the proof branch on the step and pass its
     fields to lemmas. This proof happens not to need the name (see step 2).
  2. The verifier splits NextStep into its six cases and handles the multiset and map updates
     by itself. Only one case needs help: a Deliver with st.r.psn == s.e (Execute), where
     Sum(adds[..e + 1]) must unfold one element. Write a helper lemma SumSnoc(a, k) with
     `requires 0 <= k < |a|` and `ensures Sum(a[..k + 1]) == Sum(a[..k]) + a[k]`, proved by
     the R4 step, and call it in that case: if st.Deliver? && st.r.psn == s.e { … }.        R4, W1
     The guard s.e < |s.adds| alone (no name) also verifies: it gives SumSnoc's requires, and
     the extra fact does no harm in the other cases.
  Checkpoints, each on a copy of the solution. Empty body (the stub, with your Inv): one error,
  "a postcondition could not be proved on this return path" at InvStep's `{`, related locations
  ensures Inv(s'), the `&& Safe(s)` line of Inv and the word line of Safe. Without the SumSnoc
  call: the same error, reported at the `{` of the if.
  Try a checkpoint on a copy: tools/check-file <copy>
*/

// BEGIN SPEC
lemma InvStep(s: State, s': State)
  requires Inv(s) && Next(s, s')
  ensures Inv(s')
// END SPEC
{
  var st :| NextStep(s, s', st);
  if st.Deliver? && st.r.psn == s.e {
    // WHY: the verifier does not unfold Sum(adds[..e + 1]) by itself.
    SumSnoc(s.adds, s.e);
  }
}

lemma SumSnoc(a: seq<int>, k: int)
  requires 0 <= k < |a|
  ensures Sum(a[..k + 1]) == Sum(a[..k]) + a[k]
{
  assert a[..k + 1][..k] == a[..k];
}

/* SKELETON · NaiveDoubleCounts
  1. Plan the run on paper. The naive responder executes a request again only when it arrives
     with r.psn < e, and Deliver takes a copy out of reqs. So two copies of request 0 must be
     in flight: put request 0 in reqs, add a second copy, then deliver it twice.
  2. Name the states s0 … s4 with `var`: s0 as State(adds, w0, …), each later one as an update
     s.(…) of the one before. Write each state as the step leaves it: multisets as literals
     (multiset{r, r}), the cache as a map literal. Read Execute for the cache: re-executing
     request 0 saves the new value read in cache[0].                                        W2
  3. Each step hides an `exists st` inside NaiveNext: assert NaiveNextStep at its two states
     and its label, once per step.                                                         R5, W2
  4. Return the states as a sequence literal. The last two ensures need no step.
  Checkpoints, each on a copy of the solution. Empty body (the stub): "a postcondition could not
  be proved on this return path" five times (Dafny shows at most five per lemma), with related
  locations `|t| >= 1` and `Init(t[0])` inside NaiveIsTrace, then `t[0].adds == adds`,
  `t[0].w0 == w0` and the word ensures. Without any one step-3 assert: one error, the same
  message, related locations the `NaiveIsTrace(t)` part of the ensures and the `forall` inside
  NaiveIsTrace.
  Keeping cache map[0 := w0] in s4: one error, "assertion might not hold" at the last assert,
  related locations the Deliver case of NaiveNextStep and the `r.psn < s.e` line of
  NaiveRespond.
  Try a checkpoint on a copy: tools/check-file <copy>
*/

// BEGIN SPEC
lemma NaiveDoubleCounts(adds: seq<int>, w0: int) returns (t: seq<State>)
  requires |adds| > 0 && adds[0] != 0
  ensures NaiveIsTrace(t) && t[0].adds == adds && t[0].w0 == w0
  ensures t[|t| - 1].word == w0 + 2 * adds[0]
  ensures !Safe(t[|t| - 1])
// END SPEC
{
  var r := Req(0, adds[0]);
  var s0 := State(adds, w0, w0, 0, map[], multiset{}, multiset{});
  var s1 := s0.(reqs := multiset{r});
  var s2 := s1.(reqs := multiset{r, r});
  var s3 := s2.(word := w0 + adds[0], e := 1, cache := map[0 := w0], reqs := multiset{r},
                resps := multiset{Resp(0, w0)});
  // WHY: re-executing request 0 overwrites cache[0] with the new value read.
  var s4 := s3.(word := w0 + 2 * adds[0], cache := map[0 := w0 + adds[0]], reqs := multiset{},
                resps := multiset{Resp(0, w0), Resp(0, w0 + adds[0])});
  // WHY: the verifier never invents a step label; each assert supplies NaiveNext's witness.
  assert NaiveNextStep(s0, s1, Send(0));
  assert NaiveNextStep(s1, s2, DupReq(r));
  assert NaiveNextStep(s2, s3, Deliver(r));
  assert NaiveNextStep(s3, s4, Deliver(r));
  t := [s0, s1, s2, s3, s4];
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Safe is the conclusion, not the invariant. Ask what a Deliver READS: r.add from the request
    and, on a replay, cache[r.psn]. Each needs a conjunct saying it is right (R1, R2). InvStep:
    name the step (R3) and unfold Sum once in the Execute case (R4, W1). The trace: one request,
    two copies of it, delivered twice to the naive responder (R5, W2).
H2. Three conjuncts: Safe(s); every r in reqs has r.psn < |adds| and r.add == adds[r.psn];
    every key p of cache has p < e and cache[p] == w0 + Sum(adds[..p]). The trace takes the
    steps Send(0), DupReq(r), Deliver(r), Deliver(r) with r == Req(0, adds[0]).
H3. && (forall p :: p in s.cache ==> p < s.e && s.cache[p] == s.w0 + Sum(s.adds[..p]))
    InvStep:  var st :| NextStep(s, s', st);
              if st.Deliver? && st.r.psn == s.e { SumSnoc(s.adds, s.e); }
    s4: word w0 + 2 * adds[0], e 1, cache map[0 := w0 + adds[0]], reqs empty,
        resps multiset{Resp(0, w0), Resp(0, w0 + adds[0])}.
*/
