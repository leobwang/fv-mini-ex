// H071 | Directory MSI with invalidation messages | 60-120 min | directory coherence, transient states, message-set invariant, set comprehension, set cardinality, set extensionality, inductive invariant, one lemma per action, match, behaviors, forall statement, milestones, computer architecture
// GOAL
//   A directory keeps N = |st| caches coherent for one memory word. Unlike the snooping bus of
//   M123, it talks to the caches by messages, so a write request stays in progress while its
//   messages are in flight. Cache j is in state st[j]: I (no copy), S (a read-only copy),
//   M (the only copy, writable, possibly newer than memory) or IM (transient: it asked for M
//   and waits; it may not read). data[j] is its copy (meaningless in I and IM), mem is memory's
//   value, and last is a ghost field, the value of the most recent store (no hardware holds
//   it; only the proof sees it). The directory dir records sharers (the caches it counts as S),
//   owner (Some(j) when j holds M), busy (Some(c) while it serves a write request from c) and
//   acks (how many acknowledgements it still waits for). net is the set of messages in flight:
//   Inval(j) tells cache j to drop its copy, Ack(j) says j has. The network is reliable and
//   unordered: a message arrives at most once, in any order, never lost or copied. Init: every
//   cache I, the directory empty and not busy (acks 0), nothing in flight, mem == last.
//   One action per step (GetS, GetM and Evict wait while the directory is busy):
//     GetS(c)   read miss: an owner writes back and becomes a sharer; c gets memory's value, S.
//     GetM(c)   write miss or upgrade: an owner writes back and drops to I at once; every other
//               sharer is sent an Inval; sharers := {}, busy := Some(c), acks := the number of
//               Invals sent; c goes to IM.
//     Evict(c)  an S or M copy is dropped (M writes back first).
//     DeliverInv(j)  j drops to I, and its Inval becomes an Ack(j).
//     DeliverAck(j)  the directory consumes Ack(j) and counts acks down by one.
//     Grant     no acks owed: the requester c gets M with memory's value and becomes the
//               owner (owner := Some(c), busy := None).
//     Store(c, v)  in M, c writes v (and last := v).
//   A load by c hits when CanRead(s, c) (S or M) and returns data[c]. Safe(s): SWMR (single
//   writer, many readers: if some cache is M, every other cache is I), and every load returns
//   last. Prove AlwaysSafe: every state of every behavior (a run from Init, IsBehavior) is Safe.
//   You write the inductive invariant Inv (a hole). The MILESTONEs are optional lemmas over it;
//   BehaviorInv carries {:induction false}, so its proof is the recursive call you write.
//
// GUIDE
//   Entries R1–R7, W1–W2: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each declaration with a hole below has a SKELETON: the order in which those entries are
//   used. Each MILESTONE has its own short SKELETON.

// BEGIN SPEC
datatype Option<T> = None | Some(val: T)

// I: no copy. S: a read-only copy. M: the only copy, writable. IM: was I or S, has asked for M
// and waits for the directory's grant (it may not read).
datatype CState = I | S | M | IM

// Inval(j): "cache j, drop your copy". Ack(j): "cache j has dropped it".
datatype Msg = Inval(dst: nat) | Ack(src: nat)

// The directory's view: who shares, who owns, who is being served, how many acks are owed.
datatype Dir = Dir(sharers: set<nat>, owner: Option<nat>, busy: Option<nat>, acks: nat)

datatype Sys = Sys(st: seq<CState>, data: seq<int>, mem: int, dir: Dir, net: set<Msg>,
                   ghost last: int)

ghost predicate WF(s: Sys)
{
  && |s.data| == |s.st|
  && (forall j :: j in s.dir.sharers ==> j < |s.st|)
  && (s.dir.owner.Some? ==> s.dir.owner.val < |s.st|)
  && (s.dir.busy.Some? ==> s.dir.busy.val < |s.st|)
}

ghost predicate Init(s: Sys)
{
  && WF(s)
  && (forall j :: 0 <= j < |s.st| ==> s.st[j] == I)
  && s.dir == Dir({}, None, None, 0)
  && s.net == {}
  && s.mem == s.last
}

// Read miss. An owner first writes back and stays as a sharer.
ghost predicate GetS(s: Sys, s': Sys, c: nat)
{
  && WF(s) && c < |s.st|
  && s.dir.busy == None
  && s.st[c] == I
  && if s.dir.owner.Some? then
       var o := s.dir.owner.val;
       s' == s.(st := s.st[o := S][c := S], data := s.data[c := s.data[o]], mem := s.data[o],
                dir := s.dir.(sharers := s.dir.sharers + {o, c}, owner := None))
     else
       s' == s.(st := s.st[c := S], data := s.data[c := s.mem],
                dir := s.dir.(sharers := s.dir.sharers + {c}))
}

// Write miss or upgrade. An owner writes back and drops to I at once; every other sharer is
// sent an Inval, and the directory waits for that many acks.
ghost predicate GetM(s: Sys, s': Sys, c: nat)
{
  && WF(s) && c < |s.st|
  && s.dir.busy == None
  && (s.st[c] == I || s.st[c] == S)
  && var others := s.dir.sharers - {c};
     var invs := set j | j in others :: Inval(j);
     if s.dir.owner.Some? then
       var o := s.dir.owner.val;
       s' == s.(st := s.st[o := I][c := IM], mem := s.data[o], net := s.net + invs,
                dir := Dir({}, None, Some(c), |others|))
     else
       s' == s.(st := s.st[c := IM], net := s.net + invs,
                dir := Dir({}, None, Some(c), |others|))
}

ghost predicate Evict(s: Sys, s': Sys, c: nat)
{
  && WF(s) && c < |s.st|
  && s.dir.busy == None
  && (s.st[c] == S || s.st[c] == M)
  && if s.st[c] == M then
       s' == s.(st := s.st[c := I], mem := s.data[c], dir := s.dir.(owner := None))
     else
       s' == s.(st := s.st[c := I], dir := s.dir.(sharers := s.dir.sharers - {c}))
}

ghost predicate DeliverInv(s: Sys, s': Sys, j: nat)
{
  && WF(s) && j < |s.st|
  && Inval(j) in s.net
  && s' == s.(st := s.st[j := I], net := s.net - {Inval(j)} + {Ack(j)})
}

ghost predicate DeliverAck(s: Sys, s': Sys, j: nat)
{
  && WF(s)
  && Ack(j) in s.net
  && s.dir.acks > 0
  && s' == s.(net := s.net - {Ack(j)}, dir := s.dir.(acks := s.dir.acks - 1))
}

// Every ack is in: the requester gets M and memory's value.
ghost predicate Grant(s: Sys, s': Sys)
{
  && WF(s)
  && s.dir.busy.Some?
  && s.dir.acks == 0
  && var c := s.dir.busy.val;
     s' == s.(st := s.st[c := M], data := s.data[c := s.mem], dir := Dir({}, Some(c), None, 0))
}

ghost predicate Store(s: Sys, s': Sys, c: nat, v: int)
{
  && WF(s) && c < |s.st|
  && s.st[c] == M
  && s' == s.(data := s.data[c := v], last := v)
}

datatype Step = GetSStep(c: nat) | GetMStep(c: nat) | EvictStep(c: nat)
              | DeliverInvStep(j: nat) | DeliverAckStep(j: nat) | GrantStep
              | StoreStep(c: nat, v: int)

ghost predicate Next(s: Sys, s': Sys, step: Step)
{
  match step
  case GetSStep(c) => GetS(s, s', c)
  case GetMStep(c) => GetM(s, s', c)
  case EvictStep(c) => Evict(s, s', c)
  case DeliverInvStep(j) => DeliverInv(s, s', j)
  case DeliverAckStep(j) => DeliverAck(s, s', j)
  case GrantStep => Grant(s, s')
  case StoreStep(c, v) => Store(s, s', c, v)
}

// A load by cache c hits (and returns data[c]) exactly when c can read.
predicate CanRead(s: Sys, c: nat)
  requires WF(s) && c < |s.st|
{
  s.st[c] == S || s.st[c] == M
}

ghost predicate Safe(s: Sys)
{
  && WF(s)
  && (forall i, j :: 0 <= i < |s.st| && 0 <= j < |s.st| && i != j && s.st[i] == M ==> s.st[j] == I)
  && (forall c :: 0 <= c < |s.st| && CanRead(s, c) ==> s.data[c] == s.last)
}

ghost predicate IsBehavior(b: seq<Sys>, steps: seq<Step>)
{
  && |b| == |steps| + 1
  && Init(b[0])
  && (forall i :: 0 <= i < |steps| ==> Next(b[i], b[i + 1], steps[i]))
}
// END SPEC

/* SKELETON · Inv
  Yours to write: a predicate that holds at Init, is kept by every action, and gives Safe.
  Write one conjunct per line, each starting with &&: an error's related location then names
  one line. Five roles:
  1. Well-formed: WF(s), and every message names a real cache (an index below |st|). A
     quantified index passed to Inval or Ack needs its type, `forall j: nat ::` (Traps).
  2. The directory is right about each cache: which cache is M, which is IM, and which are S.
     A cache stays S until its Inval arrives, so the sharers set alone does not say it.
  3. The directory's modes: what holds while there is an owner, what holds while it is busy
     (those two exclude each other), and what the network can hold while it is not busy
     (busy == None, with or without an owner).
  4. The acks are counted right. acks is the number of caches whose ack is still owed, and a
     number of caches is the size of a set: define that set as a ghost function before Inv
     (bound its index by |st|, or Dafny rejects it as possibly infinite) and say acks is its
     size. A cache owes one ack at a time.                                               R1, R3
  5. Values, as in the snooping medium: in which copies is last, and when is it in memory?
  Init ==> Inv and Inv ==> Safe need no step: BehaviorInv's base case shows the first,
  AlwaysSafe's forall the second. To find a missing conjunct, read the errors: "this
  proposition could not be proved" names the conjunct an action broke, and the milestone it
  is reported in names the action.
  Checkpoints (the solution with one conjunct deleted). Without the count: one error, "a
  postcondition could not be proved on this return path" in GrantOk, related location the
  not-busy conjunct, written `s.net == {}`. Without "one ack at a time": one error, in
  DeliverOk at `} else {`, related location the count. Without "every message names a real
  cache": two errors, "assertion might not hold" at the asserts of DeliverOk's else branch
  and of GrantOk. Inv = true with the solution's bodies: eight
  errors, three "assertion might not hold" (the asserts of GetMOk, of DeliverOk's else branch
  and of GrantOk) and five "possible violation of postcondition of forall statement" in
  AlwaysSafe (related locations: the parts of WF and Safe).
*/
ghost function Pending(s: Sys): set<nat>
{
  set j | 0 <= j < |s.st| && (Inval(j) in s.net || Ack(j) in s.net)
}

ghost predicate Inv(s: Sys)
{
  && WF(s)
  && (forall m :: m in s.net ==> (m.Inval? && m.dst < |s.st|) || (m.Ack? && m.src < |s.st|))
  && (forall j :: 0 <= j < |s.st| ==> (s.st[j] == M <==> s.dir.owner == Some(j)))
  && (forall j :: 0 <= j < |s.st| ==> (s.st[j] == IM <==> s.dir.busy == Some(j)))
  && (forall j :: 0 <= j < |s.st| ==> (s.st[j] == S <==> (j in s.dir.sharers || Inval(j) in s.net)))
  && (s.dir.owner.Some? ==> s.dir.busy.None? && s.dir.sharers == {})
  && (s.dir.busy.Some? ==> s.dir.sharers == {})
  && (s.dir.busy.None? ==> s.net == {})
  && (forall j: nat :: Inval(j) in s.net ==> Ack(j) !in s.net)
  && s.dir.acks == |Pending(s)|
  && (forall j :: 0 <= j < |s.st| && (s.st[j] == S || s.st[j] == M) ==> s.data[j] == s.last)
  && (s.dir.owner.None? ==> s.mem == s.last)
}

// MILESTONE (optional: change or delete)
// GetM keeps Inv: the invalidation broadcast.
/* SKELETON · GetMOk (milestone)
  1. With a right Inv every conjunct but the count goes through by itself. The count needs
     the size of your set after GetM: say which set it equals there (who was just sent an
     Inval?) as one set equation. Equal sets have equal sizes, and the size of the right-hand
     side is the acks GetM wrote.                                                    R1, R2
  Checkpoint. An empty body: one error, "a postcondition could not be proved on this return
  path", related location the count conjunct.
*/
lemma GetMOk(s: Sys, s': Sys, c: nat)
  requires Inv(s) && GetM(s, s', c)
  ensures Inv(s')
{
  // WHY: Dafny has no rule for the size of a set comprehension; equating it with a set built
  // by - (whose size GetM wrote into acks) is what transfers the size
  assert Pending(s') == s.dir.sharers - {c};
}

// MILESTONE (optional: change or delete)
// A delivery keeps Inv.
/* SKELETON · DeliverOk (milestone)
  1. Split on the delivery: if DeliverInv(s, s', j) { … } else { … }.
  2. DeliverInv: cache j's message changes kind. What happens to your set? One set
     equation.                                                                          R2
  3. DeliverAck: acks drops by one. Write the old set as the new set with one element added;
     the size of a set plus one element it lacks is known.                                R3
  Checkpoints. An empty body: one error, at the lemma's opening brace (related location: the
  count). The split without step 2: one error, at `if DeliverInv(s, s', j) {`; without step
  3: one error, at `} else {`. Both have the count as related location.
*/
lemma DeliverOk(s: Sys, s': Sys, j: nat)
  requires Inv(s) && (DeliverInv(s, s', j) || DeliverAck(s, s', j))
  ensures Inv(s')
{
  if DeliverInv(s, s', j) {
    assert Pending(s') == Pending(s);
  } else {
    assert Pending(s) == Pending(s') + {j};
  }
}

// MILESTONE (optional: change or delete)
// Grant keeps Inv.
/* SKELETON · GrantOk (milestone)
  1. acks == 0, so your set is empty (|A| == 0 gives A == {} by itself). After Grant the
     directory is not busy, and the not-busy conjunct needs an empty network. Every message
     in flight belongs to a cache in the set, but the verifier never looks for a member: in
     one assert forall over `m in s.net`, mention the membership term of the cache each
     message names (m.dst for an Inval, m.src for an Ack). Cover both kinds, and quantify
     over messages: `s.net == {}` is a fact about every message. That form passed with
     either way of writing the not-busy conjunct (`s.net == {}`, or per kind:
     `forall j: nat :: Inval(j) !in s.net && Ack(j) !in s.net`). An assert over `j: nat`
     instead, or one naming the Invals only, passes or fails depending on how the rest of
     your Inv is written.                                                               R4
  Checkpoint. An empty body: one error, "a postcondition could not be proved on this return
  path", related location the not-busy conjunct.
*/
lemma GrantOk(s: Sys, s': Sys)
  requires Inv(s) && Grant(s, s')
  ensures Inv(s')
{
  assert forall m :: m in s.net ==> (if m.Inval? then m.dst else m.src) in Pending(s);
}

// MILESTONE (optional: change or delete)
// Every action keeps Inv.
/* SKELETON · InvStep (milestone)
  1. match step, one case per action that needs a milestone, each calling it. GetS, Evict and
     Store need no step: let case _ => take them.                                     R5, W1
  Checkpoints. An empty body: one error, at the lemma's opening brace, related location the
  count. The match without the GetM case's call: the same error, reported at `case _ =>`.
*/
lemma InvStep(s: Sys, s': Sys, step: Step)
  requires Inv(s) && Next(s, s', step)
  ensures Inv(s')
{
  match step
  case GetMStep(c) => GetMOk(s, s', c);
  case DeliverInvStep(j) => DeliverOk(s, s', j);
  case DeliverAckStep(j) => DeliverOk(s, s', j);
  case GrantStep => GrantOk(s, s');
  case _ =>
}

// MILESTONE (optional: change or delete)
// Inv holds at every state of a behavior.
/* SKELETON · BehaviorInv (milestone)
  1. Induction on i: b[0] satisfies Init, which gives Inv with no step. For i > 0, the
     recursive call at i - 1 gives Inv(b[i - 1]), and InvStep across steps[i - 1] does the
     rest.                                                                              R6, W2
  Checkpoints. An empty body: five errors, "a postcondition could not be proved on this
  return path", related locations the first conjuncts of Inv and the parts of WF. Without the
  recursive call: five errors, "a precondition for this call could not be proved" at the
  InvStep call. Without the InvStep call: two errors, related locations the not-busy conjunct
  and the count.
*/
lemma {:induction false} BehaviorInv(b: seq<Sys>, steps: seq<Step>, i: nat)
  requires IsBehavior(b, steps) && i < |b|
  ensures Inv(b[i])
{
  if i > 0 {
    BehaviorInv(b, steps, i - 1);
    InvStep(b[i - 1], b[i], steps[i - 1]);
  }
}

/* SKELETON · AlwaysSafe
  1. A forall statement over the indices of b, whose body calls BehaviorInv at i. Safe then
     follows from Inv with no further step.                                             R7, W2
  Checkpoints. An empty body: one error, "a postcondition could not be proved on this return
  path" (related location: the forall of the ensures). The forall statement with an empty
  body: five errors, "possible violation of postcondition of forall statement", related
  locations the parts of WF and Safe. Try your own body on a copy with tools/check-file <copy>.
*/

// BEGIN SPEC
lemma AlwaysSafe(b: seq<Sys>, steps: seq<Step>)
  requires IsBehavior(b, steps)
  ensures forall i :: 0 <= i < |b| ==> Safe(b[i])
// END SPEC
{
  forall i | 0 <= i < |b| ensures Safe(b[i]) {
    BehaviorInv(b, steps, i);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The milestones are the plan: Inv (five roles), then the four actions that need a step
    (GetM, the two deliveries, Grant), InvStep to dispatch them (R5, W1), the induction over
    the behavior (R6) and a forall (R7). Every step inside an action is about the count: a
    set and its size (R1–R4).
H2. Inv in words: WF; every message names a cache below |st|; M exactly at the owner, IM
    exactly at busy, S exactly at the sharers and at the caches with an Inval in flight; an
    owner means not busy and no sharers; busy means no sharers; not busy means nothing in flight;
    never Inval(j) and Ack(j) together; acks is the number of caches j < |st| with an Inval(j)
    or an Ack(j) in flight; S and M copies hold last; with no owner, memory holds last. Steps:
    after GetM the counted set is the old sharers minus c; DeliverInv leaves it unchanged;
    DeliverAck removes j; for Grant, the cache of every message in flight is in it.
H3. ghost function Pending(s: Sys): set<nat>
    { set j | 0 <= j < |s.st| && (Inval(j) in s.net || Ack(j) in s.net) }
    Inv: … && (forall j: nat :: Inval(j) in s.net ==> Ack(j) !in s.net) && s.dir.acks == |Pending(s)|
    GetMOk:     assert Pending(s') == s.dir.sharers - {c};
    DeliverOk:  assert Pending(s') == Pending(s);  /  assert Pending(s) == Pending(s') + {j};
    GrantOk:    assert forall m :: m in s.net ==> (if m.Inval? then m.dst else m.src) in Pending(s);
*/
