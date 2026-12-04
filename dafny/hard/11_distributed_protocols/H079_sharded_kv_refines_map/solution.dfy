// H079 | Sharded KV store refines a map | 75-120 min | refinement, abstraction function, let such that in a function, map comprehension, map extensionality, frame lemma, sequence numbers, ownership invariant, labelled steps, behaviors, milestones
// GOAL
//   A key-value store split over 3 hosts (ids 0, 1, 2) behaves like ONE map (a cut-down
//   IronFleet SHT, sharded hash table). Keys are 0, 1, 2 and 3 (the subset type Key), values
//   are ints, and hosts[h] is the map of the keys host h owns; WF(s) says hosts, sent, recvd
//   and each row of the two counter tables have length 3. Init: host 0 owns every key with
//   value 0, the other hosts own none, every counter is 0 and no message was sent. Put(h, l)
//   and Get(h, l) serve a client at a host h that owns l.key: Put stores l.val there; Get
//   answers l.val, the stored value.
//   Delegate(h, k, dst): h drops key k and sends Shard(h, dst, seqno, k, its value) with seqno
//   = sent[h][dst], then adds 1 to that counter. net is the set of every message ever sent: a
//   send adds to it and a receive never removes, so messages may be lost (never received),
//   duplicated (received again) or reordered. Receive(m) takes only the next message of its
//   pair, m.seqno == recvd[m.dst][m.src], stores m's key and value in hosts[m.dst] and adds 1
//   to that counter: exactly once and in order per pair, over a network that duplicates.
//   Every step has a label l in Next(s, s', l): PutOp(k, v), GetOp(k, v), or Internal for
//   Delegate and Receive. The spec is one map from Key to int: SpecInit is all zeros, and
//   SpecNext does PutOp(k, v) as a[k := v], allows GetOp(k, v) only when a[k] == v, and
//   leaves a unchanged on Internal. The abstraction Abs is frozen: key k maps to ValueOf(s, k),
//   the value at a host that has k (At), else in a live message for k (Live: in net and not
//   yet received, m.seqno >= recvd[m.dst][m.src]), else 0. ValueOf picks with :|, so the
//   verifier knows only that its pick satisfies the condition. A behavior is states b and
//   labels ls with Init(b[0]) and Next(b[i], b[i + 1], ls[i]) for every step i.
//   Prove Refinement: on every behavior, Abs starts in SpecInit and every step is a SpecNext
//   step with the same label. Write the inductive invariant Inv (the stub is true) and prove
//   it through the milestones. Safety only.
//
// GUIDE
//   Entries R1–R4, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Inv, each MILESTONE and Refinement have a SKELETON: the order in which those entries are
//   used.

// BEGIN SPEC
const N := 3
type Node = i: int | 0 <= i < N
type Key = k: int | 0 <= k < 4
const Keys: set<Key> := {0, 1, 2, 3}

// Shard(src, dst, seqno, key, val): src hands key (with its value val) to dst.
datatype Msg = Shard(src: Node, dst: Node, seqno: nat, key: Key, val: int)

// hosts[h]: the keys host h owns, with their values. sent[a][b]: messages a has sent to b.
// recvd[b][a]: messages b has received from a. net: every message ever sent.
datatype State = State(hosts: seq<map<Key, int>>, sent: seq<seq<nat>>, recvd: seq<seq<nat>>,
                       net: set<Msg>)

datatype Label = PutOp(key: Key, val: int) | GetOp(key: Key, val: int) | Internal

ghost predicate WF(s: State)
{
  && |s.hosts| == N && |s.sent| == N && |s.recvd| == N
  && (forall i: Node :: |s.sent[i]| == N && |s.recvd[i]| == N)
}

ghost predicate Init(s: State)
{
  && s.hosts == [map[0 := 0, 1 := 0, 2 := 0, 3 := 0], map[], map[]]
  && s.sent == [[0, 0, 0], [0, 0, 0], [0, 0, 0]]
  && s.recvd == [[0, 0, 0], [0, 0, 0], [0, 0, 0]]
  && s.net == {}
}

ghost predicate Put(s: State, s': State, h: Node, l: Label)
{
  && WF(s)
  && l.PutOp?
  && l.key in s.hosts[h]
  && var hm: map<Key, int> := s.hosts[h][l.key := l.val];
     s' == s.(hosts := s.hosts[h := hm])
}

ghost predicate Get(s: State, s': State, h: Node, l: Label)
{
  && WF(s)
  && l.GetOp?
  && l.key in s.hosts[h]
  && s.hosts[h][l.key] == l.val
  && s' == s
}

ghost predicate Delegate(s: State, s': State, h: Node, k: Key, dst: Node)
{
  && WF(s)
  && k in s.hosts[h]
  && s' == s.(hosts := s.hosts[h := s.hosts[h] - {k}],
              sent := s.sent[h := s.sent[h][dst := s.sent[h][dst] + 1]],
              net := s.net + {Shard(h, dst, s.sent[h][dst], k, s.hosts[h][k])})
}

ghost predicate Receive(s: State, s': State, m: Msg)
{
  && WF(s)
  && m in s.net
  && m.seqno == s.recvd[m.dst][m.src]
  && var hm: map<Key, int> := s.hosts[m.dst][m.key := m.val];
     s' == s.(hosts := s.hosts[m.dst := hm],
              recvd := s.recvd[m.dst := s.recvd[m.dst][m.src := s.recvd[m.dst][m.src] + 1]])
}

ghost predicate Next(s: State, s': State, l: Label)
{
  || (exists h: Node :: Put(s, s', h, l))
  || (exists h: Node :: Get(s, s', h, l))
  || (l == Internal && exists h: Node, k: Key, dst: Node :: Delegate(s, s', h, k, dst))
  || (l == Internal && exists m: Msg :: Receive(s, s', m))
}

// The spec machine: one map from every key to its value.
ghost predicate SpecInit(a: map<Key, int>)
{
  a == map[0 := 0, 1 := 0, 2 := 0, 3 := 0]
}

ghost predicate SpecNext(a: map<Key, int>, a': map<Key, int>, l: Label)
{
  match l
  case PutOp(k, v) => a' == a[k := v]
  case GetOp(k, v) => k in a && a[k] == v && a' == a
  case Internal => a' == a
}

// The abstraction function.
ghost predicate At(s: State, h: Node, k: Key)
{
  WF(s) && k in s.hosts[h]
}

ghost predicate Live(s: State, m: Msg)
{
  WF(s) && m in s.net && m.seqno >= s.recvd[m.dst][m.src]
}

ghost function ValueOf(s: State, k: Key): int
{
  if exists h: Node :: At(s, h, k) then
    var h: Node :| At(s, h, k); s.hosts[h][k]
  else if exists m: Msg :: Live(s, m) && m.key == k then
    var m: Msg :| Live(s, m) && m.key == k; m.val
  else 0
}

ghost function Abs(s: State): map<Key, int>
{
  map k | k in Keys :: ValueOf(s, k)
}

// A behavior: states b[0], b[1], … with step i from b[i] to b[i + 1] labelled ls[i].
ghost predicate IsBehavior(b: seq<State>, ls: seq<Label>)
{
  && |b| == |ls| + 1
  && Init(b[0])
  && forall i :: 0 <= i < |ls| ==> Next(b[i], b[i + 1], ls[i])
}
// END SPEC

/* SKELETON · Inv
  Inv is yours: write its body (the stub is true). InitInv needs it at Init, InvStep needs every
  step to keep it, and ValueAtHost and StepRefines need it strong enough that each :| in
  ValueOf has one choice. Put one conjunct per line, each with a comment naming its role.     R4
  1. Shapes: WF, so every index in the other conjuncts is in range.
  2. Sequence numbers (three conjuncts) about each pair (src, dst): one relates a message to
     the pair's send counter, one relates the pair's two counters to each other, and one
     relates two messages of the pair. Together they make a new Shard live and unlike every
     old message, and let a Receive retire the one message it takes while every other
     message of the pair keeps its liveness.
  3. Ownership (three conjuncts): each key has at most one owner, counting hosts and live
     messages: host against host, live message against host, live message against live
     message.
  Checkpoints (every other hole as in the solution). The stub true, or WF alone: five errors,
  "a postcondition could not be proved on this return path" in ValueAtHost and in the frame
  lemma of StepRefines' step 4, "possible violation of postcondition of forall statement" in
  StepRefines' Delegate and Receive cases, and "a precondition for this call could not be
  proved" at the frame lemma call in the Receive case. Each of the six other conjuncts left
  out makes something fail. Mostly InvStep's step lemmas: "a postcondition could not be proved
  on this return path" (related location ensures Inv(s')), pointing with "this proposition
  could not be proved" at the conjunct no longer kept, which needed the one you left out. The
  counter conjunct and the pair-and-seqno conjunct show up in StepRefines instead, at a forall
  or at the frame lemma call. A conjunct false at Init (a counter comparison written strict,
  say): the same error in InitInv, at that conjunct (here also in InvReceive).
*/
ghost predicate Inv(s: State)
{
  && WF(s)
  // seqnos: every message carries a seqno its pair's send counter has already passed
  && (forall m :: m in s.net ==> m.seqno < s.sent[m.src][m.dst])
  // seqnos: a pair's receive counter never passes its send counter
  && (forall a: Node, b: Node :: s.recvd[b][a] <= s.sent[a][b])
  // seqnos: a pair and a seqno name at most one message
  && (forall m1, m2 ::
        (m1 in s.net && m2 in s.net && m1.src == m2.src && m1.dst == m2.dst
         && m1.seqno == m2.seqno) ==> m1 == m2)
  // ownership: a key is in at most one host
  && (forall h1: Node, h2: Node, k: Key :: k in s.hosts[h1] && k in s.hosts[h2] ==> h1 == h2)
  // ownership: the key of a live message is in no host
  && (forall m, h: Node :: Live(s, m) ==> m.key !in s.hosts[h])
  // ownership: two live messages never carry the same key
  && (forall m1, m2 :: Live(s, m1) && Live(s, m2) && m1.key == m2.key ==> m1 == m2)
}

// MILESTONE (optional: change or delete)
/* SKELETON · InitInv (milestone)
  1. With the right Inv this needs no step: net is empty, every counter is 0, and the host
     maps are literals, so the verifier checks each conjunct by itself.
  Checkpoint. A conjunct false at Init: "a postcondition could not be proved on this return
  path", related locations ensures Inv(s) and "this proposition could not be proved" at that
  conjunct.
*/
lemma InitInv(s: State)
  requires Init(s)
  ensures Inv(s)
{
}

// MILESTONE (optional: change or delete)
/* SKELETON · InvStep (milestone)
  1. Split Next into its steps and name each step's parameters with :|, as in M127. Put and
     Get need nothing more (Get changes nothing; Put changes one value, no key).              R4
  2. Delegate and Receive: give each its own lemma, InvDelegate(s, s', h, k, dst) and
     InvReceive(s, s', m), requires Inv(s) and the step, ensures Inv(s'), and call it in its
     branch. With the right Inv both bodies are empty. One proof for all four steps takes
     nearly all of the learner limit (it may run out with your Inv); per-step lemmas are
     fast, and each error names the step that breaks a conjunct.                              R4
  Checkpoints. Without the conjunct that bounds every seqno by its pair's send counter: two
  errors, "a postcondition could not be proved on this return path" in InvDelegate (related
  location: the pair-and-seqno conjunct, since the new Shard could repeat an old seqno) and
  in InvReceive (related location: the receive-counter conjunct).
*/
lemma InvStep(s: State, s': State, l: Label)
  requires Inv(s) && Next(s, s', l)
  ensures Inv(s')
{
  // WHY: one proof for all four steps nearly exhausts the resource limit; one lemma per step
  // keeps each proof small (Put and Get need none)
  if exists h: Node, k: Key, dst: Node :: Delegate(s, s', h, k, dst) {
    var h: Node, k: Key, dst: Node :| Delegate(s, s', h, k, dst);
    InvDelegate(s, s', h, k, dst);
  } else if exists m: Msg :: Receive(s, s', m) {
    var m: Msg :| Receive(s, s', m);
    InvReceive(s, s', m);
  }
}

lemma InvDelegate(s: State, s': State, h: Node, k: Key, dst: Node)
  requires Inv(s) && Delegate(s, s', h, k, dst)
  ensures Inv(s')
{
}

lemma InvReceive(s: State, s': State, m: Msg)
  requires Inv(s) && Receive(s, s', m)
  ensures Inv(s')
{
}

// MILESTONE (optional: change or delete)
/* SKELETON · ValueAtHost (milestone)
  1. ValueOf(s, k) first asks "exists h: Node :: At(s, h, k)". The verifier never invents h,
     and nothing here mentions At: mention it at your h.                                      R1
  2. Then the :| picks some h' with At(s, h', k), and the host-against-host conjunct of Inv
     makes h' == h. No step.
  Checkpoint. An empty body: "a postcondition could not be proved on this return path",
  related location ensures ValueOf(s, k) == s.hosts[h][k].
*/
lemma ValueAtHost(s: State, h: Node, k: Key)
  requires Inv(s) && WF(s) && k in s.hosts[h]
  ensures ValueOf(s, k) == s.hosts[h][k]
{
  // WHY: the verifier tries only terms already in the proof as witnesses for ValueOf's exists
  assert At(s, h, k);
}

// MILESTONE (optional: change or delete)
/* SKELETON · StepRefines (milestone)
  1. Inv(s') from InvStep: the frame lemma of step 4 needs Inv at both states.
  2. Split Next as in InvStep, naming each step's parameters with :|. Get: ValueAtHost at
     (s, h, l.key) gives Abs(s)'s value at l.key, the value Get answers.                      R1
  3. Put, Delegate, Receive: SpecNext asks Abs(s') == Abs(s)[l.key := l.val] for Put and
     Abs(s') == Abs(s) for the other two. Abs is a map comprehension, and two of them are
     equal when their values agree at every key: a forall statement over k: Key whose ensures
     is ValueOf(s', k) == the right-hand map's value at k. SpecNext then needs no step.       R3
  4. Its body has two cases. The key the step moved: ValueAtHost at the state where a host
     has it (s' after Put and Receive, s before Delegate); its live-message side follows from
     Inv. (Once all else is in place Delegate's call can go, as the step names h's entry, but
     that case then breaks when other parts of the lemma change: keep it.) Every other key:
     the same hosts have it with the same values, and the same live messages carry it. Write
     a frame lemma ValueFrame(s, s', k) that says so in its requires (with Inv at both
     states) and ensures ValueOf(s', k) == ValueOf(s, k); its body is empty. Call it.     R2, W1
       Phrase its host requires with At, the predicate ValueOf's exists and :| use, not with
       At's body k in s.hosts[h] (as Same uses On, R2). The value clause reads s'.hosts[h][k],
       so its guard must give k in s'.hosts[h] as well: At(s, h, k) ==> At(s', h, k) && ….
  Checkpoints. Without step 1: "Verification out of resource (StepRefines)"; the same for the
  Put case without its forall statement. The Get branch with only its :| line: "a
  postcondition could not be proved on this return path" at its else if line, related
  locations ensures SpecNext(…) and k in a && a[k] == v && a' == a in SpecNext. In the Put
  case, without the frame lemma call or without the ValueAtHost call: "possible violation of
  postcondition of forall statement" at the forall's ensures; the same in the Receive case
  without its ValueAtHost call. ValueFrame with both host requires written as k in
  s.hosts[h] and k in s'.hosts[h]: one error, "a postcondition could not be proved on this
  return path", related location its ensures ValueOf(s', k) == ValueOf(s, k). The value
  clause guarded by At(s, h, k) alone: one error, "element might not be in domain", at
  s'.hosts[h][k] in that requires.
*/
lemma StepRefines(s: State, s': State, l: Label)
  requires Inv(s) && Next(s, s', l)
  ensures SpecNext(Abs(s), Abs(s'), l)
{
  InvStep(s, s', l);
  if exists h: Node :: Put(s, s', h, l) {
    var h: Node :| Put(s, s', h, l);
    // WHY: two maps are equal when they agree at every key; the forall proves one key at a time
    forall k: Key ensures ValueOf(s', k) == Abs(s)[l.key := l.val][k] {
      if k == l.key {
        ValueAtHost(s', h, k);
      } else {
        ValueFrame(s, s', k);
      }
    }
  } else if exists h: Node :: Get(s, s', h, l) {
    var h: Node :| Get(s, s', h, l);
    ValueAtHost(s, h, l.key);
  } else if exists h: Node, k: Key, dst: Node :: Delegate(s, s', h, k, dst) {
    var h: Node, k: Key, dst: Node :| Delegate(s, s', h, k, dst);
    forall k': Key ensures ValueOf(s', k') == ValueOf(s, k') {
      if k' == k {
        // WHY: pins the moved key's pick in s; the complete proof happens to verify without
        // it, but the case then breaks as soon as anything else in this lemma changes
        ValueAtHost(s, h, k);
      } else {
        ValueFrame(s, s', k');
      }
    }
  } else {
    var m: Msg :| Receive(s, s', m);
    forall k: Key ensures ValueOf(s', k) == ValueOf(s, k) {
      if k == m.key {
        ValueAtHost(s', m.dst, k);
      } else {
        ValueFrame(s, s', k);
      }
    }
  }
}

// A key whose hosts, values and live messages are the same in s and s' keeps its value: with
// one owner in each state, the two :| picks in ValueOf are the same owner.
lemma ValueFrame(s: State, s': State, k: Key)
  requires Inv(s) && Inv(s')
  requires forall h: Node :: At(s', h, k) <==> At(s, h, k)
  requires forall h: Node :: At(s, h, k) ==> At(s', h, k) && s'.hosts[h][k] == s.hosts[h][k]
  requires forall m :: Live(s', m) && m.key == k <==> Live(s, m) && m.key == k
  ensures ValueOf(s', k) == ValueOf(s, k)
{
}

lemma InvAt(b: seq<State>, ls: seq<Label>, i: int)
  requires IsBehavior(b, ls) && 0 <= i < |b|
  ensures Inv(b[i])
{
  if i == 0 {
    InitInv(b[0]);
  } else {
    InvAt(b, ls, i - 1);
    InvStep(b[i - 1], b[i], ls[i - 1]);
  }
}

/* SKELETON · Refinement
  1. Inv at every state of a behavior: a helper InvAt(b, ls, i) with requires IsBehavior(b,
     ls) and 0 <= i < |b|, ensures Inv(b[i]), by induction on i as in E108: InitInv at 0,
     else InvAt at i - 1 and then InvStep at the step before b[i].
  2. SpecInit(Abs(b[0])) needs no step: Init's host maps are literals.
  3. A forall statement over 0 <= i < |ls| whose ensures is the SpecNext fact at i, with
     InvAt at i and then StepRefines at step i in its body.
  Checkpoints. An empty body: one error, "a postcondition could not be proved on this return
  path", related location the forall in the second ensures. Without the InvAt call: "a
  precondition for this call could not be proved" at the StepRefines call (related location
  requires Inv(s) && Next(s, s', l)), once for each conjunct of Inv that the verifier cannot
  prove from nothing (five with the solution's Inv).
*/

// BEGIN SPEC
lemma Refinement(b: seq<State>, ls: seq<Label>)
  requires IsBehavior(b, ls)
  ensures SpecInit(Abs(b[0]))
  ensures forall i :: 0 <= i < |ls| ==> SpecNext(Abs(b[i]), Abs(b[i + 1]), ls[i])
// END SPEC
{
  forall i | 0 <= i < |ls|
    ensures SpecNext(Abs(b[i]), Abs(b[i + 1]), ls[i])
  {
    InvAt(b, ls, i);
    StepRefines(b[i], b[i + 1], ls[i]);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Write Inv first and test it on InitInv and InvStep: an error there names the conjunct that
    Init breaks, or that a step breaks because another conjunct is missing (R4). Then pin
    ValueOf's :| at a host (R1), and prove each Abs equation key by key (R3), with ValueAtHost
    for the moved key and a frame lemma for the others (R2), as W1 does for a cloakroom.
H2. Inv: WF; every message's seqno is below sent[src][dst]; recvd[b][a] <= sent[a][b]; src, dst
    and seqno together name one message; a key is in at most one host; a live message's key is
    in no host; two live messages with the same key are the same message. InvStep: one lemma
    each for Delegate and Receive. ValueAtHost: one assert. ValueFrame: Inv at both states, and
    the other requires written with At and Live, as Same uses On. StepRefines: InvStep, then per
    case a forall over the keys. Refinement: InvAt (E108), then a forall statement calling InvAt
    and StepRefines.
H3. Inv:  forall m :: m in s.net ==> m.seqno < s.sent[m.src][m.dst]
          forall a: Node, b: Node :: s.recvd[b][a] <= s.sent[a][b]
          forall m1, m2 :: (m1 in s.net && m2 in s.net && m1.src == m2.src && m1.dst == m2.dst
                            && m1.seqno == m2.seqno) ==> m1 == m2
          forall h1: Node, h2: Node, k: Key :: k in s.hosts[h1] && k in s.hosts[h2] ==> h1 == h2
          forall m, h: Node :: Live(s, m) ==> m.key !in s.hosts[h]
          forall m1, m2 :: Live(s, m1) && Live(s, m2) && m1.key == m2.key ==> m1 == m2
    ValueAtHost:  assert At(s, h, k);
    ValueFrame:   requires Inv(s) && Inv(s')
                  requires forall h: Node :: At(s', h, k) <==> At(s, h, k)
                  requires forall h: Node :: At(s, h, k) ==>
                             At(s', h, k) && s'.hosts[h][k] == s.hosts[h][k]
                  requires forall m :: Live(s', m) && m.key == k <==> Live(s, m) && m.key == k
    Put case:     forall k: Key ensures ValueOf(s', k) == Abs(s)[l.key := l.val][k] {
                    if k == l.key { ValueAtHost(s', h, k); } else { ValueFrame(s, s', k); }
                  }
*/
