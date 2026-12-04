# Dafny 11 · Distributed protocols

Catalog section for `dafny/medium|hard/11_distributed_protocols/` (warm-ups in `dafny/easy/`). Part of `plan/BUILD_SPEC.md`; index and change log in [`../dafny.md`](../dafny.md). Source: catalog run, reviewed.

## Topic conventions

**Topic conventions** (from the pilot: E108, E109, E110, M127; the learner solved M127 in 4 runs with no hints)

- **Precedence:** BUILD_SPEC §3.7 overrides this file's Modeling rules wherever the two differ. **Medium:** `Inv` is a frozen spec predicate, with a comment on each conjunct. The learner proves `InitInv` and `InvStep`, and also `InvSafe` unless it is given. Ignore the catalog's "learner writes Inv's body / conjuncts in words in the SKELETON / formula in H3" for mediums. **Hard:** `Inv` sits outside the spec as `true // TODO` (§3.7, not `false`). Its milestones are the three obligations.
- **Layout:** each problem has four files in `dafny/easy/E1xx_<slug>/` or `dafny/medium|hard/11_distributed_protocols/<ID>_<slug>/`: `problem.dfy`, `solution.dfy`, `guide.dfy`, `cheatsheet.md`.
  - No module and no imports in problem/solution. The guide is `module <ID>Guide { … }`.
  - Header line: `// ID | Title | time | tags`, then GOAL, then GUIDE (entries list), then `// BEGIN SPEC … // END SPEC` around each frozen region.
  - `/* SKELETON · Lemma */` goes before each lemma with a hole. HINTS H1–H3 go after the spoiler rule. The solution carries `// WHY:` comments.
  - The cheatsheet links `ANNOTATION_EFFECTS.md` at `../../` (easy) or `../../../` (medium/hard).
- **Shared names, repeated verbatim:**
  - `const N := 3`, `type Node = i: int | 0 <= i < N`, `ghost predicate WF(s)` (every per-node seq has length N).
  - Epoch lock (E109, M127; reuse in M128/M129): `datatype Msg = Grant(dst: Node, epoch: nat)`, `datatype State = State(held: seq<bool>, epoch: seq<nat>, net: set<Msg>)`, `Init` (`[true, false, false]`, `[1, 0, 0]`, `{}`), `Release(s, s', i, j)`, `Accept(s, s', m)`, `Safety`, `datatype Loc = HeldBy(node: Node) | InFlight(grant: Msg)`, `LockAt(s, e, loc)`, `Inv(s) = exists e: nat, loc: Loc :: LockAt(s, e, loc)`.
  - Quorums: `IsMajority(q) = 2 * |q| > N` and `lemma SubsetCard<T>(a, b) requires a <= b ensures |a| <= |b|` (M135 reuses both). `QuorumsIntersect(q1, q2) returns (n: Node)`.
  - Obligations: `InitInv`, `InvStep`, `InvSafe`. Behaviors: `IsBehavior(b)`, `BehaviorSafe` (E108 only).
- **Step shape:** `ghost predicate Step(s: State, s': State, params…) { && WF(s) && guard && s' == s.(f := …) }`. Next is `|| (exists i: Node, j: Node :: StepA(s, s', i, j)) || (exists m: Msg :: StepB(s, s', m))`, with every bound variable typed. Safety includes `WF(s)`.
- **Channel model:** say it in the GOAL in words: "net is the set of every message ever sent: a send adds to it and a receive never removes, so messages may be lost (never received), duplicated (received again) or reordered." Write sends as `net + {Msg(...)}` and receives as `m in s.net`.
  - No crash step: crash-stop means a node stops stepping.
  - No leakage model in this topic.
- **Frozen medium Inv shape:** a plain conjunction makes every lemma verify with an empty body (probe p01), which leaves no work. So freeze `Inv` as an `exists` over a named per-witness predicate (like `LockAt`), one conjunct per line, each with a `//` comment naming its role. A wrong witness then reports "assertion might not hold" once per failing conjunct, with that conjunct as the related location.
  - Measured on M127: `InvSafe` verifies with an empty body. Once `assert LockAt(s', e', loc')` is in the proof, every conjunct closes with no further help.
- **InvStep proof pattern (M127, W1):**
  - `var e: nat, loc: Loc :| LockAt(s, e, loc);`
  - then `if exists i: Node, j: Node :: Release(s, s', i, j) { var i: Node, j: Node :| …; assert LockAt(s', …); } else { var m: Msg :| Accept(s, s', m); assert LockAt(s', …); }`
  - A missing witness is reported at the `if` line or the `} else {` line, with the related location `Inv`'s exists line.
- **Measured traps:**
  - An untyped `var e, loc :|` makes `e` an int (3 "subset constraints of 'nat'" errors plus 2 assertion errors in M127).
  - One combined `:|` over `Release(..) || Accept(..)` fails the Accept branch with 3 assertion errors.
  - `:|` before the split: "cannot establish the existence of LHS values".
  - A `forall` statement without `ensures`: two warnings, and warnings fail the check.
  - Set sizes: `|a + b| + |a * b| == |a| + |b|` is automatic. Subset to cardinality is not (call `SubsetCard` on the union, not on each quorum). A literal's size (`|{0, 1, 2}| == 3`) is known.
  - CTI (E109): assert the step at concrete params, the breaking entries, and the whole `ensures` body. Datatype literals equal `s.(f := v)` updates with no step.
  - Opaque `Inv` (E108): only the given lemmas give facts.
- **SKELETON style:**
  - Numbered steps, each ending with right-aligned entry refs (`R1, W1`). Sub-cases go on indented lines.
  - Medium steps may ask one open question ("where is the lock now, at which epoch?"). The learner found that fair.
  - A `Checkpoints.` paragraph quotes Dafny's exact message, where it is reported, the related location, and the error count. Each was re-measured and matched exactly. Measure against the solution, never against the stub.
- **Guide placeholders: never nodes, locks, epochs, networks or quorums.**
  - E108: counter run `seq<int>`, `Up2`, opaque `Even` with `EvenZero`/`EvenPlus2`/`EvenNotOne`.
  - E109: id allocator `Pool(next, used)`, `Grab`, `Step`, `Distinct`.
  - E110: `Seat` 0..4, `CardMono`.
  - M127: `Pair(x, y)`, `Half(p, k)`, `EvenInv`, `Add(p, p', d)`, `Reset`, `Step`.
  - Later guides pick new toy machines of the same size: a two-step machine with one parameterised step, and an `exists`-invariant.
- **Learner confusion to avoid:** `tools/check-file` refuses any file other than `problem.dfy`/`guide.dfy` ("not a problem file"). Do not tell learners to check scratch copies with it. Phrase checkpoints as "edit problem.dfy temporarily, run `./check dafny <ID>`, revert", or say how to call the pinned dafny binary under `.toolchain/dafny`.
- **Timing:** the medium's time of 8–12 min held (the learner estimated 10–15). Keep each medium to about two new witness or step ideas.


**Scope:** Dafny 11 teaches IronFleet-style safety proofs of message-passing protocols. A protocol is a ghost state machine (Init, named steps, Next) over an explicit, frozen channel model. The learner writes inductive invariants, finds counterexamples to induction, does quorum and cardinality reasoning, uses ghost history (event logs, op sets, recorded quorums, real-time floors), and refines protocols to frozen spec state machines through an abstraction function with stuttering. Boundaries: link-layer and transport protocols (alternating bit, Go-Back-N, TCP, routing) belong to 12_network_protocols, cache coherence to 10_computer_architecture, locking/MVCC/WAL to 14_transactions, Dafny `refines`/abstract modules to 09_refinement, and liveness and temporal logic to Lean only.

**Libraries and features:** Dafny 4.11.0 core only, no standard library. Uses datatypes and datatype update `s.(f := e)` (nested: `s.r[i := s.r[i].(adds := ...)]`); `ghost predicate` / `ghost function` for Init, steps, Next, Inv and Safety; `const N := 3` with the subset type `type Node = i: int | 0 <= i < N`; a `Constants` datatype for general N; datatype fields marked `ghost` (allowed; optional since all protocol code is ghost); the collections set<Msg> (network), multiset<Msg> (exactly-once channel), seq<seq<Msg>> (FIFO channels), nat counters per directed pair (counting channel), seq<T> (local state per node), map<K,V> (votes, shards, recorded quorums) and sets of tuples. Also `:|` (in lemmas and ghost functions), `exists` witnesses with typed bound variables, the forall statement, `{:induction false}`, `least predicate` / `least lemma` (happens-before closure), set comprehensions with a membership guard, seq prefix `<=`, map `+`, `m - {k}` and `!!`, and `seq(N, i requires 0 <= i < N => e)`.

**Modeling rules** (every problem in this topic states these):

- State machines: each problem freezes `datatype State` (plus `Msg`, and `Constants` for general N), `ghost predicate Init(s)`, one named `ghost predicate` per step with explicit parameters (node, message, quorum), and `Next(s, s') = (exists params :: StepA(s, s', params)) || ...`. Everything protocol-level is ghost. A step is atomic: a node consumes at most one message, updates its local state and sends messages, all in one step.
- Default channel model, stated in every GOAL: `net: set<Msg>` holds every message ever sent. Send is `net + {m}`. Receive has the precondition `m in s.net` and never removes. This one model covers loss (never received), duplication (received again) and reordering (any element). Other channels only where a problem names them: exactly-once unordered = `multiset<Msg>`, receive removes one copy; FIFO = `seq<Msg>` per directed channel, receive takes the head, send appends; counting channel = nat in-flight counters per directed pair, receive decrements.
- Nodes are ids 0 <= i < N. Fixed instances use `const N := 3` and `type Node = i: int | 0 <= i < N`. General-N versions use `datatype Constants(n: nat, ...)` with `WF(c)` requiring `n >= 1`, and every per-node `seq` has length `c.n` (stated in a WF predicate that Init and every step require). Rings use a linear successor `Succ(i) = if i + 1 == n then 0 else i + 1` and a linear distance (no `%`).
- Failures: crash-stop only. A crashed node simply takes no further steps, so safety proofs need no crash step. No Byzantine behaviour. No recovery unless the problem freezes which fields are persistent. Timeouts are nondeterministic steps that are enabled whenever their guard holds. There are no clocks.
- Time: no real time. Logical clocks, epochs, terms, ballots, versions and sequence numbers are `nat` counters. Real-time order between operations (a read that starts after a write completes) is captured by a frozen ghost snapshot taken by the starting step. Integers only, never `real`.
- Safety only, no liveness or fairness. The standard obligations are `InitInv` (Init ==> Inv), `InvStep` (Inv && Next ==> Inv'), `InvSafe` (Inv ==> Safety) and, where stated, a behavior lemma over `seq<State>` (`IsBehavior(b)`: |b| >= 1, Init(b[0]) and Next between consecutive states). Refinement: a frozen spec machine, a learner-written `Abs`, and `Next ==> SpecNext(Abs(s), Abs(s')) || Abs(s) == Abs(s')` (stutter; labelled steps must match labels, Internal steps stutter), plus frozen pinning lemmas that tie Abs to the concrete state so a constant Abs cannot pass.
- Frozen vs learner: State, Msg, Init, steps, Next, Safety, the spec machine and any ghost history fields (event logs, vote sets, op sets, recorded quorums, read floors, per-message ghost tags and snapshots) are frozen and updated by the frozen steps. The learner never adds state fields. The learner writes Inv's body (signature frozen; `false // TODO` stub), Abs bodies, lemma bodies and any helper lemmas. InitInv rules out Inv = false and InvSafe rules out Inv = true. Medium: the SKELETON lists Inv's conjuncts in words with their shape (the exact formula is in HINTS H3). Hard: the learner designs Inv, with 2-5 optional milestones.
- Stub vacuity (probe r03): with the stub `Inv = false`, empty-body InvStep / per-step / InvSafe lemmas verify vacuously and only InitInv fails. The file still fails as a stub, but SKELETON checkpoints and guide experiments must be measured against the solution's Inv, never against the stub.
- Quantifier discipline (Dafny 4.11 turns warnings into a failing exit code 2): never write `set i | 0 <= i < n` or `set n: Node | true` (no trigger). Use a recursive `Range(n)` or a literal `{0, 1, 2}`. Put a `forall` that sits inside an `exists` or a `:|` into a named ghost predicate (for example `Elected(s, q, c, t)`, `AckedBy(s, q, k)`), because an inline one can crash Boogie. Type every bound variable that flows into a `nat` or `Node` constructor field (`exists va: nat`, `forall r: nat, a: Node`), or the predicate fails well-formedness ('value does not satisfy the subset constraints of nat'). Prefer per-step lemmas: a monolithic InvStep can run out of resource.

| ID | Title | Tier | Time | Was |
|---|---|---|---|---|
| E108 | Safe on every behavior | easy | 2-3 min |  |
| E109 | Safety is not inductive | easy | 3 min |  |
| E110 | Two majorities of three meet | easy | 3 min |  |
| M127 | Epoch lock server | medium | 8-12 min |  |
| M128 | The channel model decides safety | medium | 15-20 min |  |
| M129 | Lock server refines one lock | medium | 10-15 min |  |
| M130 | Two-phase commit | medium | 15-20 min |  |
| M131 | Chang-Roberts on a 3-ring | medium | 15-20 min |  |
| M132 | Lamport clocks respect happens-before | medium | 8-12 min |  |
| M133 | G-counter replicas never overcount | medium | 10-15 min |  |
| M134 | OR-set: unique tags and add-wins | medium | 8-12 min |  |
| M135 | Quorums intersect for any n | medium | 10-15 min |  |
| M136 | Raft-lite election safety | medium | 15-20 min |  |
| M137 | Quorum reads see completed writes | medium | 15-20 min |  |
| H073 | Paxos picks a safe value | hard | 15-20 min |  |
| H074 | Chang-Roberts for any ring size | hard | 45-75 min |  |
| H075 | 2PC with timeouts, any n | hard | 45-75 min |  |
| H076 | No false termination detection | hard | 45-90 min |  |
| H077 | Chain replication refines a register | hard | 60-90 min |  |
| H078 | Raft-lite log matching | hard | 75-120 min |  |
| H079 | Sharded KV store refines a map | hard | 75-120 min |  |
| H080 | Chandy-Lamport snapshot conserves money | hard | 90-120 min |  |
| H081 | Single-decree Paxos agreement | hard | 90-120 min |  |

#### E108 · Safe on every behavior

`behavior_safety_by_induction` · easy · 2-3 min

- **Spec:** A frozen centralized lock server (3 clients, server flag `free: bool`, held: seq<bool>; steps Acquire(i) when free, Release(i) when held[i]) comes with Inv, InitInv, InvStep and InvSafe already proved. Given the frozen `ghost predicate IsBehavior(b: seq<State>)` (|b| >= 1, Init(b[0]), Next(b[k], b[k+1]) for all 0 <= k < |b| - 1), prove `lemma {:induction false} BehaviorSafe(b) requires IsBehavior(b) ensures forall k :: 0 <= k < |b| ==> Safety(b[k])`.
- **Constructs:** behaviors as seq<State>, induction on the prefix b[..|b|-1], forall statement calling a lemma
- **Notes:** Introduces the topic's framework (Init/Next/Inv/Safety, behaviors). Uses a centralized lock, NOT the epoch lock, so it does not spoil the medium invariant. {:induction false} is needed or the stub could pass. Probe p09 (re-run): the empty stub fails, the 6-line recursion passes. This is the only problem with a behavior lemma; the mediums do not repeat it.

#### E109 · Safety is not inductive

`counterexample_to_induction` · easy · 3 min

- **Spec:** For the frozen epoch lock server (3 nodes, held: seq<bool>, epoch: seq<nat>, set network of Grant(dst: Node, epoch: nat); Release(i, j) by a holder i sets held[i] := false and sends Grant(j, epoch[i] + 1); Accept(m) when m in net and m.epoch > epoch[m.dst] sets held[m.dst] := true and epoch[m.dst] := m.epoch), prove `lemma SafetyNotInductive() ensures exists s, s' :: Safety(s) && Next(s, s') && !Safety(s')`, where Safety(s) is: at most one i with held[i].
- **Constructs:** existential witness with datatype literals (a counterexample to induction, CTI)
- **Notes:** Teaches why invariants need strengthening: Safety holds in s (one holder, but an unreachable stray Grant with a high epoch is in flight), yet Accept makes two holders. Trap (probe p14, re-run): assert each conjunct (Accept(..), Safety(s), Next(s, s'), !Safety(s')), and give the witnesses as typed Node vars (`var one: Node := 1`). NOTE line on the card: the witness need not be reachable.

#### E110 · Two majorities of three meet

`majority_quorums_three` · easy · 3 min

- **Spec:** With type Node = 0..2, prove `lemma QuorumsIntersect(q1: set<Node>, q2: set<Node>) requires |q1| >= 2 && |q2| >= 2 ensures exists n :: n in q1 && n in q2`. A proved `lemma SubsetCard<T>(a: set<T>, b: set<T>) requires a <= b ensures |a| <= |b|` is given outside the spec.
- **Constructs:** set cardinality (|a + b| + |a * b| == |a| + |b| is automatic), calling a given lemma, :| to produce the witness
- **Notes:** Quorum intersection is the fact behind Raft, ABD and Paxos later. Probe p02 (re-run): the literal `var all: set<Node> := {0, 1, 2}`, `q1 + q2 <= all`, SubsetCard(q1 + q2, all) and `var n :| n in q1 * q2` verifies; the empty stub fails. SubsetCard is not automatic, so it is given here and proved by the learner in the general-N medium.

#### M127 · Epoch lock server

`epoch_lock_server_invariant` · medium · 8-12 min

- **Spec:** The IronFleet lock protocol over a duplicating, lossy, reordering set network (3 nodes; the same frozen steps as the CTI warm-up; Init: node 0 holds with epoch 1, others epoch 0, net empty). The learner writes the body of the frozen `ghost predicate Inv(s)` (and may add helpers such as a MaxEpoch function) and proves InitInv, InvStep and InvSafe, where Safety is at most one holder.
- **Constructs:** inductive invariant over a message set, ghost helper function (max epoch), quantifiers over messages and nodes
- **Notes:** SKELETON gives the conjuncts in words: messages never exceed max epoch + 1; every message at or below the max epoch has already been absorbed (epoch[dst] >= m.epoch); a holder has the max epoch; while someone holds, no message is above the max; at most one message at max + 1; at most one holder. Probe p01 (re-run): with this Inv every lemma verifies with an EMPTY body, so the work is the invariant (the topic's core skill); time set accordingly. Checkpoint: dropping 'old messages absorbed' fails InvStep on Accept, which is exactly the CTI of the warm-up. BehaviorSafe removed (it duplicated the easy).

#### M128 · The channel model decides safety

`channel_models_token_passing` · medium · 15-20 min

- **Spec:** One naive token-passing lock (3 nodes, no epochs: a holder i sets held[i] := false and sends Token(j); a node receiving Token(j) sets held[j] := true), frozen twice. (A) Over an exactly-once unordered channel `net: multiset<Msg>`, where receive removes one copy: write Inv and prove mutual exclusion (at most one holder), with Inv built on the frozen recursive `CountTrue(held: seq<bool>): nat`, and prove the needed point-update lemma `CountTrue(h[i := v]) == CountTrue(h) - (if h[i] then 1 else 0) + (if v then 1 else 0)` ({:induction false}). (B) The same steps over the duplicating set channel: prove `exists b :: IsBehavior(b) && !MutualExclusion(b[|b| - 1])`.
- **Constructs:** multiset channel, counting function + point-update lemma by induction, behavior witness
- **Notes:** The topic's channel-model lesson: the same protocol is safe under exactly-once delivery (CountTrue(held) + |net| == 1) and unsafe once duplication is allowed (a 5-step trace: 0 passes to 1, 1 accepts, 1 passes to 2, 2 accepts, 1 re-accepts its old token). This motivates the epochs. Probes p07 and p08 (re-run): the witness needs a per-index forall statement and typed Node witnesses; multiset ops are automatic. SKELETON lists the five steps of the trace in words so part B stays within budget.

#### M129 · Lock server refines one lock

`lock_refines_atomic_lock` · medium · 10-15 min

- **Spec:** Same epoch lock protocol, with its Inv given and proved. Frozen spec machine: SpecState = Option<Node>; SpecInit = Some(0); SpecAcquire(i): None -> Some(i); SpecRelease(i): Some(i) -> None. The learner writes `ghost function Abs(s: State): Option<Node> requires Inv(s)` and proves RefinesInit (Init(s) ==> Abs(s) == Some(0)) and RefinesStep (Inv(s) && Next(s, s') ==> SpecNext(Abs(s), Abs(s')) || Abs(s) == Abs(s')). Frozen pinning lemmas AbsHolder (Inv(s) && held[i] ==> Abs(s) == Some(i)) and AbsFree (Inv(s) && no holder ==> Abs(s) == None) must also be proved, so a constant Abs fails.
- **Constructs:** abstraction function with let-such-that :|, stuttering refinement, existential spec-step witness
- **Notes:** The first refinement problem. Release maps to SpecRelease, Accept of the live grant maps to SpecAcquire(dst), and Accept of a stale grant is impossible under Inv. A grant in flight maps to None (the lock is free in the spec). Probe p08: `:|` in a ghost function is accepted. The learner must supply the spec-step parameter explicitly (assert SpecAcquire(Abs(s), Abs(s'), m.dst)).

#### M130 · Two-phase commit

`two_phase_commit_three` · medium · 15-20 min

- **Spec:** A coordinator and 3 participants with frozen preferences prefs: seq<Vote> (Yes | No) over the set network. Steps: CoordStart sends VoteReq; PartVote(i) after VoteReq sends VoteMsg(i, prefs[i]) (a No voter also sets partDec[i] := Some(Abort)); CoordRecv(VoteMsg) records coordVotes[i]; CoordDecide (Commit iff all 3 recorded votes are Yes; Abort if any recorded No) sets coordDec and sends Decision; PartLearn(Decision) sets partDec[i]. Safety: all decisions (participants and coordinator) agree; coordDec or any partDec == Some(Commit) ==> every pref is Yes; == Some(Abort) ==> some pref is No. The learner writes Inv and proves InitInv, per-step lemmas, InvStep and InvSafe.
- **Constructs:** invariant over map + set network, per-step lemmas, Option<Decision> case analysis
- **Notes:** SKELETON conjuncts: recorded votes equal prefs; vote messages are truthful; decision messages match coordDec; coordDec == Commit ==> all prefs Yes; a participant decision agrees with coordDec when both exist; an Abort the coordinator did not decide was a No voter's own. Probe p05: the empty InvStep fails on PartVote. Trap (probe p06): `o.Some? && o != Some(Commit)` does not give `o == Some(Abort)` without `assert o.val != Commit`, so put it in NOTE. Blocking and liveness are out of scope (crash = no steps).

#### M131 · Chang-Roberts on a 3-ring

`chang_roberts_ring_three` · medium · 15-20 min

- **Spec:** 3 nodes on a unidirectional ring (frozen Succ) with distinct ids (frozen WF), over the set network of Msg(id, dst). Steps: Start(i) sends Msg(ids[i], Succ(i)); Forward(m) sends Msg(m.id, Succ(m.dst)) when m.id > ids[m.dst]; Elect(m) sets leader[m.dst] when m.id == ids[m.dst]. Safety: at most one leader, and every leader's id is >= every id. The learner writes Inv using the frozen `Between(a, b, c)` and proves per-step lemmas, InvStep and InvSafe.
- **Constructs:** invariant with a ring 'between' relation, per-step lemmas, witness via :| (the message's owner), distinctness of ids
- **Notes:** SKELETON conjuncts: every message carries some node's id; every node strictly between that id's owner and the message's destination has a smaller id; every leader's id is maximal. Probe p10 (re-run, '14 verified, 0 errors'): the monolithic empty InvStep runs out of resource; per-step lemmas pass (Elect needs `var o: Node :| s.ids[o] == m.id; assert o == m.dst;`). Message duplication is harmless here, worth a line in the guide.

#### M132 · Lamport clocks respect happens-before

`lamport_clock_condition` · medium · 8-12 min

- **Spec:** 3 nodes with clock: seq<nat>, set network of Msg(ts: nat, sendEv: nat), and a frozen ghost event log: seq<Event(node: Node, ts: nat, recvOf: int)> (recvOf == -1 for local and send events). Steps: Local(i) and Send(i) set clock[i] := clock[i] + 1 and append an event with that ts (Send also puts Msg(ts, index of the new event) in net); Receive(i, m) with m in net sets clock[i] := max(clock[i], m.ts) + 1 and appends an event with recvOf = m.sendEv. The frozen `Edge(log, a, b)` is 0 <= a < b < |log| && (same node || log[b].recvOf == a), and HB is the frozen `least predicate` transitive closure of Edge. The learner writes Inv and proves InitInv, the per-step lemmas, and the clock condition `Inv(s) && HB(s.log, a, b) ==> s.log[a].ts < s.log[b].ts` (as a `least lemma` or via one).
- **Constructs:** ghost history variable (event log), least predicate + least lemma, max update
- **Notes:** SKELETON conjuncts by role: every logged event's ts <= its node's current clock; every message names a logged event and carries that event's ts; a receive event points to an earlier index; every Edge increases ts. Probes r01/r02: with that Inv the three step lemmas and the least lemma all verify with EMPTY bodies, so the medium is writing the invariant (retiered from 15-20 to 8-12 min). Checkpoint to measure: dropping 'message carries its send event's ts' fails ReceiveStep. Clock condition only (not its converse, which Lamport clocks do not satisfy; say so on the card).

#### M133 · G-counter replicas never overcount

`g_counter_replicas` · medium · 10-15 min

- **Spec:** A state-based G-counter CRDT on 3 replicas. v: seq<GC>, where `type GC = x: seq<nat> | |x| == 3`. Steps: Increment(i) adds 1 to v[i][i]; Send(i) puts the snapshot v[i] into the set network; Merge(i, m) with m in net sets v[i] := pointwise max(v[i], m). Truth(s) = [v[0][0], v[1][1], v[2][2]]. Prove (S1) for every replica i, Sum(v[i]) <= Sum(Truth(s)), via the learner's Inv and a learner-proved `{:induction false}` lemma SumMono (pointwise <= implies Sum <=); and (S2) as a frozen two-state lemma, every step is monotone: v[i] <= v'[i] pointwise for every i.
- **Constructs:** CRDT state machine with a snapshot network, pointwise order invariant, Sum monotonicity by induction
- **Notes:** SKELETON conjunct: every replica vector and every message is pointwise <= Truth. Probe p12 (re-run): the merge semilattice laws are automatic, so they are NOT asked; SumMono is not automatic. Duplicated or reordered snapshots are harmless because merge is idempotent and commutative (say so on the card).

#### M134 · OR-set: unique tags and add-wins

`or_set_add_wins` · medium · 8-12 min

- **Spec:** A state-based OR-set on 3 replicas. Each replica holds Rep(adds, rems: set<(Elem, Tag)>) with Tag = (Node, nat); ctr: seq<nat>. Steps: Add(i, x) adds (x, (i, ctr[i])) and increments ctr[i]; Remove(i, x) moves exactly the (x, t) currently in adds[i] into rems[i]; Send(i) puts Msg(r[i], D[i]) in the set network; Merge(i, m) unions componentwise. Frozen ghost: delivered-op sets D: seq<set<Op>> with Op = AddOp(x, t) | RemOp(x, obs: set<Tag>), the per-message op set, and issued: map<Tag, Elem> (written by Add). Frozen Eval(D) = Rep(Adds(D), Rems(D)) and Lookup(p) = set e | e in p.adds && e !in p.rems :: e.0. Prove (S1) convergence: D[i] == D[k] ==> Lookup(r[i]) == Lookup(r[k]); (S2) add-wins: AddOp(x, t) in D[i] and no RemOp(x, obs) in D[i] has t in obs ==> x in Lookup(r[i]); (S3) unique tags: AddOp(x, t) and AddOp(y, t) in any two histories (any D[i] or message op set) ==> x == y.
- **Constructs:** ghost op history, abstraction state == Eval(ops) over set comprehensions, freshness invariant for tags, set-comprehension membership witness
- **Notes:** SKELETON conjuncts: each replica's state equals Eval(D[i]) and each message's state equals Eval of its op set; every AddOp(x, (j, c)) in any history has (j, c) in issued with issued[(j, c)] == x; every issued tag (j, c) has c < ctr[j]. Probe r05: with the Eval conjuncts all four step lemmas verify with EMPTY bodies; AddWins needs the witness (assert (x, t) in Adds and !in Rems). Probe r04: Eval(D1 + D2) == Eval(D1) + Eval(D2) is automatic, so not asked. Reshaped from the draft by adding S3 (the reason tags carry the replica id and a counter) and retiered to 8-12 min. Distinct from the G-counter: non-monotone semantics (removal) and an observed-causality property, not a numeric bound.

#### M135 · Quorums intersect for any n

`quorum_intersection_general_n` · medium · 10-15 min

- **Spec:** With the frozen recursive `Range(n: nat): set<int>` (= {0..n-1}), prove `lemma {:induction false} RangeCard(n) ensures |Range(n)| == n`, `lemma SubsetCard<T>(a: set<T>, b: set<T>) requires a <= b ensures |a| <= |b|`, the flexible-quorum theorem `QuorumsIntersect(n, q1, q2) requires q1 <= Range(n) && q2 <= Range(n) && |q1| + |q2| > n ensures q1 * q2 != {}`, and the majority corollary (2|q1| > n and 2|q2| > n ==> q1 * q2 != {}).
- **Constructs:** induction over sets with :| element removal, set extensionality (Range(n) == Range(n-1) + {n-1}), union/intersection cardinality
- **Notes:** General-N version of the easy warm-up (flexible Paxos quorums |Q1| + |Q2| > n). Probes p02 and p03: SubsetCard and RangeCard each take about 3 lines; the empty SubsetCard fails (re-verified). Never `set i | 0 <= i < n` (trigger warning = failure, probe p04); Range must be recursive.

#### M136 · Raft-lite election safety

`raft_one_leader_per_term` · medium · 15-20 min

- **Spec:** 3 nodes; each has voted: map<Term, Node> (at most one vote per term). Steps: Campaign(c, t) sends RequestVote(c, t) for any term; GrantVote(v, m) records voted[v][m.term] := m.cand and sends Vote(v, m.cand, m.term) if m.term !in voted[v]; BecomeLeader(c, t, q) needs |q| >= 2 and Vote(v, c, t) in net for all v in q, and adds (c, t) to the ghost set leaders. Safety: two leaders with the same term are the same node. The learner writes Inv and proves InvStep and InvSafe, including the 3-node quorum intersection.
- **Constructs:** invariant with an existential quorum witness, named predicate Elected(s, q, c, t), quorum intersection, carrying a witness across a step
- **Notes:** SKELETON conjuncts: a Vote message matches the voter's recorded vote for that term; every leader has a quorum q with Elected(s, q, c, t). Shows that vote-once-per-term plus majorities alone carries election safety. Probe p11 (re-run): the inline forall inside :| crashes Dafny, so Elected must be named and frozen; the map-in-seq update needs a typed let. The InvStep and InvSafe stubs fail (p11c).

#### M137 · Quorum reads see completed writes

`quorum_register_reads_see_writes` · medium · 15-20 min

- **Spec:** An ABD-lite single-writer register on 3 replicas over the set network; versions are nat and rep: seq<nat> is each replica's stored version. Steps: WriteStart sends Write(wver + 1) and increments wver; ReplicaWrite(a, Write(k)) sets rep[a] := max(rep[a], k) and sends Ack(a, k); WriteDone(k, q) needs |q| >= 2, AckedBy(s, q, k) and k !in wq, records the frozen ghost wq[k] := q and maxDone := max(maxDone, k); ReadStart appends the ghost floor maxDone to floor and sends ReadReq(r) with r = old |floor|; ReplicaRead(a, ReadReq(r)) sends Reply(r, a, rep[a]); ReadDone(r, q, v) needs |q| >= 2, RepliedBy(s, r, q, v) (each a in q sent some Reply(r, a, va) with va <= v) and some a in q sent Reply(r, a, v), and adds (r, v) to the ghost results. Safety: every result (r, v) has r < |floor| and v >= floor[r] (a read that starts after write k completed returns a version >= k). The learner writes Inv and proves the step lemmas and InvSafe.
- **Constructs:** ghost real-time snapshot (read floor), recorded quorum in a ghost map, quorum intersection with a max over replies, named quorum predicates
- **Notes:** New entry (storage side of quorum systems; distinct from Raft's election quorum: here the proof uses the write quorum recorded at completion and the read floor recorded at start). SKELETON conjuncts: an Ack(a, k) implies rep[a] >= k; every recorded write quorum is a majority that acked; maxDone and every floor are 0 or recorded and floors <= maxDone; a Reply(r, a, va) from a member of floor[r]'s write quorum has va >= floor[r]; every ReadReq's r < |floor|; Safety. Probe r03b: verifies with ReadDoneStep ~6 lines (Quorums, two :| picks, typed `var va: nat :|`), the other step lemmas empty; r03c: empty ReadDoneStep fails. Trap from r03: type bound variables (`exists va: nat`, `forall r: nat`). Values are omitted (version only); the card says the value of version k is fixed by the single writer.

#### H073 · Paxos picks a safe value

`paxos_value_selection` · hard · 15-20 min

- **Spec:** Pure lemma, the heart of single-decree Paxos, for 3 acceptors. Inputs: votes: set<(Node, Ballot, Value)> and maxBal: seq<nat> with frozen History(votes, maxBal): |maxBal| == 3, one value per ballot, every vote's ballot <= its voter's maxBal, every vote (a, bb, w) is SafeAt(bb, w). Frozen: Blocks(a, bb, w) := maxBal[a] > bb && (a, bb, w) !in votes; NoneChoosable(bb, w) := every q with |q| >= 2 contains a blocker; SafeAt(b, v) := for all bb < b and w != v, NoneChoosable(bb, w); Picked(q, b, v) := no vote by a member of q has ballot < b, or some vote (a, k, v) with a in q and k < b has k >= every ballot < b voted by a member of q. Prove: History && |q| >= 2 && (forall a in q :: maxBal[a] >= b) && Picked(q, b, v) ==> SafeAt(b, v).
- **Constructs:** nested quantifiers with witnesses, case split on the highest reported ballot, quorum intersection, instantiating a hypothesis about an earlier vote
- **Notes:** Probe p15/p15b (re-run): definitions compile without trigger warnings, the stub fails, a ~25-line solution verifies. Three cases for a given bb < b and w != v: bb above the highest reported ballot k (q members did not vote at bb and maxBal >= b > bb, so they block), bb == k (one value per ballot, so q's voter at k blocks w), bb < k (SafeAt of the reported vote). SKELETON lists the three cases; upper end of the band. Reused as a milestone in the Paxos hard problem.

#### H074 · Chang-Roberts for any ring size

`chang_roberts_general_n` · hard · 45-75 min

- **Spec:** General-N Chang-Roberts. Frozen Constants(n, ids) with WF (n >= 1, |ids| == n, ids distinct), State(leader: seq<bool>, net: set<Msg(id, dst)>) with |leader| == n, linear Succ and Dist(c, a, b) = if b >= a then b - a else b + n - a, and the same Start/Forward/Elect steps as the 3-ring medium. Safety: at most one leader, and every leader's id is the maximum of ids. The learner designs Inv and proves InitInv, InvStep and InvSafe for all n.
- **Constructs:** quantified ring invariant over general n, linear ring distance, per-step lemmas, Constants/WF pattern
- **Milestones:**
  1. lemma DistSucc(c, o, d) requires WF(c) && 0 <= o < c.n && 0 <= d < c.n && Succ(c, d) != o ensures Dist(c, o, Succ(c, d)) == Dist(c, o, d) + 1
  2. ghost predicate MessageOk(c, s, m) (hole): what a message in flight guarantees about the ids it has passed; lemma ForwardKeepsMessageOk
  3. lemma ElectSeesMax: Inv(c, s) && Elect(c, s, s', m) ==> forall b :: 0 <= b < c.n ==> c.ids[b] <= m.id
  4. lemma InvSafe from 'leaders hold the max' and distinct ids
- **Notes:** Solution path (one line): Inv = every message carries some owner o's id, and every b with 0 < Dist(o, b) < Dist(o, m.dst) (every b != o when m.dst == o) has a smaller id, and leaders hold the max; Forward extends the passed range by one node via DistSucc. Probe p13: Dist/Succ lemmas are automatic (linear), so the work is the invariant. Never use `%`.

#### H075 · 2PC with timeouts, any n

`two_phase_commit_with_timeouts` · hard · 45-75 min

- **Spec:** General-N 2PC: Constants(n, prefs) with |prefs| == n >= 1. Frozen steps are the medium's (quantified over 0 <= i < n; CoordDecide Commits iff all n recorded votes are Yes), plus ParticipantTimeout(i) (a participant that has not voted sets partDec[i] := Some(Abort), sets the frozen ghost timedOut[i], and sends VoteMsg(i, No)) and CoordTimeout (an undecided coordinator may decide Abort at any time). A participant that voted Yes has no unilateral step. Safety: all decisions agree; Commit ==> every pref is Yes and no participant timed out; a participant Abort without a coordinator Abort ==> that participant never sent VoteMsg(i, Yes). The learner designs Inv.
- **Constructs:** invariant quantified over 0 <= i < c.n, map domains for recorded votes, timeout steps, Option case splits
- **Milestones:**
  1. lemma VoteMsgTruthful: Inv(c, s) && VoteMsg(i, Yes) in s.net ==> c.prefs[i] == Yes && !s.timedOut[i]
  2. lemma CommitMeansAllYes: Inv(c, s) && s.coordDec == Some(Commit) ==> forall i :: 0 <= i < c.n ==> i in s.coordVotes && s.coordVotes[i] == Yes
  3. per-step lemma for ParticipantTimeout (the case that shows why a Yes voter must not time out)
  4. lemma InvSafe
- **Notes:** Solution path (one line): the medium's conjuncts quantified over n, plus 'timedOut[i] ==> no VoteMsg(i, Yes) in net and partDec[i] == Some(Abort)' and 'coordDec == Commit ==> no participant timed out'. The guide can show that adding a timeout for Yes voters breaks InvStep (the blocking lesson). Trap: the Option<Decision> case split (probe p06). Distinct from the medium: timeouts, unilateral abort and general n.

#### H076 · No false termination detection

`dijkstra_scholten_termination` · hard · 45-90 min

- **Spec:** Dijkstra-Scholten on 3 nodes (root 0) over an exactly-once counting channel: work[i][j] and ack[i][j] are nat in-flight counts from i to j. Node state: active: seq<bool>, parent: seq<int> (-1 = disengaged; the root is always engaged), deficit: seq<nat>, plus frozen ghost rank: seq<nat> and nextRank: nat (attach order). Steps: SendWork(i, j) when active[i] (deficit[i] + 1, work[i][j] + 1); RecvWork(i, j) when work[j][i] > 0 (decrement; a disengaged non-root i attaches: parent[i] := j, rank[i] := nextRank, nextRank + 1; otherwise ack[i][j] + 1; either way active[i] := true); RecvAck(i, j) when ack[j][i] > 0 (decrement, deficit[i] - 1); GoPassive(i); Detach(i) when i is non-root, engaged, passive and deficit[i] == 0 (ack[i][parent[i]] + 1, parent[i] := -1); Announce when the root is passive with deficit 0 (terminated := true). Safety: terminated ==> every node is passive and every work count is 0. The learner designs Inv.
- **Constructs:** counting channel, deficit accounting invariant (sum of explicit terms), acyclicity via ghost ranks, minimal-element argument in a case analysis
- **Milestones:**
  1. lemma DeficitAccounting: Inv(s) ==> deficit[i] == Σ_j work[i][j] + Σ_j ack[j][i] + #{j : parent[j] == i} (three explicit terms per sum)
  2. lemma ParentEngagedLowerRank: Inv(s) && parent[i] != -1 ==> parent[i] is engaged and rank[parent[i]] < rank[i] (root rank 0)
  3. lemma RootAloneWhenIdle: Inv(s) && root passive && deficit[0] == 0 ==> no non-root node is engaged (take the engaged non-root of least rank: its parent must be the root, which then has a child)
  4. lemma InvSafe
- **Notes:** Moved from medium: six step kinds, 3x3 counters and the rank argument exceed 20 min, and it was never probed end to end. Solution path (one line): Inv = deficit accounting ∧ (active or deficit > 0 ==> engaged) ∧ parent engaged with lower rank ∧ ranks < nextRank ∧ (terminated ==> all passive, all non-root disengaged, all counts 0); the Announce step uses RootAloneWhenIdle. The counting channel is the only one in the topic. Pilot-time it first; fallback: give DeficitAccounting's statement as a frozen conjunct.

#### H077 · Chain replication refines a register

`chain_replication_register` · hard · 60-90 min

- **Spec:** Chain of 3 servers, head 0 -> 1 -> tail 2, over the set network. hist: seq<seq<Value>> holds the applied writes per server. Labelled steps: ClientWrite(v) appends v to hist[0] (label Submit(v)); Forward(j, k) for j in {0, 1} and k < |hist[j]| sends Fwd(j + 1, k, hist[j][k]) (Internal); Apply(m) appends m.val at m.dst only when m.idx == |hist[m.dst]| (label Commit at the tail, Internal at server 1); TailRead(v) with v == last of hist[2], or 0 if empty (label Read(v)). Frozen spec: SpecState(value, pending: seq<Value>), Init (0, []); Submit(v) appends v to pending; Commit pops pending[0] into value; Read(v) requires v == value. The learner writes Abs and Inv and proves label-matching refinement (Internal steps stutter).
- **Constructs:** labelled refinement with stuttering, seq prefix invariant (<=), message invariant, seq slicing lemmas
- **Milestones:**
  1. lemma FwdTruthful: Inv(s) && Fwd(d, k, v) in s.net ==> 1 <= d <= 2 && k < |s.hist[d - 1]| && s.hist[d - 1][k] == v
  2. lemma PrefixChain: Inv(s) ==> s.hist[2] <= s.hist[1] <= s.hist[0]
  3. lemma TailCommit: tail Apply maps to SpecCommit (needs hist[0][|t|..][1..] == hist[0][|t| + 1..])
  4. lemma RefinesStep (all labels)
- **Notes:** Solution path (one line): Abs(s) = (last of hist[2] or 0, hist[0][|hist[2]|..]); Inv = prefix chain ∧ Fwd truthful. The pending queue in the spec is what makes the refinement non-trivial (writes commit in submission order); without it any Commit value would pass. Probe p08: seq prefix `<=` is automatic.

#### H078 · Raft-lite log matching

`raft_log_matching` · hard · 75-120 min

- **Spec:** 3 nodes with logs: seq<seq<Term>> (an entry is its term), currentTerm: seq<nat>, leaderOf: map<Term, Node>, and frozen ghost leaderLog: map<Term, seq<Term>>. Election is abstracted: BecomeLeader(n, t) requires t !in leaderOf and t > currentTerm[n], sets currentTerm[n] := t, leaderOf[t] := n, leaderLog[t] := logs[n]. Append(n) when leaderOf[currentTerm[n]] == n appends currentTerm[n] to logs[n] and sets leaderLog[currentTerm[n]] := the new log. SendAE(n, prevIdx) by the leader n of t = currentTerm[n], prevIdx <= |logs[n]|, sends AE(t, prevIdx, prevTerm = logs[n][prevIdx - 1] or 0, entries = logs[n][prevIdx..], ghost snapshot = logs[n]). AcceptAE(f, m) when m in net, currentTerm[f] <= m.t, leaderOf[m.t] != f, prevIdx <= |logs[f]| and (prevIdx == 0 || logs[f][prevIdx - 1] == prevTerm): sets currentTerm[f] := m.t and logs[f] := logs[f][..prevIdx] + entries. Safety (log matching): for any nodes a, b and index i < both lengths, logs[a][i] == logs[b][i] ==> logs[a][..i + 1] == logs[b][..i + 1]. The learner designs Inv.
- **Constructs:** invariant over node logs and ghost message snapshots, seq prefix/slice reasoning, history variable leaderLog, consistency-check lemma
- **Milestones:**
  1. ghost predicate AgreesWithLeader(s, l) (hole): every entry l[i] == t has t in leaderLog, i < |leaderLog[t]| and l[..i + 1] == leaderLog[t][..i + 1]
  2. lemma ConsistencyCheck: AgreesWithLeader(s, l1) && AgreesWithLeader(s, l2) && p <= |l1|, |l2| && p > 0 && l1[p - 1] == l2[p - 1] ==> l1[..p] == l2[..p]
  3. lemma LeaderLogCurrent: Inv(s) && leaderOf[t] == n && currentTerm[n] == t ==> logs[n] == leaderLog[t]
  4. per-step lemma for AcceptAE
- **Notes:** Rewritten from the draft (whose solution path had a garbled conjunct and an unspecified step-down rule). Solution path (one line): Inv = AgreesWithLeader for every node log and every AE snapshot ∧ AE fields consistent with the snapshot (prevIdx <= |snapshot|, prevTerm, entries == snapshot[prevIdx..]) ∧ the current leader of t has logs[n] == leaderLog[t] ∧ every term in leaderOf's domain is in leaderLog's and vice versa; AcceptAE keeps AgreesWithLeader because ConsistencyCheck makes logs[f][..prevIdx] == snapshot[..prevIdx]; log matching then follows from AgreesWithLeader directly. One leader per term is a frozen precondition (the medium's theorem). Commitment and leader completeness are out of scope.

#### H079 · Sharded KV store refines a map

`sharded_kv_refines_map` · hard · 75-120 min

- **Spec:** An IronFleet SHT-lite with 3 hosts and the fixed key set Keys = {0, 1, 2, 3}; Init: host 0 owns all keys with value 0. hosts: seq<map<Key, Value>>. Delegate(src, dst, seqno, k, v) messages go over the duplicating set network with per-pair counters sent[src][dst] and recvd[dst][src]; Receive accepts only seqno == recvd[dst][src], then increments it (an exactly-once layer over duplication). Labelled steps: Put(h, k, v) and Get(h, k, v) when k in hosts[h] (Get requires hosts[h][k] == v); Delegate(h, k, dst) removes k from hosts[h] and sends with seqno sent[h][dst]++; Receive inserts the pair into hosts[dst]. Frozen spec: map<Key, Value> over Keys with Put and Get (Get(k, v) requires m[k] == v). The learner writes Abs and Inv and proves the refinement (Delegate and Receive stutter).
- **Constructs:** map union and key removal, ownership-uniqueness invariant, sequence-number dedup invariant, abstraction via :|
- **Milestones:**
  1. lemma SeqnoInv: no two distinct Delegate messages share (src, dst, seqno), and every seqno < sent[src][dst]
  2. ghost predicate OwnedOnce(s, k) (hole): key k is in exactly one host map or exactly one live message; lemma DelegatePreserves
  3. lemma AbsUnchangedByDelegateAndReceive (map extensionality)
  4. lemma PutGetRefine
- **Notes:** Solution path (one line): live := seqno >= recvd[dst][src]; Inv = seqno uniqueness ∧ every key owned exactly once (one host, or one live message, never both) ∧ Abs(s) = map k | k in Keys :: value at the unique owner. Probe p08: map `+`, `- {k}` and `!!` are automatic. Top of the band; the fixed 4-key universe keeps it within 2 h.

#### H080 · Chandy-Lamport snapshot conserves money

`chandy_lamport_snapshot` · hard · 90-120 min

- **Spec:** 3 nodes on a unidirectional ring with FIFO channels chan: seq<seq<Msg>> (chan[i] carries messages from Pred(i) into node i), Msg = Money(amt: nat, ghost pre: bool) | Marker, balances bal: seq<nat>, and the frozen total T (Init: Σ bal == T, channels empty, nothing recorded). Steps: Transfer(i, a) with a <= bal[i] sets bal[i] -= a and appends Money(a, !recorded[i]) to chan[Succ(i)]; Initiate when !recorded[0] sets recorded[0], rec[0] := bal[0] and appends Marker to chan[Succ(0)]; Receive(i) takes the head of chan[i]: Money adds amt to bal[i], and also to recChan[i] while recorded[i] && !markerSeen[i]; a Marker, if !recorded[i], sets recorded[i], rec[i] := bal[i] and appends Marker to chan[Succ(i)]; then it sets markerSeen[i]. Prove conservation (Σ bal + Σ_i InFlight(chan[i]) == T in every reachable state) and the snapshot theorem: all recorded and all markers seen ==> Σ rec + Σ recChan == T.
- **Constructs:** FIFO channel model (seq, head receive), ghost message tags, sums over seq with update/append lemmas, ordering invariant inside a channel
- **Milestones:**
  1. lemmas SumAppend / SumUpdate for balances and for the money in a channel
  2. Conservation invariant: Sum(bal) + Σ_i InFlight(chan[i]) == T
  3. FIFO-shape invariant: each channel is pre messages, then at most one Marker, then post messages; a Marker is in chan[i] iff Pred(i) recorded and !markerSeen[i]; no post message before markerSeen[i] can exist only after the Marker
  4. Snapshot invariant: T == Σ_i (recorded[i] ? rec[i] : bal[i]) + Σ_i (recChan[i] + PreInFlight(chan[i]))
  5. final theorem from the snapshot invariant (no pre messages remain once every marker is seen)
- **Notes:** Fixed from the draft: Transfer now debits bal[i] and requires a <= bal[i]. Solution path (one line): the milestone 4 invariant is preserved by each step: pre messages reach unrecorded nodes (channel to node) or recorded nodes before their marker (channel to recChan); post messages change neither side because the sender's term is frozen; FIFO forbids a post message reaching an unrecorded node. Probe r04: a `ghost` datatype field compiles. Probe p08: Sum update by induction works. The only FIFO-channel problem in the topic.

#### H081 · Single-decree Paxos agreement

`paxos_single_decree` · hard · 90-120 min

- **Spec:** 3 acceptors over the set network, with maxBal: seq<nat> and lastVote: seq<Option<(Ballot, Value)>>. Steps: Promise(a, b) when b > maxBal[a] sets maxBal[a] := b and sends 1b(a, b, lastVote[a]); Propose(b, v, q, reports) needs |q| >= 2 with 1b(a, b, reports[a]) in net for each a in q, no 2a for ballot b in net yet, and v = the value of the highest-ballot report (any v if all reports are None), and sends 2a(b, v); Accept(a, 2a(b, v)) when b >= maxBal[a] sets maxBal[a] := b, lastVote[a] := Some((b, v)) and sends 2b(a, b, v). Chosen(b, v) := some q with |q| >= 2 has 2b(a, b, v) in net for all a in q (a named predicate). Safety: Chosen(b1, v1) && Chosen(b2, v2) ==> v1 == v2. The learner designs Inv.
- **Constructs:** multi-message inductive invariant, SafeAt/Blocks definitions over the protocol state, quorum intersection, reuse of the value-selection lemma
- **Milestones:**
  1. lemma QuorumsIntersect for 3 acceptors
  2. lemma ValueSelection (the medium's lemma, restated against the 1b reports in s.net)
  3. lemma ProposalsStaySafe: Promise and Accept preserve 'every 2a(b, v) is SafeAt(b, v)'
  4. lemma InvSafe: Chosen + SafeAt + quorum intersection ==> agreement
- **Notes:** Solution path (one line): Inv = 2b ==> 2a ∧ one 2a per ballot ∧ vote ballot <= maxBal ∧ lastVote[a] is a's highest 2b ∧ 1b(a, b, r) ==> maxBal[a] >= b and r is a's highest vote below b ∧ every 2a(b, v) is SafeAt(b, v), with Blocks over maxBal as in the medium; an Accept never breaks a Blocks because it requires b >= maxBal[a]. Probe p15b: the core lemma verifies. The longest problem in the topic; if pilot timing exceeds 2 h, freeze the structural conjuncts as a given StructInv and leave only the SafeAt part to the learner.

**Features checked at the pin:**

| Feature | OK | Evidence |
|---|---|---|
| Checker semantics: a warning fails the check | yes | Re-verified: p04_range.dfy prints 'Warning: Could not find a trigger for this quantifier', '4 verified, 0 errors', 'Compilation failed because warnings were found and --allow-warnings is false', dafny exit code 2 |
| Range set comprehension `set i \| 0 <= i < n` / `set n: Node \| true` | **no** | p04_range.dfy line 4 `set n: Node \| true` and p03_card.dfy give the trigger warning (= failure). Workarounds that compile clean: recursive `RangeRec(n) = if n == 0 then {} else RangeRec(n-1) + {n-1}`, or the literal {0, 1, 2} |
| const N := 3; type Node = i: int \| 0 <= i < N; ghost predicate steps; Next as exists over Node and Msg; datatype update | yes | Re-verified p01_lock.dfy: 'finished with 9 verified, 0 errors', no warnings |
| Tier honesty: epoch lock server, empty lemma bodies once Inv is right | yes | Re-verified p01_lock.dfy: InitInv, InvSafe and InvStep verify with `{ }` bodies once the 6-conjunct Inv is correct; the work is writing Inv |
| Set cardinality: \|a + b\| + \|a * b\| == \|a\| + \|b\| and disjoint-union cardinality | yes | p03_card.dfy: UnionCard and DisjointCard verify with empty bodies |
| Subset cardinality a <= b ==> \|a\| <= \|b\| | **no** | Re-verified: not automatic (p02_quorum.dfy: '4 verified, 3 errors', the empty SubsetCard among them). Proved by `if a != {} { var x :\| x in a; SubsetCard(a - {x}, b - {x}); }` (p03_card.dfy, r03b_abd.dfy) |
| Quorum intersection for 3 nodes and for general n | yes | p02_quorum.dfy: QuorumsIntersect3Stub with empty body fails; the 5-line version (literal all := {0,1,2}, SubsetCard, var n :\| n in q1 * q2) verifies; also reused in r03b_abd.dfy Quorums ('18 verified, 0 errors') |
| Nested Option datatype case split | **no** | p06.dfy: `requires o != Some(Commit) && o.Some? ensures o == Some(Abort)` fails with an empty body; passes after `assert o.val != Commit;` (trap for both 2PC cards) |
| 2PC (3 participants, set network) with the given Inv | yes | p05_2pc.dfy / p05b.dfy: empty-body InvStep fails on the PartVote case (a real proof is needed); InitInv and InvSafe verify |
| Existential witness of a counterexample to induction | yes | Re-verified p14_cti.dfy: '5 verified, 1 error', the only error is CTIStub line 31 (empty body); the solution with two State literals and typed Node witnesses verifies |
| Behavior witness exists b :: IsBehavior(b) && !MutualExclusion(b[\|b\|-1]) | yes | Re-verified p07_witness.dfy: '8 verified, 1 error', the error is the stub at line 19; the 5-step witness with a per-index forall statement verifies |
| Behavior induction over seq<State> with {:induction false} | yes | Re-verified p09_trace.dfy: '10 verified, 1 error', the error is the empty-body stub (line 16); the recursion on b[..\|b\|-1] verifies |
| multiset channel ops: m in net, net - multiset{m}, net[m], \|net + multiset{x}\| | yes | p08_features.dfy MultisetOps verifies with an empty body (re-run: '13 verified, 0 errors') |
| let-such-that in a ghost function (abstraction function picks the holder) | yes | p08_features.dfy Holder(held) with `var i :\| 0 <= i < \|held\| && held[i]; Some(i)` verifies |
| Recursive Sum over seq and point update lemma | yes | p08_features.dfy SumUpdate ({:induction false}, recursive call + `assert s[i := v][1..] == s[1..][i - 1 := v];`) verifies |
| seq prefix operator a <= b | yes | p08_features.dfy: `requires a <= b ensures a <= b + [x] ensures \|a\| <= \|b\| && a == b[..\|a\|]` verifies with an empty body |
| map merge m1 + m2, key removal m - {k}, disjoint keys !! | yes | p08_features.dfy MapOps verifies with an empty body |
| sets of tuples; type Vote = (Node, Ballot, Value); type Tag = (Node, nat) | yes | p15_paxos_sel.dfy and r05_orset_sm.dfy use tuple types with no warnings |
| least predicate (transitive closure) + least lemma, over seq indices | yes | r01_lamport.dfy: `least predicate HB(log: seq<Event>, a: int, b: int) { Edge(log, a, b) \|\| exists c :: HB(log, a, c) && Edge(log, c, b) }`; least lemma HBIncr (EdgesIncrease ==> log[a].ts < log[b].ts) verifies with an EMPTY body: '5 verified, 0 errors', no trigger warnings |
| Lamport state machine: step lemmas once Inv is right | yes | r02_lamport_sm.dfy: with a 5-conjunct Inv (event ts <= node clock; msg.sendEv < \|log\| and carries that event's ts; recvOf < own index; edges increase ts) InitInv and the three per-step lemmas all verify with EMPTY bodies ('10 verified, 0 errors'). So the Lamport medium's work is the invariant only; retiered to 8-12 min |
| Chang-Roberts 3-ring: Inv and per-step lemmas | yes | Re-verified p10_cr3.dfy: '14 verified, 0 errors' with per-step lemmas |
| Inline forall inside :\| within a forall statement | **no** | Re-verified p11b.dfy: Dafny crashes with an internal error stack trace (System.Linq.AsyncEnumerable ... ThreadPoolWorkQueue.Dispatch); the named predicate Elected(s, q, c, t) works (p11c.dfy) |
| map<Term, Node> update inside seq update | **no** | p11_raft.dfy: `s.voted[v := s.voted[v][m.term := m.cand]]` gives 'sequence update requires the value to have the element type of the sequence (got map<int, int>)'; fixed by `var nv: map<Term, Node> := ...` (p11b.dfy uses it) |
| Raft-lite election safety (3 nodes) | yes | Re-verified p11c.dfy: '8 verified, 2 errors', the two errors are the empty-body InvStep and InvSafe stubs (lines 41, 42) |
| G-counter: subset type over seq, seq comprehension, merge laws | yes | Re-verified p12_gc.dfy: '9 verified, 1 error'; comm/assoc/idem/LUB verify with empty bodies (so not asked); the only failure is the empty SumMonoStub ({:induction false}) |
| Linear ring distance for general-N Chang-Roberts | yes | p13_ring.dfy: Dist/DistSucc/BetweenSucc verify with empty bodies |
| Paxos value-selection lemma | yes | Re-verified p15b.dfy: '10 verified, 1 error', the only error is ValueSelectionStub (empty body, line 32); the ~25-line solution verifies |
| ABD-lite quorum register (new medium): definitions, Inv, per-step lemmas | yes | r03b_abd.dfy: 6-conjunct Inv with named AckedBy/RepliedBy predicates, recorded write quorums wq: map<nat, set<Node>> and read floors; ReadDoneStep needs ~6 lines (Quorums(q, s.wq[s.floor[r]]), two :\| picks); the other five step lemmas are empty; '18 verified, 0 errors'. r03c_abd_empty.dfy: empty ReadDoneStep fails ('17 verified, 1 error') |
| Bound variables flowing into nat fields must be typed | **no** | r03_abd.dfy: `exists va :: va <= v && Reply(r, a, va) in s.net` gives 'Error: value does not satisfy the subset constraints of nat'; `forall r :: r < \|s.floor\| ==> s.floor[r] ...` gives 'index out of range'. Fixed by `exists va: nat`, `forall r: nat` (r03b) |
| Stub Inv = false makes step lemmas pass vacuously | yes | r03_abd.dfy with `ghost predicate Inv(s) { false }` and empty InitInv/InvStep/InvSafe: '9 verified, 1 error', the only error is InitInv (line 42) |
| OR-set: Adds/Rems set comprehensions over op sets, Eval(D1 + D2) homomorphism | yes | r04_orset_ghost.dfy: `set o, t \| o in D && o.RemOp? && t in o.obs :: (o.x, t)` compiles without trigger warnings; EvalUnion verifies with an EMPTY body ('6 verified, 0 errors'), so it is not set as work |
| OR-set state machine with Inv 'state == Eval(D[i])' | yes | r05_orset_sm.dfy: Add, Remove, Send and Merge step lemmas verify with EMPTY bodies; only AddWins (needs the witness (x, t)) fails empty: '14 verified, 1 error'. Hence the OR-set medium is reshaped to add a tag-uniqueness theorem and retiered to 8-12 min |
| ghost datatype constructor parameter | yes | r04_orset_ghost.dfy: `datatype Msg = Money(amt: nat, ghost pre: bool) \| Marker` compiles and a lemma over it verifies |

**Open questions for the topic pilot:**

- Medium tier honesty: in the epoch lock server (p01), Lamport (r02) and OR-set (r05) probes, every step lemma verifies with an empty body once Inv is correct, so those mediums are 'turn the SKELETON's conjuncts into formulas'. Times are now 8-12 min. Is that acceptable, or should the SKELETON for these three describe one conjunct only by its checkpoint (the failing step / CTI) so the learner has to find it?
- Stub vacuity: with `Inv = false // TODO`, only InitInv fails and every InvStep/InvSafe body passes vacuously (r03). That meets 'stub does not already pass' for the file, but not DESIGN §4's 'each spec region should fail on its own'. Accept this for protocol problems, or stub Inv differently (for example a frozen Inv that calls a learner predicate `InvBody`, with `true` as the stub, so InvSafe fails as well)?
- Dijkstra-Scholten (now hard), the ABD quorum register (new medium, probed end to end in r03b) and single-decree Paxos (hard) sit at the top of their bands. Pilot-time DS and Paxos first (fallbacks: DeficitAccounting frozen as a given conjunct; a frozen StructInv for Paxos).
- Shared [Rnn] candidates with Lean and Verus: quorum intersection (general n), two-phase commit (3 participants) and the G-counter. Decide before freezing, because shared problems need aligned statements across languages.
- The medium -> hard pairs (Chang-Roberts 3 -> n; 2PC 3 -> n with timeouts; Paxos value selection -> full Paxos; Raft election -> log matching) are intended reuse with a new lesson each (general-N invariant design, timeouts/blocking, full protocol, a different property). Confirm.
- IDs and numbering: dafny/medium/11_distributed_protocols/ and dafny/hard/11_distributed_protocols/ need new dense IDs past M45/H10 (Dafny is still on the flat §2 layout). Topics 10, 12 and 14 must not re-use 2PC, the token-passing lock or the quorum register claimed here.
- Guide format (DESIGN §13): every guide step must be necessary under SMT. For protocol problems whose lemmas are automatic once Inv is right, guide entries should be built around invariant conjuncts (dropping one fails a named step lemma). Confirm that guide_sync.py accepts conjunct toggles inside a ghost predicate as steps.

<details><summary>Reviewer's changes to the draft</summary>

- Moved Dijkstra-Scholten from medium to hard (45-90 min, 4 milestones, a one-line solution path with the deficit/rank/min-rank argument; the model is fixed to parent: seq<int> with -1 = disengaged, explicit step guards). Six step kinds, 3x3 counters and a rank-acyclicity argument do not fit 20 min, and it was never probed.
- Added the medium quorum_register_reads_see_writes (ABD-lite single-writer register: recorded write quorums, a ghost read floor for real-time order, read returns the max over a read quorum). Probed end to end (r03b verifies, r03c shows the empty ReadDone step fails). It fills the medium slot freed by DS and covers quorum storage, which Raft and Paxos do not.
- Epoch lock medium: removed BehaviorSafe (it duplicated the easy warm-up) and retiered to 8-12 min, since p01 shows every lemma verifies empty once Inv is right.
- Lamport medium: made the model precise (Event.recvOf == -1 for non-receives, frozen Edge predicate, Msg carries sendEv index) and retiered from 15-20 to 8-12 min. Probes r01/r02 show the least lemma and all step lemmas verify with empty bodies once Inv is right.
- OR-set medium: probe r05 showed every step lemma is automatic given 'state == Eval(D)', which made the draft nearly an easy. Reshaped by adding S3 (tag uniqueness over all histories, with a frozen ghost map issued: map<Tag, Elem>) and the freshness conjuncts, made the op/Eval/Lookup definitions explicit, and retiered to 8-12 min. Removed the 'Eval union' helper from the work: it is automatic (r04).
- Raft log matching: rewrote the statement with an explicit step-down rule (AcceptAE sets currentTerm[f] := m.t and needs leaderOf[m.t] != f), an explicit SendAE, and leaderLog updated by Append. Replaced the garbled solution path ('...|leaderLog[t]| - k...') with a checked one: AgreesWithLeader over node logs and snapshots, plus ConsistencyCheck. Milestones updated to match.
- Chandy-Lamport: Transfer now debits the sender (bal[i] -= a, a <= bal[i]); without this, conservation is false. Defined chan[i] as the channel from Pred(i), and Init.
- Paxos value selection: wrote out Picked precisely (as in p15b) and made the maxBal >= b precondition explicit.
- Sharpened statements for warm-ups and mediums (CTI step semantics, 2PC CoordStart/VoteReq, G-counter Truth, Chang-Roberts message shape, CountTrue update lemma statement, chain replication initial spec state and TailRead on an empty log).
- Modeling rules: added the stub-vacuity rule (Inv = false makes step lemmas pass vacuously; measure checkpoints on the solution), and the typed bound-variable rule (`exists va: nat`, `forall r: nat`), found in probe r03. Real-time order via ghost snapshots added to the time rule; the counting channel is now defined as 'receive decrements'.
- Features: re-ran p01, p02, p04 (exit code 2 confirmed), p07, p08, p09, p10, p11b (crash confirmed), p11c, p12, p14 and p15b. Every error was the intended stub. Added new probes r01-r05 (least lemma over seq indices, automatic Lamport steps, ABD, ghost datatype field, OR-set automation, nat bound-variable trap, stub vacuity).
- Counts: 3 easy, 12 medium, 8 hard (one over the hard target, because DS honestly belongs there). No duplicates against dafny/INDEX.md (M44 Reachability also uses least predicates, but on graphs; M41 has an abstraction function, but for a data structure). No existing problems absorbed.

</details>
