# Dafny 18 · RDMA, InfiniBand and collectives

Catalog section for `dafny/medium|hard/18_rdma_and_collectives/` (warm-ups in `dafny/easy/`). Part of `plan/BUILD_SPEC.md`; index and change log in [`../dafny.md`](../dafny.md). Source: catalog run, reviewed.

## Topic conventions

**Topic conventions** (from the pilot: E129, E130, E131, M209. The learner solved M209 in 5 verifier runs: the first `./check` passed, and the other 4 runs only checked SKELETON checkpoints. Estimated 15-20 min, which matches the header. It never opened the hints, but a `sed` during setup showed it H1, the start of H2 and one H3 line by accident.)

- **Layout:** four files per problem (`problem.dfy`, `solution.dfy`, `guide.dfy`, `cheatsheet.md`). Easy problems go in `dafny/easy/E1xx_<slug>/`, the rest in `dafny/medium|hard/18_rdma_and_collectives/<ID>_<slug>/`. Problem and solution files have no module and no imports (no Std). The guide is `module <ID>Guide { … }`. File order: header `// ID | Title | time | tags` (tags end with domain words such as `rdma`, `InfiniBand RC`), then GOAL, then GUIDE (entries R1–Rn and W1–Wn), then `// BEGIN SPEC … // END SPEC` regions. Each hole gets its own `/* SKELETON · Name */` placed just before a spec region that holds only that hole's signature. HINTS H1–H3 come after the spoiler rule. The solution carries `// WHY:` comments. The cheatsheet links `ANNOTATION_EFFECTS.md` and ends with `## Cheatsheet`.
- **GOAL names the IB subset every time:** RC only; RESET/INIT/RTR/RTS/ERR with SQD/SQE omitted; the 7 ModifyQP edges written out; which verb is legal in which state; what is not modeled (posts in ERR being flushed, memory windows, zero-length requests).
- **Reuse these names verbatim:**
  - QP states: `datatype QPState = Reset | Init | Rtr | Rts | Err`. This is M209's spelling and the catalog's. E129 is the outlier with `RESET | INIT | RTR | RTS | ERR`; do not copy it.
  - QP machine (M209): `Verb = Modify(to) | PostSend | PostRecv`, plus `Legal`, `Step(s, v): (QPState, bool)`, `Run` (peels off the LAST verb), `Accepted(trace, i)`, `AcceptedModify`, `NoTeardown`, `Connected(trace, j, m, i)`, `RtrLive`.
  - Memory regions (E131): `Access = LocalWrite | RemoteRead | RemoteWrite | RemoteAtomic`, `MR(base, length, rkey, access: set<Access>)`, and ghost `InRegion`, `Covers` (a forall over bytes), `RemoteOk`, with `requires 0 < len`.
  - 24-bit PSNs (E130): `const PSN_MOD := 0x100_0000`, `PSN_HALF := 0x80_0000`, `Kind = Expected | Duplicate | Ahead`, ghost `ClassifyInt`. The classifier is `(e - p) % PSN_MOD <= PSN_HALF` → Duplicate (the tie at PSN_HALF counts as Duplicate).
  - Never name a field `old` (it is reserved); use `orig`.
- **Name clashes (measured):** M209's `function Step` clashes with the Modeling rules' `datatype Step`. A problem that has both QP states and `ghost predicate Init(s)` must write `QPState.Init`: a bare `Init` resolves to the predicate ("arguments must have comparable types (got QPState and State -> bool)"). Do not put M209's fold and the State/Step/NextStep/Next shape in the same file.
- **State-machine shape:** M209 is a fold over a trace (`Run`), and its `Inv(trace, n)` over prefixes is given. The `State`/`Init`/`NextStep`/`Next`/`IsTrace` shape in the Modeling rules is still unbuilt. The first problem that uses it (M210 or M211) fixes its exact form, and the later ones copy it. Spec functions that an ensures uses are `ghost`. Calling a ghost predicate in code is rejected before verification.
- **Channel, crash and leakage models:** the pilot built none. Use the Modeling rules' kinds (a), (b), (c) and the FLUSH/Crash(mask) model. The GOAL names the kind in words and says what Drop, Dup and reordering do. There is no leakage model in this topic.
- **Guide placeholders: never QPs, PSNs, MRs, packets or ranks.** The pilot used: E129 a café (`Phase = Closed|Setup|Open|Cleanup`, `Cafe(phase, orders, crates)`, `R1_Withdraw`); E130 a compass (`FULL = 360`, `HALF_TURN = 180`, `Turn = Hold|Left|Right`, `Steer`/`SteerInt`); E131 a club pass (`Perk`, `Pass(from, days, pin, perks)`, `ValidOn`, `ValidAll`); M209 a door (`Door = Locked|Shut|Open`, `Cmd = Unlock|Lock|Push|Pull`, `DStep`, `DRun`, `Opened`, `OpenSince`). Guide state machines get a prefix (`D…`, or `G…` for a generic one).
- **Measured facts:**
  - A fold that peels off the last element unfolds on `t[..n]` only after `assert t[..n][..n-1] == t[..n-1];`.
  - For a PostSend, `Accepted(trace, i)` unfolds to `Run(trace[..i]) == Rts` by itself.
  - Asserting `RtrLive` or `Connected` at the new length also discharges the `NoTeardown` forall at position n-1 automatically.
  - `var j :| RtrLive(trace, j, n - 1)` prints a "no trigger" note that is harmless: the real cause is that the `exists` is not known yet.
  - Arithmetic inside an `exists` you state yourself (`n + 1`) gives a trigger warning, and warnings are errors. Pass `n1` as its own parameter instead.
  - E130's frozen `Agrees` proves itself with an empty body once the classifier body is right. Use `int` and `%` by a literal, never bv24.
  - To refute E131's `Covers`, assert the first or last byte (`addr + len - 1`) is not `InRegion`.
- **SKELETONs and checkpoints:**
  - Number the steps and put the guide entry IDs flush right on each step.
  - Give each checkpoint the exact count, message text and related location.
  - Dafny shows at most 5 errors. If a checkpoint reaches 5, do not name locations unless you checked them on code laid out in the SKELETON's own case order. The learner saw M209's "no recursive call" checkpoint name RTS-clause lines when, with RTR first, all five errors were in the RTR clause. That checkpoint now says the locations depend on layout. Better still, design checkpoints with fewer than 5 errors.
  - Say outright when case splits are separate, not nested, `if`s (M209 step 3 now does).


**Scope:** Dafny 18 teaches safety proofs about RDMA and collective communication. Everything is modeled at spec level over a named subset of InfiniBand: the RC queue-pair state machine, responder ePSN, NAK and atomic-replay rules with 24-bit PSNs, send-queue completions, one-sided CAS and FETCH_ADD locks, persistence through FLUSH, the fence flag, per-cache-line versions, ring, hierarchical and all-to-all collectives, 1F1B pipeline schedules, and virtual-lane deadlock freedom, both static (channel ranks) and dynamic (no stuck state). Boundaries: generic sliding windows, credit conservation and IB link-level FCTBS/FCCL credits belong to Dafny 12 (its M097 and M098); caches and DRAM inside one machine belong to Dafny 17; code inside one GPU belongs to Dafny 19; WAL and ARIES belong to Dafny 14. General Dally–Seitz, bandwidth optimality of ring all-reduce and general 1F1B theory stay in Lean 22.

**Libraries and features:** Core Dafny 4.11.0 only. The checker runs `dafny verify --resource-limit 10000000 --cores 2` without --standard-libraries, so Std does not exist, and every helper (Option, Sum, Count, Max) is defined inline. Constructs used: datatypes with update syntax, seq/multiset/map/set, ghost functions and ghost predicates, ghost predicate Next with an existential over step labels, :| on step labels, match on steps, forall statements, {:induction false}, lemmas that return witnesses, array2, seq comprehensions with partial lambdas (`m requires 0 <= m => ...`), % only by literal constants, and linear ring helpers Fwd/Back instead of a symbolic %.

**Modeling rules** (every problem in this topic states these):

- Named IB subset, stated in every GOAL: RC transport only. QP states RESET, INIT, RTR, RTS, ERR (SQD/SQE omitted). Legal ModifyQP edges are RESET->INIT, INIT->INIT, INIT->RTR, RTR->RTS, RTS->RTS, any->RESET and any->ERR. PostSend is legal only in RTS; PostRecv in INIT, RTR or RTS. Opcodes: SEND, RDMA WRITE, RDMA READ, CMP_SWAP, FETCH_ADD, FLUSH (IBTA 1.5 persistence placement). Responses: coalesced ACK carrying ePSN-1, NAK-sequence-error carrying ePSN, and atomic responses carrying the original value. Memory regions only (no memory windows). Not modeled: UD/UC, SRQ, RNR NAK, APM. Link-level credits are not modeled either, because they belong to Dafny 12 M098.
- Every protocol is a datatype State with ghost predicate Init(s), a datatype Step of labels, ghost predicate NextStep(s, s', step) and `ghost predicate Next(s, s') { exists st :: NextStep(s, s', st) }`. Next must be ghost whenever a Step constructor has a parameter. Safety is the frozen triple Init ==> Inv, Inv && Next ==> Inv' and Inv ==> Safe; witnesses and counterexamples use IsTrace(t: seq<State>). Each card says whether Inv is given or learner-written. A learner-written Inv has its signature in a spec region and the placeholder body `true`.
- Spec functions that a method's ensures refers to (EPsn, SignaledIds, MaxAck, ...) are `ghost function`, so the method body cannot simply call them. A compilable spec function would let `cq := SignaledIds(sq, A)` pass.
- The channel model is frozen in the spec and is one of three kinds. (a) A multiset of in-flight packets: Drop removes one copy, Dup adds one, and any element may be delivered (reordering). (b) A per-QP FIFO seq<Req>, when the problem relies on RC in-order execution and in-order READ responses at the requester. (c) Lossless one-slot buffers per (link, VL), where a packet moves only into an empty buffer and ejection at the destination is always possible. Requests on different QPs interleave arbitrarily. Corruption is modeled as loss, because the ICRC drops corrupt packets.
- PSNs are unbounded nat in medium problems. 24-bit PSNs are ints in [0, 0x100_0000) with % by that literal constant, and the true unbounded PSN is kept as ghost state that no guard of an endpoint step reads. The packet-lifetime rule of the hard transport problem is the single frozen exception, and it is stated as a fabric assumption. Never use bv24<->int conversions in proofs: they run out of resources.
- Ring and rank index arithmetic uses the linear helpers Fwd(i,k) = if i+k < N then i+k else i+k-N and Back(i,k) = if i >= k then i-k else i-k+N (for 0 <= i,k < N). Never use % with a symbolic modulus N. Bounded instances sometimes verify, but distinctness and injectivity lemmas over unbounded offsets run out of resources.
- Crash model for persistent memory: cells are aligned 8-byte words, each written atomically. A WRITE updates the visible copy and appends W(addr, val) to an ordered pending list. FLUSH completion applies all pending writes to persistent memory and clears the list. Crash(mask: seq<bool>) applies the masked subset of pending writes to persistent memory in issue order. A WRITE ACK means placed (visible), not durable.
- Atomics (CMP_SWAP, FETCH_ADD) execute atomically at the responder with respect to all other verbs on that 8-byte word (IBV_ATOMIC_HCA semantics). The response carries the original value and reaches the client later as a separate step. A duplicate atomic request (PSN < ePSN) is answered from the responder's saved result and is never re-executed. Lock words are unbounded ints, with no 2^64 wrap.
- Do not name a datatype field `old`: it is a reserved word, and `Resp(psn: nat, old: int)` is a parse error. Use `orig`.
- Time is an integer cycle counter. In 1F1B every forward and every backward op takes 1 cycle, and each stage runs at most one op per cycle.
- Data values and reductions are ints, never floats or reals.
- Fixed small instances first: 3 clients for the CAS lock, N = 4 rings and k = 3 tori in counterexample witnesses, L = 4 cache lines (L = 2 in the torn-read witness). General N, k, S, M versions appear as hard problems or as the general statement of a medium whose proof is linear.
- Safety only: invariants, refinement-style equalities, 'never' properties, 'some step is enabled' (not-stuck) properties and witness lemmas. No liveness or eventuality.

| ID | Title | Tier | Time | Was |
|---|---|---|---|---|
| E129 | Verb gating on a queue pair | easy | 2-3 min |  |
| E130 | 24-bit PSN classification | easy | 2-3 min |  |
| E131 | Memory region remote access check | easy | 1-3 min |  |
| M209 | QP state machine: no send without RTR then RTS | medium | 15-20 min |  |
| M210 | RC responder: in order, exactly once, one NAK per gap | medium | 15-20 min |  |
| M211 | Duplicate atomics are replayed, not re-executed | medium | 12-18 min |  |
| M212 | Send-queue completions with selective signaling | medium | 10-15 min |  |
| M213 | Spinlock from one-sided CAS | medium | 15-20 min |  |
| M214 | WRITE completion is not durability | medium | 15-20 min |  |
| M215 | Fence: SEND after READ sees the read data | medium | 15-20 min |  |
| M216 | Consistent one-sided READ with per-line versions | medium | 15-20 min |  |
| M217 | Ring reduce-scatter | medium | 15-20 min |  |
| M218 | Two-level all-reduce equals flat all-reduce | medium | 15-20 min |  |
| M219 | All-to-all by pairwise exchange | medium | 15-20 min |  |
| M220 | 1F1B: per-stage activation bound | medium | 15-20 min |  |
| M221 | Dateline virtual lanes break the ring cycle | medium | 15-20 min |  |
| M222 | Ring all-reduce = reduce-scatter + all-gather | medium | 60-90 min |  |
| H124 | RC transport with 24-bit PSNs over a lossy fabric | hard | 75-120 min |  |
| H125 | Reader-writer lock from FETCH_ADD and CAS | hard | 60-120 min |  |
| H126 | Crash-atomic log append over RDMA | hard | 60-120 min |  |
| H127 | 1F1B timing: dependencies, one op per cycle, makespan | hard | 60-120 min |  |
| H128 | Lossless dateline ring never gets stuck | hard | 45-90 min |  |
| H129 | Deadlock freedom on a 2D torus with dimension-order routing | hard | 60-120 min |  |

#### E129 · Verb gating on a queue pair

`qp_verb_gating` · easy · 2-3 min

- **Spec:** Given datatype QPState = Reset | Init | Rtr | Rts | Err and datatype QP = QP(state: QPState, sq: seq<int>, rq: seq<int>), implement method PostSend(qp, wr) returns (qp', ok) and method PostRecv(qp, wr) returns (qp', ok). Frozen ensures: PostSend has ok == (qp.state == Rts), and PostRecv has ok == (qp.state in {Init, Rtr, Rts}). Both have ok ==> qp' == qp.(sq := qp.sq + [wr]) (rq for PostRecv) and !ok ==> qp' == qp.
- **Constructs:** datatype update qp.(f := e), set-literal membership on an enum datatype, multiple returns
- **Notes:** The card names the IB subset: post_send is legal only in RTS, and post_recv in INIT, RTR or RTS. It also says why a receive may be posted before RTS: so that the peer's first SEND never meets an empty RQ. The stub body `qp' := qp; ok := false;` fails on the Rts case.

#### E130 · 24-bit PSN classification

`psn24_classify` · easy · 2-3 min

- **Spec:** Write the body of function Classify24(p: int, e: int): Kind, with requires 0 <= p < 0x100_0000 && 0 <= e < 0x100_0000 and datatype Kind = Expected | Duplicate | Ahead. It implements IB's half-space rule: a PSN among the 2^23 values before ePSN is a duplicate. The frozen lemma Agrees(t, e) requires 0 <= t, 0 <= e and -2^23 <= t - e < 2^23, and ensures Classify24(t % 0x100_0000, e % 0x100_0000) == ClassifyInt(t, e), where ClassifyInt compares unbounded PSNs. Frozen tests: Classify24(0xFF_FFFF, 0) == Duplicate and Classify24(0, 0xFF_FFFF) == Ahead.
- **Constructs:** const with a hex literal, Euclidean % by a literal constant, function body checked by a frozen lemma
- **Notes:** Re-probed (r1_psn.dfy): with the right body, Agrees proves itself with an empty body, so this must stay easy. The placeholder body Expected fails the lemma and both tests. Use int with %, not bv24. Boundary trap for the card: t - e == -2^23 gives (e - p) % M == 2^23, which is still a Duplicate, so the comparison is <= H, not < H. H-rc_transport_psn24 restates Agrees as a milestone.

#### E131 · Memory region remote access check

`mr_remote_access_check` · easy · 1-3 min

- **Spec:** Given datatype Access = LocalWrite | RemoteRead | RemoteWrite | RemoteAtomic and datatype MR = MR(base: nat, length: nat, rkey: nat, access: set<Access>), implement method CheckRemote(mr, rkey, addr: nat, len: nat, op: Access) returns (ok: bool). Its ensures: ok <==> (op != LocalWrite && rkey == mr.rkey && op in mr.access && mr.base <= addr && addr + len <= mr.base + mr.length && (op == RemoteAtomic ==> len == 8 && addr % 8 == 0)).
- **Constructs:** set membership in a contract, conjunction of bounds, % 8 alignment
- **Notes:** This is the responder's R_Key, bounds and access-flag check, for memory regions only. It is a domain warm-up that introduces the MR vocabulary used by the later problems. Domain point for the card: a remote atomic is always an aligned 8-byte operation, and LocalWrite never authorizes remote access. Trap: the end bound is addr + len <= base + length, not < (a fencepost error).

#### M209 · QP state machine: no send without RTR then RTS

`qp_state_machine_trace` · medium · 15-20 min

- **Spec:** Frozen: datatype Verb = Modify(to: QPState) | PostSend | PostRecv; predicate Legal(from, to) for the named ModifyQP edges; function Step(s, v): (QPState, bool) (illegal verbs are rejected and leave the state unchanged); function Run(trace), the state after folding Step from Reset; and predicate Accepted(trace, i) := Step(Run(trace[..i]), trace[i]).1. Prove lemma SendNeedsConnect(trace, i): if trace[i] == PostSend and Accepted(trace, i), then there is j < i with trace[j] == Modify(Rtr) and Accepted(trace, j), and no k with j < k < i has trace[k] an accepted Modify(Reset) or an accepted Modify(Err).
- **Constructs:** state machine as a fold over seq, induction on trace prefixes with a strengthened statement, existential witness, seq extensionality trace[..k+1][..k] == trace[..k]
- **Notes:** Strengthen to: Run(trace[..i]) in {Rtr, Rts} ==> a witness j exists (the last accepted Modify(Rtr)) with no accepted reset or error after it. Trap: RTS->RTS is legal and is not a fresh connect. Run and Accepted are frozen and defined from Step, so a vacuous Accepted is impossible.

#### M210 · RC responder: in order, exactly once, one NAK per gap

`rc_responder_epsn` · medium · 15-20 min

- **Spec:** Frozen: datatype Pkt = Pkt(psn: nat, payload: int), datatype Reply = Ack(psn: int) | NakSeq(epsn: nat) | Silent, and ghost function EPsn(pkts), the ePSN after a prefix, which increments exactly when the arriving psn equals it. Implement method Responder(sent: seq<int>, pkts: seq<Pkt>) returns (delivered: seq<int>, replies: seq<Reply>), with requires: each p has p.psn < |sent| and p.payload == sent[p.psn] (loss, duplication and reordering are allowed). Ensures: delivered == sent[..EPsn(pkts)] and |replies| == |pkts|. With e_i = EPsn(pkts[..i]): a duplicate (psn < e_i) gets Ack(e_i - 1), and an accepted packet gets Ack(psn). NakSeq(e) appears only at an out-of-order arrival with e == e_i, no two NakSeq replies carry the same e, and every out-of-order arrival at i has some k <= i with replies[k] == NakSeq(e_i).
- **Constructs:** loop invariants over a ghost spec function of the input prefix, seq extensionality for sent[..e+1], a nakSent flag tied to the reply history, existential invariant
- **Notes:** The real responder sends a single NAK-sequence-error per gap: it keeps a nakSent flag and clears it on acceptance. The spec pins the replies down completely. Always Silent fails the coverage clause, and NakSeq every time fails uniqueness. EPsn must be a ghost function, or delivered := sent[..EPsn(pkts)] would be a one-liner. The boundary with Dafny 12 M094 (generic GBN receiver) is the IB-specific ACK/NAK semantics. Risk: it may run 20-25 min. If the pilot measures more, give the nakSent invariant in the SKELETON.

#### M211 · Duplicate atomics are replayed, not re-executed

`atomic_replay_cache` · medium · 12-18 min

- **Spec:** Frozen model over channel (a): the application's FETCH_ADD operands are adds: seq<int>, and the responder state is word, ePSN e and cache: map<nat, int>. Requests are Req(psn, add) in a multiset, and responses are Resp(psn, orig) in a multiset. Steps: Send(p) for p <= nxt (new or retransmit), Deliver(r) (psn == e: orig := word, word += add, cache[e] := orig, e++, respond; psn < e: respond Resp(psn, cache[psn]) without executing; psn > e: ignore), and Drop/Dup on both channels. With the learner-written Inv, prove the frozen triple for Safe: word == w0 + Sum(adds[..e]), and every Resp(p, v) in flight has v == w0 + Sum(adds[..p]). Also prove a witness lemma on the frozen variant NaiveDeliver (which re-executes duplicates): a 3-step trace from Init reaches word == w0 + 2 * adds[0].
- **Constructs:** learner-written invariant over a map cache and two multiset channels, Sum snoc lemma with seq extensionality, :| on step labels, IsTrace witness
- **Notes:** Probed (n1_atomic.dfy, n1b_atomic.dfy): with Inv given, the proof is about 8 lines, so Inv is learner-written to reach the medium band. Domain lesson: WRITE is idempotent under retransmission, but FETCH_ADD and CMP_SWAP are not, which is why IB responders keep atomic response resources. The witness shows the naive responder double-counts. The field must not be named `old` (reserved word). Distinct from rc_responder_epsn: that problem is about NAK and ACK rules, this one about exactly-once side effects.

#### M212 · Send-queue completions with selective signaling

`sq_selective_signaling` · medium · 10-15 min

- **Spec:** Frozen: datatype WR = WR(signaled: bool) (the WR id is its SQ index), ghost function SignaledIds(sq, a), the increasing ids j < a with sq[j].signaled, and ghost function MaxAck(acks) (0 for the empty list). Implement method Complete(sq: seq<WR>, acks: seq<nat>) returns (cq: seq<nat>, freed: nat), with requires each ack <= |sq|. Acks are cumulative counts that may arrive stale, duplicated or reordered. Ensures: cq == SignaledIds(sq, MaxAck(acks)) (no lost CQE, no spurious CQE, in post order), freed == (if |cq| == 0 then 0 else cq[|cq|-1] + 1), and freed <= MaxAck(acks).
- **Constructs:** filter-style ghost spec function on a seq prefix, running-max invariant, nested loop that emits CQEs for [count, a), last-element lemma
- **Notes:** Domain lesson: an unsignaled WR completes silently, and the application may reuse SQ slots only up to the last CQE. So freed can lag the acked count, which is why a QP whose last WR is unsignaled can stall. Trap: a stale ACK must not move the counter backwards (if a <= count, skip). SignaledIds and MaxAck must be ghost, so the method cannot copy them.

#### M213 · Spinlock from one-sided CAS

`cas_spinlock_one_sided` · medium · 15-20 min

- **Spec:** Frozen model with 3 clients and one lock word on the responder. Each client has a PC (Idle | Trying | Holding), an RC FIFO request queue seq<Req> with Req = Cas | WriteZero, and an Option<int> pending CAS response. Steps: Issue (Idle -> Trying, enqueue Cas); Exec(c) (the head of q[c] executes atomically: Cas sets word := c+1 if word == 0 and records the original value, and WriteZero sets word := 0); GetResp (original == 0 ? Holding : Idle); Release (Holding -> Idle, enqueue WriteZero). Prove Init ==> Inv, Inv && Next ==> Inv, and Inv ==> at most one Holding client. The SKELETON gives Inv: Owns(c) := Holding || resp == Some(0) || WriteZero in q[c]; Owns(c) <==> word == c+1; q[c] is one of [], [Cas], [WriteZero], [WriteZero, Cas]; plus the Trying/response bookkeeping clauses.
- **Constructs:** ghost predicate Next with :| on step labels, match on steps, seq-of-seq update frames (forall d | d != c ensures ...), ownership-token invariant
- **Notes:** Feasibility was probed by the draft: about 35 proof lines verify at 5M, and the empty InvStep fails. Domain point: the release is a plain RDMA WRITE that may still be in flight when the client tries again, and RC per-QP order is what keeps the holder's own next CAS behind it. The general-N reader-writer version is the hard rdma_rw_lock.

#### M214 · WRITE completion is not durability

`write_ack_is_not_durable` · medium · 15-20 min

- **Spec:** Frozen persistent-memory model (crash model in the topic rules): visible: seq<int>, persistent: seq<int>, pending: seq<W(addr, val)>, steps Write(addr, val) (updates visible, appends to pending, ACKs immediately) and Flush, and Crash(mask) = ApplyW(persistent, pending, mask). Prove: (a) Inv := visible == ApplyW(persistent, pending, AllTrue(|pending|)) holds initially and is preserved by Write and Flush; (b) right after a Flush, Crash(mask) == visible for every mask; (c) no out-of-thin-air values: for every mask and addr, Crash(mask)[addr] is persistent[addr] or the val of some pending write to addr; (d) a witness: after Write(0, 1) from an all-zero state, Crash([false])[0] == 0, so an ACKed write is lost.
- **Constructs:** recursive function over pending with a seq<bool> mask, {:induction false} snoc lemma for ApplyW, forall over masks, existential witness
- **Notes:** Named subset: IBTA 1.5 FLUSH with persistence placement, where an ACK means placement only. The draft's 'read after write returns the value' clause was dropped as trivial (Read returns visible[addr] by definition) and replaced by (a) and (c). The model is reused by pm_log_append_program. The snoc lemma ApplyW(pm, ws + [w], mask + [true]) == ApplyW(pm, ws, mask)[w.addr := w.val] is the main helper.

#### M215 · Fence: SEND after READ sees the read data

`fence_read_then_send` · medium · 15-20 min

- **Spec:** Frozen requester model: an SQ seq<WR> with WR = Read(raddr, laddr) | Send(laddr, fence: bool), fixed remote memory rmem, local memory lmem: seq<int> changed only by READ responses, a transmit counter tx and a landed-READ count. WRs are transmitted in post order. READ responses land in the order the READs were posted (RC response order), but at any time after their transmission. A SEND gathers lmem[laddr] at transmit time. A fenced WR may be transmitted only when every earlier READ has landed. Prove: if a fenced Send at index i gathers from laddr, and j < i is the last Read into laddr before i, then the gathered payload == rmem[sq[j].raddr]. Also prove a witness: with fence = false, a reachable run sends the stale initial lmem value.
- **Constructs:** state machine with per-WR progress counters, invariant over SQ prefixes, last-writer ghost function, existential witness run
- **Notes:** Named subset: IBV_SEND_FENCE semantics for READ and atomics. Ordinary RC request order does not cover READ responses landing at the requester. The draft did not freeze that READ responses land in order, and without it two READs into the same laddr could land out of order, which makes the theorem false. The SKELETON gives the invariant: the landed READs are a prefix of the transmitted READs, and lmem[laddr] equals the value of the last landed READ into laddr (or the initial value).

#### M216 · Consistent one-sided READ with per-line versions

`per_line_versions_consistent_read` · medium · 15-20 min

- **Spec:** Frozen model: an object of L = 4 cache lines, each an atomic pair (ver: nat, val: int), and an append-only ghost history hist: seq<seq<int>> of committed objects. A single writer moves from version v to v+1 by writing the lines (v+1, hist[v+1][j]) in any order. A concurrent RDMA READ samples each line exactly once, in any order, interleaved with the writer. The reader accepts if all sampled versions are equal. With a learner-written Inv, prove (a) an accepted snapshot equals hist[v] for its common version v. Also prove (b) a witness lemma for the frozen header/footer seqlock variant (L = 2 data words not tied to any version, with the READ placing words in any order): some accepted read is torn, equal to no hist entry.
- **Constructs:** interleaved state machine with an append-only ghost history, per-element invariant forall j :: line[j].val == hist[line[j].ver][j] (and the same for sampled lines), IsTrace counterexample
- **Notes:** FaRM insight: RDMA READ placement order is not address order, so a header/footer version check is unsound, while per-cache-line versions are sound. The 64-byte line atomicity is a frozen model assumption. Inv is learner-written. Once Inv is right, (a) is near-automatic, so the time comes from the invariant and the witness trace. Distinct from Dafny 17's caches and Dafny 14's MVCC: this is about one-sided READ atomicity.

#### M217 · Ring reduce-scatter

`ring_reduce_scatter` · medium · 15-20 min

- **Spec:** Frozen: N >= 2 nodes, data: seq<seq<int>> (N x N; chunk c of node i is data[i][c]), the Fwd/Back helpers, RS(data, k) (the buffers after k steps; in step k node i adds into its chunk Back(i, k+1) the value of that chunk held by node Back(i, 1) before the step), and ghost function WindowSum(data, c, i, k) = sum over t = 0..k of data[Back(i, t)][c]. Prove for all i < N: RS(data, N-1)[i][Fwd(i,1)] == WindowSum(data, Fwd(i,1), i, N-1), the sum of chunk Fwd(i,1) over all N ranks Back(i, 0), ..., Back(i, N-1).
- **Constructs:** recursive spec function over steps, induction on k with a two-part invariant (the reduced chunk is a window sum; the untouched chunks are original data), linear ring-index helpers
- **Notes:** Changed from the draft: the goal is stated with WindowSum, so problem.dfy no longer has to ship a proved WindowIsColumn helper outside the spec. The card says that the N-window covers every rank exactly once, and the hard ring_allreduce proves WindowSum(.., N-1) == ColSum. The SKELETON gives both invariant parts. Use Fwd/Back, never a symbolic %. If the pilot runs past 20 min, give the 'untouched chunks' conjunct verbatim.

#### M218 · Two-level all-reduce equals flat all-reduce

`hierarchical_allreduce` · medium · 15-20 min

- **Spec:** Frozen: G >= 1 nodes x L >= 1 GPUs per node, and x: seq<seq<seq<int>>> with x[g][l] a vector of length L (shard c belongs to local rank c). Phase functions are defined by their result. IntraReduceScatter sets shard l of GPU (g,l) to the sum over l' of x[g][l'][l] and leaves the other shards. InterAllReduce sets shard l of GPU (g,l) to the sum over g' of y[g'][l][l] and leaves the other shards. IntraAllGather sets shard c of GPU (g,l) to shard c of GPU (g,c). Prove (1) for all g, l, c: Hier(x)[g][l][c] == ColSum(Flatten(x), c), where Flatten concatenates the node lists. Prove (2) non-interference: if y and y' agree on shard l of every GPU (g', l), then InterAllReduce(y)[g][l][l] == InterAllReduce(y')[g][l][l] (cross-node traffic needs only one shard per GPU, the source of the 1/L traffic).
- **Constructs:** nested finite sums, a sum-swap lemma by induction on G, ColSum over concatenation, a sum congruence lemma
- **Notes:** Retiered from hard. With the phases defined by their results, the whole proof is ColSumConcat plus SumSwap by induction on G plus a congruence lemma: about 20 min, not 45-90. The draft's 'frame' clause was true by definition. It is replaced by the non-interference statement (2), which says something about the data each phase needs. Flatten by concatenation, never by r / L and r % L indexing (nonlinear div/mod). This is the NCCL-style 2-level scheme.

#### M219 · All-to-all by pairwise exchange

`all_to_all_pairwise_exchange` · medium · 15-20 min

- **Spec:** Frozen: N >= 2 and inp: array2<int> (N x N), where inp[i, j] is node i's block for node j. In schedule step s in 0..N-1, every node i sends inp[i, Fwd(i, s)] to node Fwd(i, s), which stores it at out[Fwd(i,s), i]. Implement method AllToAll(inp) returns (out: array2<int>) with the step loop OUTSIDE and the node loop inside (this order is frozen on the card). Prove fresh(out) and forall i, j :: out[j, i] == inp[i, j]. Also prove lemma StepIsPermutation(s): for every s < N, i |-> Fwd(i, s) is injective (no incast) and onto (every node receives exactly one block per step).
- **Constructs:** array2 with nested loops and fresh, step-major invariant forall i, j :: Dist(i, j) < s ==> out[j, i] == inp[i, j], ring-distance witness Dist(i, j), onto lemma with an explicit preimage Back(j, s)
- **Notes:** This is the expert-parallel (MoE) all-to-all. Overlap check with existing M33 (Matrix transpose): the result is a transpose, but the lesson here is the schedule as N perfect matchings and the invariant indexed by ring distance Dist(i, j) = if j >= i then j - i else j - i + N. That is why the step-major loop order is frozen, and a row-by-row M33-style loop is not the intended solution. Injectivity verifies automatically with Fwd; onto needs the explicit preimage.

#### M220 · 1F1B: per-stage activation bound

`pipeline_1f1b_stage_memory` · medium · 15-20 min

- **Spec:** Frozen: datatype Op = F(m: nat) | B(m: nat). Order(S, s, M) for stage s < S is w = min(S-1-s, M) warm-up forwards, then M-w pairs [F(w+j), B(j)], then the remaining backwards. InFlight(ops) = #F - #B, defined recursively on the last element. Prove (a) forall k <= |Order(S,s,M)| :: 0 <= InFlight(Order(S,s,M)[..k]) <= S - s; (b) forall j, m :: Order(S,s,M)[j] == B(m) ==> F(m) in Order(S,s,M)[..j]; and (c) the frozen tightness test: M >= S ==> InFlight(Order(S, 0, M)[..S]) == S.
- **Constructs:** seq concatenation and seq comprehension with partial lambdas, count-over-concatenation lemma, induction over the steady-state segment
- **Notes:** Named subset: the PipeDream-Flush 1F1B order. Lesson: stage s keeps at most S - s activations, while GPipe keeps M. The draft's GPipe test was about a different order. It is replaced by (c), which shows the bound is attained, so it is not vacuous. The concrete instance Order(4, 0, 5) evaluates (probed by the draft). Cross-stage timing belongs to pipeline_1f1b_timing. If the pilot runs over, give the count-over-concatenation lemma in the SKELETON.

#### M221 · Dateline virtual lanes break the ring cycle

`ring_dateline_virtual_lanes` · medium · 15-20 min

- **Spec:** Frozen: a unidirectional ring of N >= 2 switches, with link l from switch l to switch Fwd(l, 1), and datatype Chan = Chan(link: nat, vl: nat). Route(src, dst), for src != dst, is the clockwise hops: it starts on VL0, link N-1 (the dateline) is on VL0, and every later hop is on VL1. ghost predicate Dep(a, b) holds when some route uses a and then b consecutively. Write function Rank(c: Chan, N): int (body hole) and prove lemma DepRank: Dep(a, b) ==> Rank(a) < Rank(b). For N = 4 with a single VL (RouteOneVL, DepOneVL), prove lemma Cycle: DepOneVL holds along (0,0)->(1,0)->(2,0)->(3,0)->(0,0).
- **Constructs:** ghost predicate with exists over (src, dst, k), induction on a recursive route with a strengthened lemma, witness routes
- **Notes:** Probed by the draft: even with Rank = vl*N + link given, the empty-body lemma fails for general N, so induction on Hops is needed. Strengthened lemma: on VL1 the route never crosses the dateline again, because the route length is < N. Cycle witnesses are routes 0->2, 1->3, 2->0 and 3->1. The dynamic version (no reachable stuck state) is the hard lossless_ring_deadlock_freedom, and the 2D version is torus_dor_deadlock_freedom.

#### M222 · Ring all-reduce = reduce-scatter + all-gather

`ring_allreduce` · medium · 60-90 min

- **Spec:** Frozen: N >= 2, data: seq<seq<int>> (N x N), the Fwd/Back helpers, RS and WindowSum as in ring_reduce_scatter, and AG(buf, k): in all-gather step k, node i overwrites its chunk Back(i, k) with the value of that chunk held by node Back(i, 1). AllReduce(data) = AG(RS(data, N-1), N-1), and ColSum(data, c) = sum over n = 0..N-1 of data[n][c]. Prove forall i, c < N :: AllReduce(data)[i][c] == ColSum(data, c).
- **Constructs:** two-phase induction with separate invariants, range-sum split and reindexing lemmas, linear ring helpers
- **Milestones:**
  1. lemma WindowIsColumn(data, c, i): WindowSum(data, c, i, N-1) == ColSum(data, c)
  2. lemma RSInv(data, k): for k < N, RS(data, k)[i][Back(i, k)] == WindowSum(data, Back(i, k), i, k), and the chunks Back(i, t) for k < t < N are untouched
  3. lemma AGInv(buf, k): if each node i holds the full sum in chunk Fwd(i, 1), then after k all-gather steps node i holds the full sums in chunks Fwd(i, 1), Back(i, 0), ..., Back(i, k-1), and its other chunks are unchanged
- **Notes:** Solution path: prove WindowIsColumn by splitting the window at index i into two ascending range sums (ranks i down to 0, then N-1 down to i+1) using RangeSum split and append lemmas, then RSInv (reusable from the medium) and AGInv by induction on k. Avoid a symbolic % everywhere. Bandwidth optimality stays in Lean 22.

#### H124 · RC transport with 24-bit PSNs over a lossy fabric

`rc_transport_psn24` · hard · 75-120 min

- **Spec:** Frozen state machine over channel (a). The ghost application stream is sent: seq<int>. The requester keeps una24 and nxt24 in [0, 2^24) plus the ghost true una and nxt. The responder keeps e24, ghost E, and delivered. Two multisets carry DataPkt(psn24, payload, ghost t) and AckPkt(psn24, ghost t). Steps: Post; Transmit of a new t = nxt, only if nxt - una < W = 2^22 and every in-flight DataPkt has t > nxt - L and every in-flight AckPkt has t >= nxt - L, with L = 2^22 (the frozen packet-lifetime rule); Retransmit of any t in [una, nxt); responder Deliver, which uses only 24-bit fields (accept iff psn24 == e24, re-ACK duplicates, ignore packets ahead) and replies AckPkt((e24 - 1) % 2^24); requester AckArrive, which with d = (a24 - una24) % 2^24 advances una by d + 1 when d < (nxt24 - una24) % 2^24; and Drop and Dup on both multisets. With a learner-written Inv, prove the frozen triple for Safe: delivered == sent[..E], una <= E, and e24 == E % 2^24.
- **Constructs:** ghost true counters refined by 24-bit fields, two multiset channels, wraparound lemma, learner-found inductive invariant
- **Milestones:**
  1. lemma WrapAgrees(t, e) requires 0 <= t, 0 <= e, -2^23 <= t - e < 2^23 ensures Classify24(t % 2^24, e % 2^24) == ClassifyInt(t, e)
  2. ghost predicate ChannelOK(s): every DataPkt has payload == sent[t], psn24 == t % 2^24 and nxt - L <= t < nxt; every AckPkt has psn24 == t % 2^24 and nxt - L - 1 <= t < E
  3. lemma DeliverPreserves(s, s', p): the responder step keeps delivered == sent[..E] and e24 == E % 2^24
  4. lemma AckPreserves(s, s', a): the requester ACK step keeps una <= E and una24 == una % 2^24, rejecting stale ACKs t < una (for them d >= 2^24 - 2^23 - 1 > W)
- **Notes:** Solution path: Inv = the 24-bit fields equal the true values mod 2^24, una <= E <= nxt <= una + W, and ChannelOK. Every packet is within 2^23 of its reference, so each step is one WrapAgrees call plus seq extensionality. Clarified from the draft: the lifetime guard must cover AckPkts too, or old ACKs break ChannelOK when nxt advances. Overlap with Dafny 12 H053 (GBN mod 8 over a lossy FIFO): there, wraparound is made safe by FIFO order; here, the channel reorders and wraparound is made safe by bounded packet lifetime plus the half-space rule. The card states this contrast.

#### H125 · Reader-writer lock from FETCH_ADD and CAS

`rdma_rw_lock` · hard · 60-120 min

- **Spec:** Frozen model with N >= 1 clients. Each client has a fixed role, a PC (Idle | Trying | BackingOff | Reading | Writing | Leaving) and an RC FIFO request queue. The lock word holds WBIT = 0x1_0000_0000 for the writer plus a reader count, and verbs execute atomically per word, interleaved across QPs and in order per QP. Reader: FETCH_ADD(+1); if the original value is >= WBIT, FETCH_ADD(-1) and retry, else Reading; release with FETCH_ADD(-1). Writer: CMP_SWAP(0, WBIT), which succeeds iff the original value is 0; release with FETCH_ADD(-WBIT). With a learner-written Inv, prove the frozen triple for Safe: word >= 0, never two clients Writing, and never a client Writing while another is Reading.
- **Constructs:** counting ghost functions over seq<PC> and queued verbs, count-under-update lemmas, learner-found token invariant
- **Milestones:**
  1. lemma CountUpdate(xs, i, v, p): Count(xs[i := v], p) == Count(xs, p) - (if p(xs[i]) then 1 else 0) + (if p(v) then 1 else 0)
  2. ghost function Tokens(s): (writerTokens, readerTokens), counted from PCs, executed-but-unreleased increments and pending responses
  3. ghost predicate TokenInv(s): s.word == WBIT * writerTokens + readerTokens && writerTokens <= 1 && readerTokens <= N
  4. lemma TokenInvSafe(s) requires TokenInv(s) && WF(s) ensures Safe(s)
- **Notes:** Solution path: the word decomposes as WBIT * (writer token) + (reader increments executed and not yet undone). A writer succeeds only when the word is 0, and a reader enters only when it saw no WBIT. WBIT * x is multiplication by a literal, so it stays linear. Trap for the card (prose only, kept out of the spec for time): releasing the writer with RDMA WRITE 0 is unsafe, because it erases in-flight reader increments. Distinct from cas_spinlock_one_sided: counting tokens, two verb kinds, general N.

#### H126 · Crash-atomic log append over RDMA

`pm_log_append_program` · hard · 60-120 min

- **Spec:** Frozen persistent-memory model (as in write_ack_is_not_durable) with capacity CAP: cell 0 holds the tail count n, cells 1..CAP hold the entries, and Recover(pm) = pm[1..1+pm[0]]. Verbs are Write(addr, val) | Flush, Run(st, prog) executes them, and Crash(st, mask) applies a mask over the pending writes. Write the body of function AppendProg(n: nat, entries: seq<int>): seq<Verb> (requires n + |entries| <= CAP). Start from a state whose persistent log is L (|L| == n, pm[0] == n) with no pending writes. Prove (1) Run(st, AppendProg) has no pending writes and Recover(its persistent memory) == L + entries; (2) for every k <= |prog| and every mask, Recover(Crash(Run(st, prog[..k]), mask)) is L or L + entries.
- **Constructs:** learner-written program as data, induction over program prefixes, forall over crash masks, frame lemmas on cells, case split on the tail cell
- **Milestones:**
  1. lemma RunSnoc(st, prog, k): Run(st, prog[..k+1]) == Exec(Run(st, prog[..k]), prog[k])
  2. lemma DataWritesFrame: every pending write before the first Flush has addr in [1+n, 1+n+|entries|), so it never touches cell 0 or the old log cells
  3. lemma MaskOverData(st, mask): while persistent[0] == n and pending holds only data writes, Recover(Crash(st, mask)) == L
  4. lemma MaskOverTail(st, mask): after the data Flush, with pending == [Write(0, n+|entries|)], Recover(Crash(st, mask)) is L or L + entries
- **Notes:** Solution path: prog = data writes, Flush, Write(0, n + |entries|), Flush, proved prefix by prefix in three phases. Trivial programs fail. The empty program fails (1) when entries is nonempty. Writing the tail before flushing the data fails (2), through a mask that keeps only the tail. The 8-byte atomicity of the tail cell is a frozen model assumption. Distinct from Dafny 14 (WAL, ARIES): here the program is learner-written and the crash adversary picks any subset of unflushed RDMA writes.

#### H127 · 1F1B timing: dependencies, one op per cycle, makespan

`pipeline_1f1b_timing` · hard · 60-120 min

- **Spec:** Frozen: the per-stage Order(S, s, M) from pipeline_1f1b_stage_memory, unit-time ops, and the dependency relation: F(s,m) needs F(s-1,m) for s > 0, and B(s,m) needs F(s,m) and, for s < S-1, B(s+1,m). Write the body of function Start(S, M, s, op): nat. Prove (1) for all k + 1 < 2M, Start(s, Order[k]) < Start(s, Order[k+1]), so each stage runs its ops in Order, one per cycle; (2) every dependency u -> v has Start(u) + 1 <= Start(v); (3) every op has Start < 2(M + S - 1); and (4) the frozen tightness test: Start(S, M, 0, B(M-1)) == 2(M + S - 1) - 1.
- **Constructs:** learner-written closed form, position-in-sequence lemmas for a concatenated Order, case analysis on warm-up/steady/cool-down segments, linear arithmetic with min
- **Milestones:**
  1. lemma PosF(S, s, M, m) / PosB(S, s, M, m): the closed-form index of F(m) and B(m) in Order(S, s, M)
  2. lemma StageMonotone(S, s, M, k): Start of Order[k] < Start of Order[k+1]
  3. lemma ForwardEdge(s, m): Start(s, F(m)) + 1 <= Start(s+1, F(m))
  4. lemma BackwardEdge(s, m): Start(s+1, B(m)) + 1 <= Start(s, B(m)) and Start(s, F(m)) + 1 <= Start(s, B(m))
- **Notes:** Solution path (re-simulated by the reviewer for S <= 8, M <= 12, including M < S): Start(F(s,m)) = s + m if m <= S-1-s else s + 2m, and Start(B(s,m)) = 2S - 1 - s + 2m. This is the greedy unit-time execution, with maximum exactly 2(M+S-1) - 1. Added (4) so that a padded Start (for example Start * 2) cannot satisfy (1) and (2) while (3) stays loose. The constant and the position-in-Order Start functions fail (1) or (2).

#### H128 · Lossless dateline ring never gets stuck

`lossless_ring_deadlock_freedom` · hard · 45-90 min

- **Spec:** Frozen model over channel (c): a unidirectional ring of N >= 2 switches with one-slot buffers b0, b1: seq<Option<nat>> (the destination of the packet buffered on link l, VL0 or VL1). Steps: Inject(src, dst) with dst != src into an empty b0[src]; Move(l, v): a packet with dst d arriving at switch n = Fwd(l, 1) ejects if n == d, and otherwise moves to buffer (n, if l == N-1 then 1 else v), which must be empty. With a learner-written Inv, prove InitInv, InvStep and lemma InvNotStuck: Inv(s) ==> Empty(s) || exists l, v :: CanMove(s, l, v). Also prove a witness lemma for the frozen one-VL variant with N = 4: a trace from Init reaches a state where all 4 buffers are full and no Move is enabled.
- **Constructs:** learner-found invariant about routes not yet completed, recursive lemma returning a maximum (highest-rank occupied buffer), existential conclusion, IsTrace witness
- **Milestones:**
  1. ghost predicate Inv(s): WF(s), every VL0 packet on link l has dst < N and dst != l, and every VL1 packet on link l has l < dst < N (it has not passed its destination, so it never reaches the dateline again)
  2. lemma MaxOcc(s, r) returns (l, v): if some occupied buffer has Rank < r, return the occupied (l, v) of maximal Rank(l, v) = v*N + l below r (by recursion on r)
  3. lemma NextIsHigher(s, l, v): under Inv, if the packet at (l, v) does not eject, its next buffer has a strictly higher Rank
  4. lemma OneVLDeadlock(): IsTrace of 4 injections (dst = l+2 on a 4-ring) ending in a state with no CanMove
- **Notes:** New entry (reviewer), from the brief's 'deadlock freedom with virtual lanes'. It is the dynamic meaning of the static rank argument: a stuck state is a safety property (some move is enabled), not liveness. Probed (n2_ring.dfy, n2b_ring.dfy): with the right Inv, InitInv and InvStep verify with empty bodies, the empty InvNotStuck fails, and a 45-line MaxOcc plus case-split solution verifies. So Inv must be learner-written. Solution path: find the 'VL1 packets have link < dst' invariant, then take the highest-rank occupied buffer; its next buffer has a higher rank, so it is free (or the packet ejects). Builds on ring_dateline_virtual_lanes (same Rank), but the proof object is different.

#### H129 · Deadlock freedom on a 2D torus with dimension-order routing

`torus_dor_deadlock_freedom` · hard · 60-120 min

- **Spec:** Frozen: a k x k torus (k >= 2) with unidirectional rings in X and Y, and datatype Chan = Chan(dim: Dim, x: nat, y: nat, vl: nat). Route(src, dst) goes +X until the x coordinates match, then +Y. In each dimension the route starts on VL0, the dateline link (coordinate k-1) is on VL0, and the later hops in that dimension are on VL1. ghost predicate Dep(a, b) holds for channels used consecutively by some route. Write Rank(c, k) and prove (1) Dep(a, b) ==> Rank(a) < Rank(b); (2) for every walk w with |w| >= 2 and Dep(w[i], w[i+1]) for all i, w[0] != w[|w|-1]; (3) for k = 3 with one VL per dimension, DepOneVL has a cycle (witness).
- **Constructs:** learner-designed rank over a composite channel type, induction over route segments (X segment, turn, Y segment), walk induction, existential witnesses
- **Milestones:**
  1. lemma XSegment: consecutive X channels of a route increase Rank
  2. lemma TurnXY: the last X channel and the first Y channel of a route increase Rank
  3. lemma YSegment: consecutive Y channels of a route increase Rank
  4. lemma WalkRank(w): if consecutive elements of w are Dep-related, Rank(w[0]) < Rank(w[|w|-1])
- **Notes:** Solution path: Rank = (if dim == Y then 2k else 0) + (if vl == 1 then k else 0) + (the coordinate along the dimension), with vl * k written as a conditional to stay linear. Then (2) follows from WalkRank by induction on |w|. New content compared with the two ring problems: the dimension turn and the closed-walk theorem over a composite channel type. This is the Dafny-side concrete instance of Dally–Seitz; the general theorem is in Lean 22.

**Features checked at the pin:**

| Feature | OK | Evidence |
|---|---|---|
| % by literal constant 2^24: PSN classification agrees with the unbounded classification (re-verified by reviewer) | yes | r1_psn.dfy: Classify24 body `if p == e then Expected else if (e - p) % M <= H then Duplicate else Ahead` (M = 0x100_0000, H = 0x80_0000); lemma Agrees(t, e) requires 0 <= t && 0 <= e && -H <= t - e < H ensures Classify24(t % M, e % M) == ClassifyInt(t, e) with EMPTY body plus T1 (0xFF_FFFF vs 0 is Duplicate) and T2 (0 vs 0xFF_FFFF is Ahead) -> '7 verified, 0 errors'. Easy tier only. |
| bv24 wrapping arithmetic | yes | draft p1_bv24.dfy: `type Psn = bv24; lemma WrapAround() ensures PsnNext(0xFF_FFFF) == 0 {}` verified (not re-run by reviewer; the topic does not use bv24 in proofs) |
| bv24 <-> int conversion under % | **no** | draft p1_bv24.dfy: ModAgree(x) ensures ((x % 0x100_0000) as bv24) as int == x % 0x100_0000 -> 'Verification out of resource'. The topic uses int with % by a literal constant instead. |
| % with a symbolic modulus N (re-verified by reviewer) | **no** | r2b_mod.dfy: `lemma Distinct(x,d,N) requires N >= 2 && 0 < d < N ensures (x - d) % N != x % N {}` and Inj with unbounded s `(i + s) % N == (i2 + s) % N ==> i == i2` -> '2 out of resource'. Nuance: r2_mod.dfy, the same Inj with 0 <= s < N, verifies. The blanket rule stands because the bounded cases are fragile. |
| linear ring helpers Fwd/Back instead of % (re-verified by reviewer) | yes | r2_mod.dfy: InjLin `Fwd(i, s, N) == Fwd(i2, s, N) ==> i == i2` and PrevBack `Back(Back(i, 1, N), k, N) == Back(i, k + 1, N)` with empty bodies -> '6 verified, 0 errors' |
| ghost predicate Next with exists over step labels (re-verified by reviewer) | yes | r4b_ghost.dfy: non-ghost `predicate Next(s, s') { exists st :: NextStep(s, s', st) }` with Step = Inc(k: nat) \| Dec -> 'quantifiers in non-ghost contexts must be compilable, but Dafny's heuristics can't figure out how to produce or compile a bounded set of values for st'. (r4_ghost.dfy: a parameterless enum Step does compile, so the rule 'always ghost' is a convention, not forced.) `ghost predicate Next` with `var st :\| NextStep(s, s', st); match st` works in n1b_atomic.dfy and n2b_ring.dfy. |
| ghost function cannot be called from a compiled method body (needed so a learner cannot copy the spec) | yes | r6_ghostfn.dfy: `method M(n) returns (r) ensures r == G(n) { r := G(n); }` with `ghost function G` -> 'a call to a ghost function is allowed only in specification contexts' |
| multiset with explicit trigger on membership (re-verified by reviewer) | **no** | r3_trig.dfy: `ghost predicate Inv1(l) { forall v {:trigger v in l.net} :: v in l.net ==> v <= l.freed + 8 }` on multiset<nat> -> 'Encountered internal compilation exception: Boogie program had 4 resolution errors: arithmetic comparisons are not allowed in triggers' plus a .NET stack trace. Cards must say: no {:trigger x in ms} on multisets. |
| multiset channel quantifiers without that trigger, ghost field in a datatype constructor | yes | draft p11e.dfy: `datatype Link = Link(fccl: nat, net: multiset<nat>, ghost freed: nat)` with `forall v :: v in l.net ==> ...` and the Keep/Drop lemmas -> verified. Reviewer's n1b_atomic.dfy also verifies `forall r :: r in s.net ==> ...` over multiset<Req> with no trigger. |
| field name `old` in a datatype | **no** | n1_atomic.dfy: `datatype Resp = Resp(psn: nat, old: int)` -> 'invalid TypeIdentOptional' parse error. Renamed to `orig`. |
| atomic replay cache medium: honest tier (stub fails, short proof exists) | yes | n1_atomic.dfy (Inv given, empty InvStep) -> '6 verified, 1 error' (InvStep). n1b_atomic.dfy: SumSnoc (one extensionality assert) plus `var st :\| NextStep(s, s', st); match st { case Deliver(r) => if r.psn == s.e { SumSnoc(s.adds, s.e); } case _ => }` -> '9 verified, 0 errors'. Because the given-Inv proof is only about 8 lines, the medium makes Inv learner-written. |
| lossless dateline ring: dynamic deadlock freedom (new hard) feasibility | yes | n2_ring.dfy: general N, buffers b0/b1: seq<Option<nat>>, Inject/Move steps, Inv = WF && VL0 packets have dst != link && VL1 packets have link < dst < N -> InitInv and InvStep verify with EMPTY bodies, and InvNotStuck fails. n2b_ring.dfy: about 45 lines (a recursive MaxOcc lemma returning the highest occupied (l, v) under Rank = v*N + l, then a case split on the next channel) -> '16 verified, 0 errors'. So Inv must be learner-written, and NotStuck carries the work. |
| seq comprehension of nat-indexed constructors (re-verified by reviewer) | yes | r7_seqc.dfy: `seq(w, m => F(m))` with F(m: nat) -> '1 error' (subset constraint of nat). Draft p8_1f1b.dfy: `seq(w, m requires 0 <= m => F(m))` works, and Order(4, 0, 5) == [F(0),F(1),F(2),F(3),B(0),F(4),B(1),B(2),B(3),B(4)] evaluates with an empty body. |
| 1F1B unit-time closed form (hard feasibility, re-verified by reviewer) | yes | sim1f1b.py (python3 -I): S in 1..8, M in 1..12. T(F(s,m)) = s+m if m <= S-1-s else s+2m, and T(B(s,m)) = 2S-1-s+2m, increase strictly along each stage's Order and satisfy every dependency edge with +1. The maximum is exactly 2(M+S-1)-1, and the per-stage in-flight count stays in [0, S-s] -> 'bad 0'. |
| 3-client CAS spinlock invariant proof over per-QP FIFO seq<seq<Req>> (medium feasibility) | yes | draft p4_cas.dfy at --resource-limit 5000000: InitInv, InvMutex, InvStep with about 35 lines of per-case asserts and frame foralls -> '10 verified, 0 errors'; the empty-bodied InvStep fails (not re-run by reviewer) |
| dateline VL rank lemma on the static Route is not automatic | yes | draft p9b_vl.dfy: with Rank(c) = c.vl*N + c.link given, lemma Acyclic ensures Rank(Route[k]) < Rank(Route[k+1]) with an empty body -> 'postcondition could not be proved' (needs induction on the recursive Hops) |
| PM crash-mask application over pending writes + {:induction false} | yes | draft p11c/p12.dfy: `function ApplyW(pm: seq<int>, ws: seq<W>, mask: seq<bool>): seq<int>` with `var pm2 := if mask[0] then pm[ws[0].addr := ws[0].val] else pm;` and the {:induction false} lemma NoneKept -> verified |
| Std library (Std.Arithmetic.DivMod) (re-verified by reviewer) | **no** | r5_std.dfy: `import opened Std.Arithmetic.DivMod` -> 'module Std does not exist (position 0 in path Std.Arithmetic.DivMod)' |

**Open questions for the topic pilot:**

- Overlap with Dafny 12. link_credit_flow_control was dropped as a duplicate of Dafny 12 M098 (absolute_credit_limits: the same IB FCTBS/FCCL subset, one VL, unbounded counters, set network). If the 12-bit modular FCCL comparison is ever wanted, it belongs in Dafny 12 too. rc_transport_psn24 and Dafny 12 H053 both teach wraparound with ghost true numbers. The card must state the contrast (FIFO vs bounded lifetime over a reordering channel); confirm that this is distinct enough.
- rc_transport_psn24 guards new transmissions with a condition on ghost packet fields (the frozen packet-lifetime rule, now covering both Data and Ack packets). Is a ghost-guarded environment step acceptable as a frozen fabric assumption? The alternative is an explicit Expire step plus a requester timer counter, which adds state and time.
- ring_reduce_scatter now states its goal with WindowSum instead of ColSum, so problem.dfy needs no proved helper outside the spec. Confirm that the card's 'the N-window covers every rank once' is enough for 'spec says what is meant', or keep ColSum and have the checker accept a given proved lemma.
- Lean 22 covers Dally–Seitz, ring all-reduce and 1F1B in general. Dafny now has three deadlock problems: a static ring rank (medium), a dynamic lossless ring that never gets stuck (hard) and a static 2D DOR torus (hard). If one must go, drop the torus and fold its turn lemma into a milestone note.
- Time budgets to validate in the learner simulation: rc_responder_epsn, ring_reduce_scatter and pipeline_1f1b_stage_memory may run past 20 min. If they do, give the second invariant or the count-over-concatenation lemma in the SKELETON rather than re-tiering. The atomic_replay_cache budget depends on Inv being learner-written: with Inv given, it is about 8 proof lines.
- pm_log_append_program and write_ack_is_not_durable name the IBTA 1.5 FLUSH verb. Decide whether the card should also mention the older READ-after-WRITE flush trick, which gives only placement unless DDIO is off, or keep it out to avoid ambiguity.
- Medium count is 13, against a target of about 12, after hierarchical_allreduce was retiered from hard and atomic_replay_cache was added. all_to_all_pairwise_exchange is the weakest medium because of its overlap with M33 (transpose). Drop it if the step-major invariant does not feel new in the pilot.

<details><summary>Reviewer's changes to the draft</summary>

- Dropped link_credit_flow_control (medium): it duplicates Dafny 12 M098 absolute_credit_limits (the same named IB FCTBS/FCCL subset, one VL, unbounded counters, lossy/dup/reorder channel for FC updates, the same invariant). Removed link credits from the scope and the named subset, and pointed to Dafny 12.
- Added atomic_replay_cache (medium): a duplicate FETCH_ADD is answered from the responder's saved result and never re-executed, plus a witness that a naive re-executing responder double-counts. Probed: with Inv given, the stub fails and about 8 lines suffice, so Inv is learner-written to make the tier honest.
- Added lossless_ring_deadlock_freedom (hard): the dynamic meaning of VL deadlock freedom, where every reachable non-empty state has an enabled move, plus a one-VL reachable deadlock witness. Probed: InvStep is automatic once Inv is right, and NotStuck needs a 45-line max-rank argument that verifies, so Inv is learner-written.
- Retiered hierarchical_allreduce from hard to medium. With phases defined by their results it is just SumSwap plus ColSumConcat (about 20 min). Replaced its 'frame' clause, which was true by definition, with a non-interference statement about the inter-node phase.
- write_ack_is_not_durable: replaced the trivial 'read after write returns the value' clause with the refinement invariant visible == ApplyW(persistent, pending, all true) and a 'no out-of-thin-air crash values' clause.
- fence_read_then_send: froze that READ responses land in post order (RC response order). Without it, two READs into the same laddr could land out of order and the theorem would be false.
- ring_reduce_scatter: restated the goal with WindowSum, so problem.dfy needs no proved helper outside the spec. WindowIsColumn stays a milestone of ring_allreduce.
- Added the modeling rule that spec functions referenced by method ensures must be `ghost function` (probed: a ghost function call in a method body is rejected), so the learner cannot copy them. Applied it to EPsn, SignaledIds and MaxAck.
- rc_transport_psn24: extended the lifetime guard to AckPkts (without it, old ACKs violate ChannelOK when nxt advances), and added the stale-ACK rejection fact to the AckPreserves milestone. Stated the contrast with Dafny 12 H053.
- pipeline_1f1b_stage_memory: replaced the GPipe test, which was about a different order, with a tightness test showing the S - s bound is attained. pipeline_1f1b_timing: added a makespan tightness test. Re-simulated the closed form for S <= 8 and M <= 12 with 0 violations.
- all_to_all_pairwise_exchange: froze the step-major loop order and added an onto lemma (StepIsPermutation), to separate it from existing M33 Matrix transpose. The overlap is noted.
- rdma_rw_lock: added the BackingOff PC that the reader retry protocol needs, and the readerTokens <= N bound in TokenInv.
- features_checked: re-verified 9 claims (psn24 empty-body Agrees, symbolic %, Fwd/Back, ghost Next, multiset trigger crash, Std missing, partial-lambda seq comprehension, ghost function in a method, plus the new probes). Corrected the symbolic % evidence: bounded injectivity (s < N) verifies, while the unbounded and distinctness forms run out of resources. Noted that a parameterless enum Step compiles a non-ghost Next. Added the `old` reserved-field-name trap (parse error) as a modeling rule.
- Kept the target shape at 3 easy, 13 medium and 7 hard. Reordered the entries into teaching order: QP and transport, then atomics and locks, then persistence and ordering, then collectives, then pipeline, then deadlock.

</details>
