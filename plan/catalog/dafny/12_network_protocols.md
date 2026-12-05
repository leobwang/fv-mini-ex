# Dafny 12 · Network protocols

Catalog section for `dafny/medium|hard/12_network_protocols/` (warm-ups in `dafny/easy/`). Part of `plan/BUILD_SPEC.md`; index and change log in [`../dafny.md`](../dafny.md). Source: catalog run, reviewed.

## Topic conventions

**Topic conventions** (from the pilot: E111, E112, M138. The learner solved M138 in 4 runs, PASS on its first real verification, in about 5-8 min. It saw H2's tail and H3 by accident, so the run was not fully hint-free.)

- **Precedence:** the Modeling rules above apply, with §3.7 on top. The M138 catalog entry ("write the body of Inv", 2-3 min) is out of date. As built, `Inv` is frozen, `InvInit` and `InvNext` are given already proved inside the spec (they verify with empty bodies), and the hole is `InvSafe` (8-12 min). Obligation names are `InvInit`, `InvNext`, `InvSafe` (not topic 11's `InitInv`/`InvStep`).
- **Layout:** four files per problem: `problem.dfy`, `solution.dfy`, `guide.dfy`, `cheatsheet.md`. Easy problems live in `dafny/easy/E1xx_<slug>/`. Medium and hard problems live in `dafny/medium|hard/12_network_protocols/<ID>_<slug>/`.
  - problem/solution have no module and no imports, and no `Std`, so each problem defines its own `Option`. The guide is `module <ID>Guide { … }`.
  - Header line: `// ID | Title | time | tags`, then GOAL, then GUIDE.
  - Each lemma with a hole gets its own `/* SKELETON · Name */`, placed just before its own `// BEGIN SPEC … // END SPEC` region. That region holds only the signature (M138: one big spec region, then the SKELETON, then a spec region for `InvSafe`).
  - HINTS H1-H3 go after the spoiler rule. The solution has `// WHY:` comments. The cheatsheet links `ANNOTATION_EFFECTS.md` at `../../` (easy) or `../../../` (medium/hard).
- **State-machine shape (names repeated verbatim):**
  - `datatype State = State(…, net: set<Msg>)` (E111 calls its message type `Seg`). `ghost predicate Init(s)` is written as `s == State(literal)` or as a per-field equality.
  - One action predicate per protocol step: `ghost predicate Step(s: State, s': State, params…) { && WF(s) && guard && s' == s.(f := …) }`. Received messages and indices are explicit params.
  - `Next` is `|| (exists u: AS :: A(s, s', u)) || (exists u: AS, m: Msg :: B(s, s', u, m))`. Type every bound variable: an untyped variable over a subset type becomes `int`.
  - `ghost predicate WF(s)` (every per-node seq has length `N`). `Safety` includes `WF(s)`.
  - `ghost predicate IsTrace(t: seq<State>) { |t| >= 1 && Init(t[0]) && forall k :: 0 <= k < |t| - 1 ==> Next(t[k], t[k + 1]) }`.
  - Medium `Inv` is a conjunction, one conjunct per line: `WF`, a fact about each node's state, and `forall m :: m in s.net ==> P(m)` for messages in flight.
- **Routing:** `const N := 4`, and the node type is `type AS = i: int | 0 <= i < N` (later problems use `type Node = i: int | 0 <= i < N`, same form). Origin/destination is 0. `Adj(a, b)` is a frozen predicate. M138's path predicates are reused verbatim where they apply: `NoRepeat`, `ValidPath(u, p)` (global) and `Route(u, p)` (hop-by-hop, `decreases |p|`).
  - `N` means two different things: the node count in routing, and the size of the number space in wire problems (E112: `N = 0x1_0000_0000`, `HALF = 0x8000_0000`, `type Serial = x: int | 0 <= x < N`). No problem uses both. If one must, the modulus keeps `N`.
- **Channel model:** the GOAL names the model, e.g. "Channel model: SetNetwork.", then says in words: "net is the set of every message ever sent; sending adds to it, receiving needs m in net and never removes it (so messages may be lost, duplicated, reordered or delayed)". In code, send is `net + {m}` and receive is `m in s.net`. LossyFifo and ReliableFifo follow the Modeling rules: `c + [m]`, `c[0]`/`c[1..]`, `DropAt`. There is no crash model and no leakage model in this topic.
- **Guide placeholders:** never use TCP, serials, ASes, routes or adjacency.
  - A toy message exchange is allowed only when the construct taught is the step/trace mechanics itself. E111 does this: ping/pong `G(cli: Phase, served, net: set<Msg>)` with `Msg = Ping(n) | Pong(n)`, `Phase = Idle | Waiting | Done`, and `GInit`/`Send`/`Serve`/`Hear`/`GNext`/`GTrace`. Guide state-machine names take a `G` prefix.
  - Otherwise use plain seq/int objects. E112: `Hand`/`Beats` (rock-paper-scissors), and `K = 0x100`, `Byte`, `Near`. M138: `Down`/`Falls`, `Hops(x, p)`, `Climb`/`Rising` (to 10), and `Team(start, path)`.
- **Measured facts:**
  - The verifier never picks a witness. Each receive step in a trace needs `assert Step(s_i, s_i+1, m)`. A step without a parameter is checked on the literals with no help: datatype literals equal `s.(f := …)` updates, and set literals are equal whatever their order.
  - An `exists` over several variables needs the whole body asserted. Asserting one conjunct leaves a variable unpinned, and the postcondition error remains.
  - Predicates and arithmetic on hex literals are evaluated with no help. `bv32` runs out of resource, so use `int` with `%`.
  - M138: `Inv := Safety` fails `InvNext`. A hop-by-hop `Route` Inv plus the `net` conjunct makes `InvInit` and `InvNext` automatic (one unfolding). The global property needs an induction helper (`lemma {:induction false} … decreases |p|`, recursive call on `(p[1], p[1..])`) plus a `forall u: AS | … { L(u, …); }` statement.
  - With `decreases |p|` and no `{:induction false}`, automatic induction closes the helper with an empty body. Always ask for `{:induction false}`.
  - When the first parameter is a subset type (`AS`), a missing `decreases` gives 1 termination error. When it is `int`, it gives 2 (the second is "bounded below by 0").
  - Deleting a guard (`u !in m.path`, `Adj(u, m.from)`, `best[u] != []`) breaks `InvNext` with one postcondition error. Its related location is `Inv`'s `best` conjunct. Use this as the domain-lesson trap.
- **Recurring traps:** `seq` is a keyword ("invalid formal-parameter name in datatype constructor"), so the field is named `sn`. `rcv` is the next number expected. `net` only grows. Points exactly `HALF` apart are not "before" either way. `N` is not a `Serial`.
- **SKELETON and checkpoints:**
  - Numbered steps, each ending with right-aligned entry refs (`R1, W1`).
  - A `Checkpoints.` paragraph quotes the exact message, where it is reported, the related locations, and the error count, for the stub and for each step removed from the solution. The learner re-measured M138's two solution checkpoints and both matched exactly.
- **Learner findings to act on:**
  - M138 was close to fill-in-the-blanks. The SKELETON gave the helper's requires/ensures and the call `(p[1], p[1..])`, and the cheatsheet's Cheatsheet table repeated `if |p| > 1 { L(p[1], p[1..]); }` and `forall u: T | R(u) { L(u, f(u)); }`.
  - In later mediums the SKELETON names roles and the idea of the measure, not exercise-shaped code. Cheatsheet rows quote guide objects (`R1_falls(p[1..])`), not the exercise's call. Each medium leaves at least one real decision to the learner, such as which conjunct to add, which witness to pick, or which helper to state.
  - Learner prompts must strip the HINTS block without printing it, e.g. `sed -i '/HINTS (spoilers/,$d'`. Running `tail` to find where the block ends is how the hints leaked.
  - memguard refused one run ("NOT STARTED: waited 90s for 8G"). It counts as a verifier run, but no stub checkpoint was measured in that run.


**Scope:** Dafny topic 12 teaches safety proofs for network protocols modeled as spec-level state machines over explicit, frozen channel models. It covers reliable delivery (alternating bit, Go-Back-N with 3-bit numbers, selective repeat), TCP connection management (FSM, handshake, graceful close), sequence-number wrap-around (RFC 1982, QUIC packet-number decoding), flow control (credits, token bucket), routing (BGP AS-path loop detection, distance vector, RIP count-to-infinity), and address/data-plane mechanisms (NAPT, DHCP leases, IP fragment reassembly). Boundaries: leader election, consensus, 2PC, clocks and CRDTs stay in topic 11; RC-specific Go-Back-N (24-bit PSN, NAK) and end-to-end RDMA credits stay in topic 18; longest-prefix match on a trie is topic 03 (H023); no `refines`/abstract modules (topic 09); packet byte parsing and checksums stay with Verus 14. Liveness (eventual delivery, convergence) is out of scope.

**Libraries and features:** Dafny 4.11.0 core language only: datatypes with record update `s.(f := e)` and ghost constructor fields, ghost predicates/functions, seq/set/multiset/map, seq prefix `<=`, slices, `exists` with witness asserts, `:|`, `{:induction false}` lemmas, `forall` statements, while loops that build traces, subset types (`type Node = x: nat | x < N`), `const`, int `%` with constant moduli. No standard library: the checker runs `dafny verify` without `--standard-libraries`, so `Std.Wrappers` does not exist and every problem defines its own `Option`. No bitvectors for 32-bit numbers (bv32/int conversion lemmas run out of resource). Use `int` with `%` instead.

**Modeling rules** (every problem in this topic states these):

- State machine shape: a frozen `datatype` state, `ghost predicate Init(s)`, one named action predicate per protocol step with its message/index as an explicit parameter, and `ghost predicate Next(s, s')` as their disjunction (`exists m ::` for parameters). Safety is `ghost predicate Safety(s)`. Safety only: no liveness, fairness or 'eventually'. Counterexamples and witnesses use `ghost predicate IsTrace(t: seq<S>)` (|t| >= 1, Init(t[0]), Next between consecutive states). Align the name with topic 11's `IsBehavior` at integration.
- Invariants by tier (BUILD_SPEC §3.7). Medium protocol problems freeze `Inv`. Obligations among InvInit, InvNext and InvSafe that verify with an empty body are given already proved inside the spec region (DESIGN §12 rule 6a: every spec region with a hole must fail on its own). Only the failing obligations are holes. Hard protocol problems freeze only the state, Init, Next, Safety, IsTrace and `lemma {:induction false} TraceSafe(t) requires IsTrace(t) ensures forall k :: 0 <= k < |t| ==> Safety(t[k])`. `ghost predicate Inv(s)` is declared outside the spec with body `true // TODO`. The milestones are InvInit, InvNext and InvSafe over that Inv, plus at most two domain helpers. The SKELETON names the roles of Inv's conjuncts, never their formulas. Easy warm-ups may ask for a one-conjunct Inv body; there the Inv signature is frozen, the body is the hole, and the placeholder `true` fails InvSafe.
- There are exactly three channel models, named and frozen, and each GOAL says which one it uses. (1) ReliableFifo: `seq<Msg>`; send appends `c + [m]`; receive takes `c[0]` and leaves `c[1..]`. (2) LossyFifo: ReliableFifo plus `DropAt(c, c', j)`, meaning `j < |c| && c' == c[..j] + c[j+1..]`. The channel never duplicates or reorders; retransmission is the only source of copies. (3) SetNetwork: `set<Msg>` of everything ever sent; receive picks any member without removing it, which models loss, duplication, reordering and unbounded delay at once. Corruption is not modeled (it is assumed caught by a checksum, which makes it loss).
- Sequence numbers: abstract versions use unbounded `nat`. Wire versions carry `k % N`, with N frozen per problem (ABP: a bit `k % 2 == 1`; GBN: N = 8, W = 7; RFC 1982 serials: 2^32 as int; QUIC: 1-byte truncation, window 256, packet numbers < 2^62). Guards and updates read only wire fields. A message may carry the true number as a `ghost` constructor field for the proof.
- Payloads are `int`. The application stream is a constant `input: seq<int>` (or `D`) in the state. 'Reliable in-order delivery' means the receiver's output satisfies `out <= input` (seq prefix), plus a problem-specific extra such as `base <= |out|` (acked implies delivered).
- Time is an integer tick counter `now: nat` advanced only by an explicit `Tick` action. Retransmission timeouts are nondeterministic and always enabled, which is the strongest assumption for safety. Only timing problems (token bucket, DHCP) compare ticks in guards. There is one global clock with no drift.
- Fixed small instances first: GBN W = 7 / N = 8, SR W = 4, credit buffer B = 4, token bucket R = 2 tokens/tick and depth B = 5, a frozen 4-node DV cost table with destination 0, a 3-node RIP line with INF = 16, a 4-AS BGP topology with origin 0, 3 DHCP clients and 2 addresses, a NAPT pool of 8 ports. General n appears only in hard problems.
- Routing: costs are positive ints from a frozen table (in the state when links can fail). `INF` is a sentinel above every finite path cost (RIP: 16). `d[u] < INF` means reachable, the single destination is node 0, and next hops are `nh: seq<Node>`. Hop-following functions carry `decreases k`.
- Real specs are reduced to a subset named in the GOAL: TCP = RFC 9293 Fig. 5 without RST/ABORT (FSM medium); §3.5 old-duplicate-SYN rule with RST (handshake hard); §3.6 close including simultaneous close, no 2MSL expiry (close hard). RFC 1982 serial arithmetic with SERIAL_BITS = 32. QUIC = RFC 9000 Appendix A.3 decoding with pn_nbits = 8. BGP = RFC 4271 §9.1.2 AS_PATH loop detection only. RIP = RFC 2453 metric 16 with a 'next hop is always believed' rule, no split horizon. IP fragmentation = RFC 791 with byte offsets and MF. DHCP = RFC 2131 single server, no RENEW/REBIND, lease measured from the request send time. NAPT = RFC 4787 endpoint-independent mapping, no expiry.
- Integers only: no `real`, no floats. No `Std`: problems define `datatype Option<T> = None | Some(v: T)`. There is no REFERENCE card and no NOTE line (BUILD_SPEC §3.9). Traps go in cheatsheet.md, and `{:induction false}`/`{:trigger}` explanations go in one GOAL clause.

| ID | Title | Tier | Time | Was |
|---|---|---|---|---|
| E111 | Three-way handshake trace | easy | 2-3 min |  |
| E112 | Serial-number comparison is not an order | easy | 2-3 min |  |
| M138 | AS-path loop detection keeps BGP routes simple | medium | 2-3 min |  |
| M139 | TCP connection FSM keeps its history straight | medium | 10-15 min |  |
| M140 | Alternating bit fails over a reordering network | medium | 8-12 min |  |
| M141 | QUIC packet-number decoding | medium | 8-12 min |  |
| M142 | Selective-repeat receive ring | medium | 15-20 min |  |
| M143 | Incremental credits are conserved | medium | 8-12 min |  |
| M144 | Token bucket output obeys its arrival curve | medium | 10-15 min |  |
| M145 | Distance-vector routing stays loop-free (4 nodes) | medium | 6-10 min |  |
| M146 | RIP counts to infinity through a routing loop | medium | 12-18 min |  |
| M147 | IP fragment reassembly | medium | 15-20 min |  |
| M148 | NAPT mapping table stays a bijection | medium | 12-18 min |  |
| H082 | Alternating-bit protocol over a lossy FIFO | hard | 45-75 min |  |
| H083 | Go-Back-N with 3-bit sequence numbers | hard | 60-120 min |  |
| H084 | Selective repeat: in-order delivery and a bounded buffer | hard | 60-100 min |  |
| H085 | Handshake rejects old duplicate SYNs | hard | 90-120 min |  |
| H086 | FIN takes a sequence number: graceful close | hard | 45-75 min |  |
| H087 | Asynchronous distance vector is loop-free (n routers) | hard | 75-120 min |  |
| H088 | DHCP leases never double-assign an address | hard | 60-100 min |  |

#### E111 · Three-way handshake trace

`tcp_handshake_trace` · easy · 2-3 min

- **Spec:** A frozen client/server model over a SetNetwork has states {Closed, Listen, SynSent, SynRcvd, Established}, fixed ISNs (client 100, server 300), segments Syn(seq), SynAck(seq, ack) and AckSeg(seq, ack), and actions Connect, SrvSyn(m), CliSynAck(m) and SrvAck(m), where m is the received segment. Implement `method Handshake() returns (t: seq<S>)` with `ensures IsTrace(t) && t[|t|-1].c.st == Established && t[|t|-1].sv.st == Established`.
- **Constructs:** trace witness over IsTrace, `assert Action(s_i, s_i+1, m)` to supply an existential message witness, datatype and set literals
- **Notes:** Probe e1.dfy: the trace without witness asserts FAILS, and with three witness asserts it passes. The GOAL lists the five states' field values. The learner writes the trace and the three asserts. Warm-up for abp_reordering_counterexample and rip_count_to_infinity.

#### E112 · Serial-number comparison is not an order

`rfc1982_serial_numbers` · easy · 2-3 min

- **Spec:** Frozen RFC 1982 arithmetic with SERIAL_BITS = 32 on `type Serial = x: int | 0 <= x < 0x1_0000_0000` defines `SLt(a, b) := (a < b && b - a < 2^31) || (a > b && a - b > 2^31)`. A frozen, already-proved lemma Agree states that SLt matches true order for unwrapped numbers less than 2^31 apart. Prove `NotTransitive: exists a, b, c :: SLt(a, b) && SLt(b, c) && SLt(c, a)` and `Incomparable: exists a, b :: a != b && !SLt(a, b) && !SLt(b, a)`.
- **Constructs:** existential witness by assert of an instance, int `%`-free wrap-around comparison
- **Notes:** Probe rev/serial.dfy: both fail with empty bodies and pass with one witness assert each (0, 0x5000_0000, 0xA000_0000; and a, a + 2^31). Domain lesson for the cheatsheet: this is why TCP/QUIC windows must stay below half the number space. Warm-up for quic_packet_number_decode and gbn_mod8_lossy_fifo. It uses ints, not bv32, which runs out of resource.

#### M138 · AS-path loop detection keeps BGP routes simple

`bgp_as_path_invariant` · medium · 2-3 min

- **Spec:** Four ASes (frozen adjacency: every pair except 0-2; origin AS 0) exchange Adv(from, path) over a SetNetwork. Announce(u) sends best[u]. Recv(u, m) accepts when Adj(u, m.from), `u !in m.path` (RFC 4271 §9.1.2 loop detection) and the path is shorter, and sets best[u] := [u] + m.path. Safety: every nonempty best[u] is ValidPath(u, ·): it starts at u, ends at 0, has no repeated AS, and consecutive ASes are adjacent. Write the body of the frozen-signature `ghost predicate Inv(s)` so the frozen InvInit, InvNext and InvSafe (empty bodies) verify.
- **Constructs:** inductive invariant triple, strengthening Safety with a quantified in-flight message conjunct
- **Notes:** Probe rev/bgp.dfy: Inv := Safety fails InvNext, and adding `forall m :: m in s.net ==> ValidPath(m.from, m.path)` makes all three automatic. The placeholder `true` fails InvSafe. Guide experiment (cheatsheet Traps): dropping the `u !in m.path` guard breaks InvNext, which is the domain lesson. This replaces the draft's abstract counter model with a real protocol; it teaches the same construct.

#### M139 · TCP connection FSM keeps its history straight

`tcp_fsm_history_invariant` · medium · 10-15 min

- **Spec:** A frozen `function Step(h: H, e: Ev): H` implements the RFC 9293 Fig. 5 subset (11 states; events AppOpenActive/AppOpenPassive/AppClose/RcvSyn/RcvSynAck/RcvAckOfSyn/RcvFin/RcvAckOfFin/Timeout2MSL; no RST/ABORT; unlisted pairs leave h unchanged). Opening from Closed starts a fresh incarnation with all flags false. Ghost history flags synSent, synAcked, finSent, finRcvd and finAcked are set by their transitions, and `Run(h, evs)` folds Step. Prove `lemma {:induction false} Main(evs) ensures Safety(Run(Start, evs))`, where Safety is: TimeWait ==> finSent && finRcvd && finAcked; CloseWait ==> finRcvd && !finSent; Established ==> synSent && synAcked && !finSent && !finRcvd.
- **Constructs:** transition function by `match (state, event)`, fold over seq<Ev>, generalized helper lemma (strengthened induction hypothesis) with a recursive call, per-state fact table
- **Notes:** This is not an Init/Next triple. The frozen spec is Step, Run, Safety and Main, so §3.7's frozen-Inv rule does not apply. The work is generalizing the induction (DESIGN §2 'an induction with a helper lemma'). The SKELETON names the per-state facts in words, and H3 gives the table. Probe m1.dfy (rerun): Safety alone fails, auto-induction fails, and the per-state table (Listen, SynSent/SynRcvd, FinWait1, FinWait2, Closing, LastAck, plus finAcked ==> finSent) closes it with a 1-line recursion. StepInv is automatic. Trap: the frozen Step must reset flags on reopen from Closed, or Safety is false.

#### M140 · Alternating bit fails over a reordering network

`abp_reordering_counterexample` · medium · 8-12 min

- **Spec:** A frozen alternating-bit protocol runs over a SetNetwork instead of a FIFO channel. The sender keeps index i and sends D(i % 2 == 1, input[i]). The receiver appends m.v iff m.b == (|out| % 2 == 1) and acks A(m.b). The sender advances on an ack equal to its bit. Init fixes input = [10, 20, 30]. Implement `method Counterexample() returns (t: seq<S>)` with `ensures IsTrace(t) && !(t[|t|-1].out <= t[|t|-1].input)`.
- **Constructs:** choosing a bad schedule, counterexample trace, witness asserts for message-parameterized steps, refuting a seq prefix with a concrete index
- **Notes:** Probe rev/abpset.dfy: a 7-state trace verifies (send 0; deliver; ack; send 1; deliver; re-deliver the stale D(false, 10), accepted because |out| = 2). It needs the witness asserts plus `assert s6.out[2] != s6.input[2];`, since Dafny does not refute `<=` without a concrete index (cheatsheet Traps). Domain lesson: 1-bit numbers need FIFO, which motivates abp_lossy_fifo. The stub leaves t unassigned.

#### M141 · QUIC packet-number decoding

`quic_packet_number_decode` · medium · 8-12 min

- **Spec:** Following RFC 9000 Appendix A.3 with a frozen 1-byte encoding (window 256, half-window 128, packet numbers < 2^62), implement `method Decode(largest: int, truncated: int) returns (pn: int)` requiring `-1 <= largest < 2^62 - 1 && 0 <= truncated < 256`. It must ensure `0 <= pn < 2^62`, `pn % 256 == truncated`, and that pn is a closest valid candidate to expected = largest + 1: `forall q :: 0 <= q < 2^62 && q % 256 == truncated ==> Abs(pn - expected) <= Abs(q - expected)`.
- **Constructs:** int `%` with a constant modulus, case analysis on window edges, optimality (closest-candidate) postcondition, the boundary cases at 0 and 2^62
- **Notes:** Probe rev/quic2.dfy: the RFC's 3-branch code (candidate = expected - expected % 256 + truncated, then +256 / -256 with the 2^62 and >= 256 guards) verifies with no assertions. So the work is getting the algorithm and its edge guards right; without them the closest-candidate postcondition fails. The stub `pn := truncated` fails (rev/quic.dfy). Keep the boundary guards in the spec domain: dropping `candidate < 2^62 - 256` breaks `pn < 2^62` (cheatsheet Traps). It differs from rfc1982_serial_numbers, which is a comparison with witnesses, not decoding.

#### M142 · Selective-repeat receive ring

`sr_ring_buffer_receiver` · medium · 15-20 min

- **Spec:** A selective-repeat receiver with W = 4 stores out-of-order packets in `slots: seq<Option<int>>` of length W, with packet k in the window [rb, rb + W) in slot k % W. Implement `method Receive(r: Rcv, k: nat, v: int, ghost input: seq<int>) returns (r': Rcv)` requiring Valid(r, input) (|slots| == W; every filled slot equals input at its true number; `r.out == input[..r.rb]`), k < |input| and v == input[k]. It stores k if k is in the window, then delivers the contiguous run with a loop. Ensures: Valid(r', input), r'.rb >= r.rb, slot r'.rb % W is empty, and no loss (every j in [r.rb, r.rb + W) that was buffered or equals k satisfies j < r'.rb or is buffered in r').
- **Constructs:** ghost abstraction `Buffered(r): map<nat,int>` by map comprehension over the window, modular slot index, delivery while-loop with invariant, Option
- **Notes:** The no-loss and empty-next-slot postconditions rule out returning r unchanged and storing without delivering. Key fact: k % W is injective on [rb, rb + W). Classic trap: clear slot rb % W before advancing rb. This is the data structure only; the end-to-end protocol is selective_repeat_set_network. Not probed: the builder must measure it at 5M.

#### M143 · Incremental credits are conserved

`credit_conservation_fifo` · medium · 8-12 min

- **Spec:** In link-level credit flow control with buffer B = 4 over two ReliableFifo channels, the sender holds credits c and sends only when c > 0 (c := c - 1). The receiver's occupancy q grows on receipt. Free(n), with 0 < n <= q, frees n slots and sends Credit(n), and the sender adds n on receipt. The frozen invariant is the conservation law `Inv(s) := c + |data| + q + Sum(credits) == B` with head-recursive Sum. InvInit and InvSafe (Inv ==> q <= B) are given proved. Prove InvNext.
- **Constructs:** frozen conservation invariant, spec function Sum over a channel's contents, Sum-of-append induction lemma (learner helper), `:|` to name the step parameter
- **Notes:** Probe rev/credit.dfy: InvNext with an empty body fails; Sum(s + [x]) == Sum(s) + x is not proved automatically. With the SumAppend induction and one call in the Free case, it verifies. The receive-credit step needs nothing, since Sum unfolds at the head. Cheatsheet Traps: over a SetNetwork, a duplicated Credit(n) breaks conservation, and absolute monotone limits (InfiniBand FCCL, the TCP window right edge) fix it. That variant was a draft medium, but rev/abs.dfy shows it is automatic once Inv is frozen.

#### M144 · Token bucket output obeys its arrival curve

`token_bucket_arrival_curve` · medium · 10-15 min

- **Spec:** A frozen greedy token-bucket shaper (R = 2 tokens/tick, depth B = 5, starting full) is given per tick. `State(arr, t)` is the (tokens, backlog) before tick t, and `Out(arr, t) = min(backlog + arr[t], min(B, tokens + R))` is what tick t sends. `SumOut(arr, i, j)` is the sum of Out over [i, j). Prove `lemma {:induction false} Conforms(arr, i, j) requires i <= j <= |arr| ensures SumOut(arr, i, j) <= B + R * (j - i)`, the (σ = B, ρ = R) arrival curve of network calculus.
- **Constructs:** generalized induction lemma carrying the token state (`SumOut(i, j) + tok(j) <= tok(i) + R * (j - i)`), recursive spec functions over tick indices, `{:induction false}`
- **Notes:** Probe rev/tb.dfy at 5M: the empty Conforms fails. The generalized lemma Gen (1-line recursion on j) plus TokBound (tok <= B) proves it. Freezing the shaper rules out 'send nothing', unlike a method spec. This replaces the draft's unprobed seq-recursive Shape. Fixed R and B keep the arithmetic linear. Time is ticks; no floats.

#### M145 · Distance-vector routing stays loop-free (4 nodes)

`dv_loop_free_four_nodes` · medium · 6-10 min

- **Spec:** A frozen 4-node topology (positive integer cost table, INF sentinel, destination 0) runs atomic Bellman-Ford updates: Update(u, v) sets d[u] := Cost(u, v) + d[v] and nh[u] := v when strictly better. The frozen Inv is WF ∧ d[0] == 0 ∧ nh[0] == 0 ∧ 0 <= d <= INF ∧ (u != 0 ∧ d[u] < INF ==> Adj(u, nh[u]) ∧ d[u] >= Cost(u, nh[u]) + d[nh[u]]). InvInit and InvNext are given proved. Prove InvSafe: Inv(s) ==> LoopFree(s), where every u with d[u] < INF satisfies `Hop(s, u, 3) == 0`.
- **Constructs:** unfolding a recursive Hop function, forall statement, using strict decrease of d along next hops on a small instance
- **Notes:** Probe m10.dfy: with this Inv, InvInit/InvNext are automatic (so they are given proved per rule 6a), and the empty InvSafe fails. It passes with `forall u: Node | s.d[u] < INF ensures Hop(s, u, 3) == 0 { var u1 := s.nh[u]; var u2 := s.nh[u1]; var u3 := s.nh[u2]; assert Hop(s, u, 3) == u3; }`. Hop carries `decreases k`. Safety relies on static costs: rip_count_to_infinity breaks that, and dv_async_loop_freedom generalizes it.

#### M146 · RIP counts to infinity through a routing loop

`rip_count_to_infinity` · medium · 12-18 min

- **Spec:** On the frozen line 0 - 1 - 2 (unit costs, RIP INF = 16, destination 0), the state holds link status up01, d and nh, starting converged (d = [0, 1, 2], nh = [0, 0, 1]). LinkDown sets up01 := false and d[1] := INF if nh[1] == 0. Update(u, v) computes m := min(INF, Cost(u, v) + d[v]) and is enabled when nh[u] == v (the next hop is always believed) or m < d[u]; it sets d[u] := m and nh[u] := v. Implement `method CountToInfinity() returns (t: seq<S>)` with `ensures IsTrace(t) && |t| >= 3 && Loop12(t[2]) && t[|t|-1].d[1] == INF && t[|t|-1].d[2] == INF`, where Loop12 means nh[1] == 2 && nh[2] == 1.
- **Constructs:** counterexample trace built by a while loop, IsTrace loop invariant over a growing seq, witness asserts per appended step, decreases on a counting metric, state-dependent cost table
- **Notes:** Probe rev/rip.dfy at 5M: LinkDown, then Update(1, 2) forms the loop, then a loop appends Update(2, 1) and Update(1, 2) per iteration. Invariant: `IsTrace(t) && s == t[|t|-1] && Loop12(s) && 2 <= s.d[2] <= INF && s.d[1] == Min(INF, s.d[2] + 1)`, with `decreases 2 * INF - s.d[1] - s.d[2]`. Without the two witness asserts, the loop invariant fails. Reshaped from the draft's dv_count_to_infinity_loop, whose 2-step trace was easy-sized. Domain lesson: why RIP's infinity is 16.

#### M147 · IP fragment reassembly

`ip_fragment_reassembly` · medium · 15-20 min

- **Spec:** Fragments `Frag(off: nat, data: seq<int>, mf: bool)` of a ghost datagram payload P satisfy frozen FragOf(P, f): |data| > 0, data == P[off..off + |data|], mf == (off + |data| < |P|) (RFC 791 subset, byte offsets). They may arrive duplicated or reordered. Implement `Add(rs, f, ghost P)`, which copies f's bytes into `buf: map<nat,int>` with a loop and, when !mf, sets total := Some(off + |data|). Also implement `TryAssemble(rs, ghost P) returns (r: Option<seq<int>>)`. Both preserve Consistent(rs, P): every buffered byte equals P at its index, and a known total equals |P|. Add ensures f's indices are in buf and old entries are kept. TryAssemble ensures `r.Some? ==> r.v == P` and `r.None? ==> rs.total.None? || exists i :: 0 <= i < rs.total.v && i !in rs.buf`.
- **Constructs:** map update in a loop, Option, building a seq in a loop, extensionality `r == P`, 'not found implies a missing byte' postcondition
- **Notes:** Domain point: the total length is known only from the MF = 0 fragment. The None postcondition rules out a TryAssemble that always fails. Overlaps are consistent by FragOf, so there is no conflict handling (cheatsheet Traps). Not probed: the builder must measure both loops at 5M and move the problem to the top of the band if needed.

#### M148 · NAPT mapping table stays a bijection

`napt_mapping_table` · medium · 12-18 min

- **Spec:** A NAPT (RFC 4787 endpoint-independent mapping, no expiry) keeps `out: map<Endpoint, nat>` and `inb: map<nat, Endpoint>` over the port pool [LO, LO + 8). Valid means the maps are mutually inverse and every port is in the pool. Implement `method Translate(t, src) returns (t', p: Option<nat>)`, which reuses src's mapping or searches the pool with a loop for a free port. Ensures: Valid(t'); existing mappings unchanged; `p.Some? ==> t'.out[src] == p.v && t'.inb[p.v] == src && t'.out.Keys == t.out.Keys + {src}`; `p.None? ==> src !in t.out && (forall q :: LO <= q < LO + 8 ==> q in t.inb) && t' == t`.
- **Constructs:** two-map inverse invariant, search loop with an 'all ports below the cursor are used' invariant, Option result, map update preserving injectivity
- **Notes:** Safety content: return traffic to an external port reaches exactly its owner, and mappings are stable. The None branch must prove exhaustion. The Keys equation (added in review) forbids inserting junk mappings. 'Lowest free port' is not part of the spec, so the GOAL does not promise it. Endpoint = datatype Endpoint(ip: nat, port: nat). Not probed.

#### H082 · Alternating-bit protocol over a lossy FIFO

`abp_lossy_fifo` · hard · 45-75 min

- **Spec:** The alternating-bit protocol runs over two LossyFifo channels. The sender keeps an unbounded index i, may (re)send D(i % 2 == 1, input[i]) while i < |input|, and on dequeuing an ack equal to its bit sets i := i + 1. The receiver dequeues D(b, v), appends v iff b == (|out| % 2 == 1), and always enqueues A(b). Both channels may DropAt any index. Frozen: state, Init, actions, Next, Safety `out <= input`, IsTrace and `TraceSafe`. Inv is learner-designed.
- **Constructs:** designing a phase-disjunction invariant, block-shaped channel predicates over seq indices (all old-bit then all new-bit), LossyFifo, trace induction from the three obligations
- **Milestones:**
  1. `ghost predicate TwoBlocks<T>(c: seq<T>, x: T, y: T)` (body hole): every element is x or y, and no x follows a y.
  2. InvInit: Init(s) ==> Inv(s).
  3. InvNext: Inv(s) && Next(s, s') ==> Inv(s').
  4. InvSafe: Inv(s) ==> Safety(s).
- **Notes:** Solution path: Inv = out <= input ∧ i <= |input| ∧ (i == |input| ==> settled) ∧ (phase A: |out| == i, TwoBlocks(dc, Prev, Cur), all acks carry the previous bit) ∨ (phase B: |out| == i + 1, all data is Cur, TwoBlocks(ac, prev bit, cur bit)). Probe rev/abp.dfy at 5M: with this Inv, all three obligations verify with EMPTY bodies, so the time is in designing Inv from failing-conjunct feedback. rev/abp2.dfy confirms the Inv is non-vacuous. Retimed from 60-90 because no per-action proofs are needed. abp_reordering_counterexample shows why FIFO is needed.

#### H083 · Go-Back-N with 3-bit sequence numbers

`gbn_mod8_lossy_fifo` · hard · 60-120 min

- **Spec:** Go-Back-N with W = 7 runs over LossyFifo data and ack channels with wire numbers mod 8. The messages are `DMsg(w, v, ghost k)` and `AMsg(w, ghost a)`. The sender sends D(nxt % 8, input[nxt], nxt) when nxt < base + W and nxt < |input|, keeps hi = highest sent + 1, goes back (nxt := base) on Timeout, and decodes an ack as a := base + ((w - base) % 8): if a <= hi, then base := a and nxt := max(nxt, a). The receiver accepts iff w == |out| % 8 and acks |out'| % 8. Frozen: Safety `out <= input && base <= |out|`, IsTrace, TraceSafe. Inv is learner-designed.
- **Constructs:** FIFO pairwise ordering invariant (`dc[j].k < dc[l].k + W` for j < l), sliding lower bound `|out| <= k + W`, monotone ack channel, mod-8 decoding, ghost constructor fields, drop preservation
- **Milestones:**
  1. InvInit: Init(s) ==> Inv(s).
  2. InvNext: Inv(s) && Next(s, s') ==> Inv(s').
  3. InvSafe: Inv(s) ==> Safety(s).
  4. AcceptIsNext: Inv(s) && s.dc != [] && s.dc[0].w == |s.out| % 8 ==> s.dc[0].k == |s.out| (the wire match is the true match).
  5. AckIsTrue: Inv(s) && s.ac != [] ==> base + ((s.ac[0].w - base) % 8) == s.ac[0].a.
- **Notes:** Solution path (probed: rev/gbn8.dfy, 15 verified at 5M): Inv = Safety ∧ base <= nxt <= hi ∧ |out| <= hi <= base + W ∧ hi <= |input| ∧ per-data (w == k % 8, v == input[k], |out| <= k + W, k < hi) ∧ pairwise data `dc[j].k < dc[l].k + W` ∧ per-ack (w == a % 8, base <= a <= |out|) ∧ acks non-decreasing. InvNext needs only `WireMatch(m.k, |s.out|)` and `AckDecode(...)` calls, which are automatic at N = 8. The empty InvNext runs out of resource. Dropping the pairwise FIFO conjunct fails, so over a SetNetwork the protocol is unsafe (cheatsheet Traps). The variable-modulus versions of the decoding lemmas run out of resource (rev/wm.dfy), so keep N = 8 fixed. The unbounded-number GBN medium was dropped (automatic once Inv is frozen); its lesson ('unbounded numbers tolerate reordering') becomes a cheatsheet remark here.

#### H084 · Selective repeat: in-order delivery and a bounded buffer

`selective_repeat_set_network` · hard · 60-100 min

- **Spec:** Selective repeat with W = 4 and unbounded numbers runs over a SetNetwork. The sender keeps an acked set and sb = least unacked, and may send any k in [sb, sb + W) not yet acked. The receiver keeps rb, `buf: map<nat,int>` and out. It buffers k when rb <= k < rb + W, delivers the contiguous run starting at rb (frozen DeliverRun function), and acks every received k below rb + W individually. Frozen: Safety `out <= input && |buf.Keys| <= W && sb <= rb`, IsTrace, TraceSafe. Inv is learner-designed.
- **Constructs:** received-set reasoning (acked k ==> k < rb or k in buf), contiguous-delivery function, cardinality of a subset of an interval (user induction), map invariants, per-packet ack invariant
- **Milestones:**
  1. SubCard: s <= Interval(lo, n) ==> |s| <= n (with IntervalCard; not automatic).
  2. DeliverRun preserves 'buffered entries equal input' and out == input[..rb], and leaves rb' !in buf'.
  3. InvInit: Init(s) ==> Inv(s).
  4. InvNext: Inv(s) && Next(s, s') ==> Inv(s').
  5. InvSafe: Inv(s) ==> Safety(s).
- **Notes:** Solution path: Inv = Data(k, v) in net ==> v == input[k] && k < sb + W; Ack(k) in net or k in acked ==> k < rb || k in buf; buf keys in [rb, sb + W) and so in [rb, rb + W); out == input[..rb]; sb <= rb (rb !in buf after delivery, so rb is unacked). Probe rev/card.dfy confirms the subset-cardinality pattern needs SubCard + IntervalCard. The full solution is not probed: the builder must run it at 5M before freezing. The mod-N (W <= N/2) version is excluded (open question). It differs from sr_ring_buffer_receiver, which covers the ring data structure only.

#### H085 · Handshake rejects old duplicate SYNs

`tcp_handshake_old_duplicates` · hard · 90-120 min

- **Spec:** The TCP three-way handshake runs over a SetNetwork, following the RFC 9293 §3.5 old-duplicate-SYN subset. The client (Closed/SynSent/Established) may Connect with a fresh ISN (strictly increasing), retransmit Syn, or Abort from SynSent. On SynAck(y, x) in SynSent it either goes Established (x == iss + 1; irs := y; sends AckSeg(iss + 1, y + 1)) or sends Rst(x). The server (Listen/SynRcvd/Established) goes SynRcvd on any Syn(x) in Listen with a fresh iss (sends SynAck(iss, x + 1)), goes Established on AckSeg(_, iss + 1), and returns to Listen on Rst(irs + 1). Frozen: Safety `c.st == Established && sv.st == Established ==> c.irs == sv.iss && sv.irs == c.iss`, IsTrace, TraceSafe. Inv is learner-designed.
- **Constructs:** freshness invariants (numbers in net bounded by ISN counters, one SynAck per server ISN), implication chains over message kinds, absorbing-state reasoning
- **Milestones:**
  1. InvInit: Init(s) ==> Inv(s).
  2. InvNext: Inv(s) && Next(s, s') ==> Inv(s').
  3. InvSafe: Inv(s) ==> Safety(s).
  4. RstMissesCurrent: Inv(s) && Rst(r) in s.net ==> r <= s.c.iss (so the episode with irs == c.iss is never reset).
  5. AckProvenance: Inv(s) && AckSeg(a, b) in s.net ==> s.c.st == Established && a == s.c.iss + 1 && b == s.c.irs + 1.
- **Notes:** Solution path (argued, not probed): a Rst(x) is sent only when x != iss + 1 and x <= iss + 1, so x <= c.iss forever after. Server ISNs are fresh per episode, so a stale AckSeg never matches a new episode. The client never leaves Established, so the implication is stable. Inv also needs: Syn(x) in net ==> x <= c.iss; SynAck(y, x) ==> y <= sv.iss, x <= c.iss + 1, and same y ==> same x; sv in SynRcvd/Established ==> SynAck(sv.iss, sv.irs + 1) in net. The builder must run the full solution at 5M, and should drop client Syn retransmission if the proof exceeds 2 h.

#### H086 · FIN takes a sequence number: graceful close

`tcp_graceful_close` · hard · 45-75 min

- **Spec:** Endpoints A and B start Established over a SetNetwork, each with a constant stream D_X: seq<int>. Each sends Seg(X, k, D_X[k]) for k < |D_X| and, only after sending all of D_X, Fin(X, |D_X|). The receiver appends data in order (k == |rcvd|, not after FIN), accepts Fin(s) iff s == |rcvd|, and acks the cumulative RcvNxt = |rcvd| + (finRcvd ? 1 : 0). The frozen RFC 9293 §3.6 subset (no RST, TimeWait absorbing) is: Established -FIN sent-> FinWait1; Established -peer FIN-> CloseWait; CloseWait -FIN sent-> LastAck; FinWait1 -Ack(|D_X| + 1)-> FinWait2; FinWait1 -peer FIN-> Closing; FinWait2 -peer FIN-> TimeWait; Closing -Ack(|D_X| + 1)-> TimeWait; LastAck -Ack(|D_X| + 1)-> Closed. Frozen Safety: X in {TimeWait, Closed} ==> the peer received exactly D_X and X's FIN, and X received exactly D_peer and the peer's FIN; plus IsTrace and TraceSafe. Inv is learner-designed.
- **Constructs:** per-direction stream invariant (prefix, FIN only at |D|, ack <= RcvNxt), state-indexed conjuncts linking each endpoint's state to its FIN history, symmetric invariants over a tagged message set
- **Milestones:**
  1. `ghost predicate DirInv(s, X)` (body hole): one direction's facts: sender X's data and FIN messages are truthful, the peer's rcvd <= D_X, finRcvd ==> |rcvd| == |D_X|, acks for X are <= the peer's RcvNxt.
  2. InvInit: Init(s) ==> Inv(s).
  3. InvNext: Inv(s) && Next(s, s') ==> Inv(s').
  4. InvSafe: Inv(s) ==> Safety(s).
- **Notes:** New in review. It carries the dropped tcp_fin_sequence_space lesson at an honest tier: the FIN occupies number |D|, so its ACK (|D| + 1) certifies complete delivery, and simultaneous close goes through Closing. Solution path: Inv = DirInv(A) ∧ DirInv(B) ∧ a state table (X not in Established/CloseWait ==> X has sent all data and its FIN; X in FinWait2/TimeWait-from-FinWait2/Closed ==> the peer's finRcvd). Probe rev/fin.dfy: the one-direction version verifies with EMPTY lemma bodies once its 7-conjunct Inv is written, and Inv := Safety fails. The builder must run the two-direction solution at 5M. It differs from tcp_fsm_history_invariant (a local fold with no messages) and from the handshake hard (connection setup).

#### H087 · Asynchronous distance vector is loop-free (n routers)

`dv_async_loop_freedom` · hard · 75-120 min

- **Spec:** There are n routers (n a frozen constant parameter; nodes are nats < n), with a static positive symmetric cost function, Adj, and destination 0. Adv(v, dv) messages go into a SetNetwork, so they can be stale, duplicated or reordered. Router u, on Adv(v, dv) with Adj(u, v) and Cost(u, v) + dv < d[u], sets d[u] := Cost(u, v) + dv and nh[u] := v. Frozen Safety: (a) `forall u, k :: 1 <= k && u != 0 && d[u] < INF ==> Hop(s, u, k) != u`, and (b) every u with d[u] < INF has Hop(s, u, n - 1) == 0. IsTrace and TraceSafe are also frozen. Inv is learner-designed.
- **Constructs:** message monotonicity invariant (dv >= d[v]), next-hop inequality, induction on hop count, pigeonhole via set cardinality
- **Milestones:**
  1. InvInit / InvNext: with Inv := Adv(v, dv) in net ==> dv >= d[v], plus the next-hop inequality d[u] >= Cost(u, nh[u]) + d[nh[u]] for u != 0, d[u] < INF.
  2. InvSafe (a): StrictDecrease: if no Hop(s, u, j) for j < k is 0, then d[Hop(s, u, k)] < d[Hop(s, u, k - 1)]; hence no cycle.
  3. Pigeonhole: a walk of n nodes avoiding 0 with strictly decreasing d visits n distinct nodes in [1, n), which is impossible (SubCard pattern).
  4. InvSafe: Inv(s) ==> Safety(s) from the two lemmas above.
- **Notes:** Solution path: milestone 1 makes InvNext a short case split. (a) is an induction on k, and (b) is the cardinality argument with the SubCard pattern (rev/card.dfy). This generalizes dv_loop_free_four_nodes (atomic updates, 4 nodes, 3-hop unfolding). If (b) pushes it past 2 h, freeze only (a) and keep (b) as an optional milestone. Not probed end to end.

#### H088 · DHCP leases never double-assign an address

`dhcp_lease_clock_safety` · hard · 60-100 min

- **Spec:** Single-server DHCP (RFC 2131 subset, no RENEW/REBIND) with 3 clients and 2 addresses runs over a SetNetwork under a global tick `now` (action Tick). A client sends Request(c, xid, sentAt := now) with a fresh xid, recording it as pending. On Ack(c, xid, a, dur) matching its pending xid, it becomes Bound(a, expiry := sentAt + dur). The server grants a to c only if a is free or `now >= lease[a].exp`, recording lease[a] := (c, now + dur). Frozen Safety: `Holds(c1, a) && Holds(c2, a) ==> c1 == c2`, where Holds(c, a) means c is Bound(a, e) with now < e. IsTrace and TraceSafe are also frozen. Inv is learner-designed.
- **Constructs:** timed invariants over an integer clock, guard comparisons, per-client map state, fresh transaction ids, an in-flight Ack invariant with a disjunction (already expired, or still the current lease)
- **Milestones:**
  1. InvInit: Init(s) ==> Inv(s).
  2. InvNext: Inv(s) && Next(s, s') ==> Inv(s').
  3. InvSafe: Inv(s) ==> Safety(s).
  4. LeaseDominance: Inv(s) && Holds(c, a) ==> lease[a].owner == c && c's expiry <= lease[a].exp.
  5. LateAckExpired: Inv(s) && Ack(c, xid, a, dur) in net && xid pending at c ==> sentAt + dur <= now || (lease[a].owner == c && sentAt + dur <= lease[a].exp).
- **Notes:** Solution path: the client measures the lease from when it SENT the request, so its expiry <= the server's. A late Ack for a reassigned address is therefore expired on arrival. Inv also needs: Request(c, xid, t) in net ==> t <= now, and t is c's recorded send time for that xid. Cheatsheet experiment: measuring from receipt time breaks InvNext. Topic 11 has no lease problem (checked: no 'lease' in plan/catalog/dafny/11_distributed_protocols.md). Not probed end to end.

**Features checked at the pin:**

| Feature | OK | Evidence |
|---|---|---|
| No standard library under the checker's flags | **no** | rev/std.dfy: `import opened Std.Wrappers` gives `Error: module Std does not exist (position 0 in path Std.Wrappers)`. Problems define their own Option. |
| bv32 to/from int conversion for 32-bit TCP numbers | **no** | rev/bv.dfy at 10M: `lemma SubHom(a: nat, b: nat) requires b <= a < M ensures (a as bv32) - (b as bv32) == (a - b) as bv32 {}` and `lemma LtAgree(a: bv32, b: bv32) ensures (a < b) == (a as int < b as int) {}` both give `Verification out of resource`. The topic uses int `%`. |
| RFC 1982 serial comparison on int in [0, 2^32): existential witnesses are needed, agreement is automatic | yes | rev/serial.dfy at 5M: `ensures exists a: Serial, b: Serial, c: Serial :: SLt(a, b) && SLt(b, c) && SLt(c, a) {}` fails. With `assert SLt(0, 0x5000_0000) && SLt(0x5000_0000, 0xA000_0000) && SLt(0xA000_0000, 0);` it verifies. `lemma Agree(x: nat, y: nat) requires x < y < x + H ensures SLt(x % M, y % M) {}` verifies empty. |
| Subset-of-interval cardinality is not automatic; a user SubCard/IntervalCard induction works | yes | rev/card.dfy: `lemma Direct(s: set<nat>, lo: nat) requires s <= Interval(lo, 4) ensures \|s\| <= 4 {}` fails. `SubCard` (`var x :\| x in s; SubCard(s - {x}, t - {x});`) plus `IntervalCard` (`assert Interval(lo, n) == Interval(lo, n - 1) + {lo + n - 1};`) verify, and `Via` closes \|s\| <= 4. |
| Recursive hop function needs an explicit `decreases k` | yes | rev/card.dfy: `HopNoDec` without decreases gives `cannot prove termination; try supplying a decreases clause`. m10.dfy with `decreases k` verifies. |
| Modular decoding at constant N = 8 is automatic; with a variable modulus it is not | yes | f2.dfy: `Mod8`/`AckDecode` at N = 8 verify empty. rev/wm.dfy: `lemma WireMatchN(k: int, e: int, n: int) requires n > 0 && e - n < k < e + n && k % n == e % n ensures k == e {}` and `AckDecodeN` give `Verification out of resource` at 5M. |
| GBN mod-8 over two LossyFifo channels with ghost true numbers: the hard's solution path exists at the 5M strict limit | yes | rev/gbn8.dfy: `datatype DMsg = DMsg(w: nat, v: int, ghost k: nat)`. A 6-conjunct Inv (Safety; base <= nxt <= hi, \|out\| <= hi <= base + W; per-data wire/value/bounds `\|out\| <= k + W && k < hi`; pairwise `dc[j].k < dc[l].k + W`; per-ack `base <= a <= \|out\|`; acks non-decreasing). InvNext with only `WireMatch(m.k, \|s.out\|)` and `AckDecode(s.ac[0].a, s.base)` calls gives 15 verified, 0 errors. The empty InvNext runs out of resource. Without the pairwise FIFO conjunct, InvNext fails. |
| ABP over two LossyFifo channels: once the two-phase Inv is written, all obligations are automatic | yes | rev/abp.dfy at 5M: Inv = prefix ∧ i <= \|input\| ∧ (phase A: \|out\| == i, TwoBlocks(dc, Prev, Cur), All(ac, prev bit)) ∨ (phase B: \|out\| == i + 1, All(dc, Cur), TwoBlocks(ac, prev bit, cur bit)). InvInit/InvNext/InvSafe verify with EMPTY bodies (13 verified). Sanity: rev/abp2.dfy shows false claims fail, a reachable state satisfies Inv, and the weak Inv fails InvNext. |
| Frozen-Inv mediums over a SetNetwork are automatic (this is why GBN-unbounded, TCP FIN and absolute credits were dropped as mediums) | yes | m2g.dfy (GBN unbounded): all three obligations empty, 8 verified. rev/fin.dfy (one-direction FIN, 7-conjunct Inv): InvNext empty verifies, and only `BadNext` with Inv := Safety fails. rev/abs.dfy (absolute credits, even with a 12-bit modular check `(limw - (fctbs + 1)) % 4096 <= 2048`): InvNext empty verifies, 9 verified. |
| Credit conservation with a frozen Sum-based Inv needs a user Sum-append induction (no auto-induction) | yes | rev/credit.dfy: `InvNextEmpty` fails. `lemma SumAppendAuto(s: seq<nat>, x: nat) ensures Sum(s + [x]) == Sum(s) + x {}` fails. The {:induction false} SumAppend (`assert (s + [x])[1..] == s[1..] + [x]; SumAppend(s[1..], x);`) plus `if n :\| Free(s, s', n) { SumAppend(s.credits, n); }` verifies. |
| Token bucket: per-tick frozen State/Out/SumOut functions, with Conforms through a generalized lemma | yes | rev/tb.dfy at 5M: `ConformsEmpty` ({:induction false}, empty) fails. `lemma {:induction false} Gen(...) ensures SumOut(arr, i, j) + State(arr, j).tok <= State(arr, i).tok + R * (j - i) { if i < j { Gen(arr, i, j - 1); } }` plus `TokBound` give Conforms (12 verified). |
| Loop-built counterexample trace (RIP count to infinity) with an IsTrace loop invariant | yes | rev/rip.dfy at 5M: a while loop appending two Update states per iteration with `invariant IsTrace(t) && \|t\| >= 3 && ... && s.d[1] == Min(INF, s.d[2] + 1)` and `assert Update(s, a, 2, 1); assert Update(a, b, 1, 2);` verifies. The same loop without the witness asserts fails the invariant on entry and on maintenance. |
| Fixed counterexample trace: ABP over a SetNetwork | yes | rev/abpset.dfy: the 7-state trace verifies with witness asserts for RecvData/RecvAck, `assert Send(s0, s1)`, and `assert s6.out[2] != s6.input[2];`. Without the last assert, `!(out <= input)` is not proved. |
| Trace witness for message-parameterized actions (handshake warm-up) | yes | e1.dfy: the 5-state trace verifies with `assert SrvSyn(s1, s2, Syn(100)); assert CliSynAck(s2, s3, SynAck(300, 101)); assert SrvAck(s3, s4, AckSeg(101, 301));`, and the same method without asserts fails. |
| BGP AS-path warm-up: Safety alone is not inductive; one net conjunct makes the triple automatic | yes | rev/bgp.dfy at 5M: `SafetyOnly` (Inv := Safety) fails. Inv := Safety ∧ `forall m :: m in s.net ==> ValidPath(m.from, m.path)` gives empty InvInit/InvNext/InvSafe. `NoCheck` (receive without `u !in m.path`) fails. |
| QUIC packet-number decoding (RFC 9000 A.3, 1-byte) against a closest-congruent spec | yes | rev/quic2.dfy: `ensures forall q :: 0 <= q < MAXPN && q % WIN == truncated ==> Abs(pn - (largest + 1)) <= Abs(q - (largest + 1))` verifies for the RFC's 3-branch code. rev/quic.dfy: the stub `pn := truncated` fails. |
| TCP FSM fold: Safety alone not inductive, auto-induction does not close it, StepInv automatic | yes | m1.dfy rerun: `RunInv` with the per-state table verifies via `if evs != [] { RunInv(Step(h, evs[0]), evs[1..]); }`. `RunSafeOnly` and `Auto` fail (4 verified, 10 errors overall). `StepInv` verifies empty. |
| map ops, subset type Node, seq comprehension, opaque/reveal, least predicate | yes | features.dfy and m10.dfy (author's probes, which this review did not rerun): `(m[3 := 4]).Keys == m.Keys + {3}`, `type Node = x: nat \| x < N`, `forall u: Node ::`, `seq(n, k => k * 2)`, `opaque ghost predicate` + `reveal` verified. |

**Open questions for the topic pilot:**

- BUILD_SPEC §3.7 (medium Inv frozen, hard Inv learner-designed) conflicts with the topic-11 catalog, whose mediums have learner-written Inv with SKELETON conjuncts in words. This review applied §3.7, which removed three automatic mediums. If the pilot or the integration pass adopts the topic-11 convention instead, restore them: gbn_unbounded_set_network (m2g.dfy), tcp_fin_sequence_space (rev/fin.dfy) and absolute_credit_limits (rev/abs.dfy). Each has obligations that are automatic once Inv is written, and Inv := Safety fails, so they would be honest invariant-writing mediums.
- Topic 18 (RDMA, catalog run failed) lists 'RC Go-Back-N' and 'credits'. Its catalog must keep them RC-specific (24-bit PSN, NAK sequence error, AETH end-to-end credits) and not repeat gbn_mod8_lossy_fifo or credit_conservation_fifo.
- Trace naming: this topic uses IsTrace/TraceSafe, and topic 11 uses IsBehavior/BehaviorSafe. Pick one at integration. Topic 11's warm-up already teaches the trace-induction lemma, so topic 12 has no warm-up for it.
- Selective repeat with mod-N wire numbers (W <= N/2) is excluded. Stale per-packet acks can lag sb by about 2W, so the decoding argument needs more analysis or a bounded packet lifetime. Add it as an eighth hard once someone has a checked invariant?
- Hard solutions not yet run end to end: selective_repeat_set_network, tcp_handshake_old_duplicates, tcp_graceful_close, dv_async_loop_freedom and dhcp_lease_clock_safety. abp_lossy_fifo and gbn_mod8_lossy_fifo are probed (rev/abp.dfy, rev/gbn8.dfy). The mediums sr_ring_buffer_receiver, ip_fragment_reassembly and napt_mapping_table are not probed. The builder must check each at 5M before freezing.
- For hards whose obligations become automatic once Inv is right (abp_lossy_fifo, likely tcp_graceful_close), the InvInit/InvNext milestones pass trivially in the stub with Inv = `true`. Only InvSafe and the domain milestones fail. Confirm that `./check --stubs` and guide_sync accept milestones that are holes only in this sense, and that a predicate-body hole outside the spec (`true // TODO`) is a recognized placeholder.
- tcp_fsm_history_invariant keeps a learner-found generalization in a medium (it is a fold lemma, not an Init/Next triple). Confirm this reading of §3.7, or freeze its per-state table and move it to easy (StepInv is automatic, and Main is then a 2-line recursion).

<details><summary>Reviewer's changes to the draft</summary>

- Applied BUILD_SPEC §3.7 to the modeling rules and every entry. Mediums freeze Inv, and obligations that verify empty are given proved in the spec (rule 6a). Hards freeze only state/Init/Next/Safety/IsTrace/TraceSafe, with Inv outside the spec as `true // TODO`. Hard milestones are now InvInit/InvNext/InvSafe plus at most two domain helpers.
- Dropped gbn_unbounded_set_network (medium): with Inv frozen, all three obligations verify empty (m2g.dfy), so it fails tier honesty. Its lesson moves to the gbn_mod8_lossy_fifo cheatsheet.
- Dropped tcp_fin_sequence_space (medium): rev/fin.dfy shows InvNext is automatic once Inv is given. Its lesson ('FIN consumes a sequence number') moves into the new hard tcp_graceful_close.
- Dropped absolute_credit_limits (medium): rev/abs.dfy shows it is automatic even with InfiniBand's 12-bit modular FCCL check. The contrast with incremental credits becomes a cheatsheet Traps bullet in credit_conservation_fifo.
- Dropped lpm_binary_trie (hard): it duplicates Dafny topic 03 H023 'Routing table: longest-prefix match on a binary trie'. The scope now names topic 03 as LPM's owner.
- Dropped lossy_fifo_drop_accounting (easy). Its DupAt half contradicts the frozen LossyFifo model (the channel never duplicates). The multiset accounting is used by no later proof (the ABP/GBN probes need none), and seq splitting is covered by tour E40.
- Replaced strengthen_inflight_invariant's abstract counter with bgp_as_path_invariant: the same construct (one quantified net conjunct) on a real protocol rule (RFC 4271 AS_PATH loop detection), probed in rev/bgp.dfy.
- Added the easy rfc1982_serial_numbers (wrap-around comparison is not transitive; witness asserts), probed in rev/serial.dfy. It warms up the QUIC and GBN wrap-around problems and replaces the draft's bv4 idea, which was too automatic.
- Added the medium quic_packet_number_decode (RFC 9000 A.3, closest-candidate spec), probed in rev/quic.dfy and rev/quic2.dfy.
- Reshaped dv_count_to_infinity_loop into rip_count_to_infinity. The draft's trace was 2 steps (easy-sized); the new one builds a loop trace that counts to RIP's INF = 16 (rev/rip.dfy, 5M).
- Reshaped token_bucket_arrival_curve to a probed per-tick State/Out/SumOut function form with a generalized lemma (rev/tb.dfy, 5M), replacing the unprobed seq-recursive Shape. Retimed to 10-15.
- credit_conservation_fifo now freezes the conservation Inv. The learner proves InvNext with a Sum-append induction, which is not automatic (rev/credit.dfy).
- dv_loop_free_four_nodes now freezes Inv, gives InvInit/InvNext proved, and makes only InvSafe a hole. Retimed to 6-10.
- abp_reordering_counterexample: probed (rev/abpset.dfy). Added the prefix-refutation trap (`assert s6.out[2] != s6.input[2]`). Retimed to 8-12.
- abp_lossy_fifo: probed. With the two-phase Inv, all obligations are automatic (rev/abp.dfy, 5M). Retimed from 60-90 to 45-75 and gave the solution path's Inv.
- gbn_mod8_lossy_fifo: solution path probed end to end at 5M (rev/gbn8.dfy) with a stated Inv and two lemma calls. Milestones are now the obligations plus AcceptIsNext and AckIsTrue, because the constant-N decoding lemmas verify empty. Retimed to 60-120.
- Added the hard tcp_graceful_close (bidirectional FIN numbering, simultaneous close), reaching 7 hards after dropping LPM.
- napt_mapping_table: added `t'.out.Keys == t.out.Keys + {src}` to the Some case to forbid junk mappings, and removed the unenforced 'lowest free port' promise.
- Removed every 'card'/'NOTE' reference (BUILD_SPEC §3.9: traps go in cheatsheet.md).
- Re-verified the risky feature claims at the pin: Std absent, bv32 out of resource, subset cardinality not automatic, Hop needs decreases, variable-modulus decoding lemmas out of resource. Recorded the new probes under scratchpad/catalog/dafny_12/rev/.

</details>
