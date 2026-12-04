# Lean 22 · Interconnects and collective communication

Catalog section for `lean/medium|hard/22_interconnects_and_collectives/` (warm-ups in `lean/easy/`). Part of `plan/BUILD_SPEC.md`; index and change log in [`../lean.md`](../lean.md). Source: catalog run, reviewed.

## Topic conventions

**Topic conventions (lean 22_interconnects_and_collectives, fixed by the pilot E170–E173 and M323)**

- **Files and header.** Every problem has four files: `problem.lean`, `solution.lean`, `guide.lean`, `cheatsheet.md`.
  - The header is `/- ID | Title | time | tags…[, mathlib]`, then `GOAL`, then the standard `GUIDE` block (R-range, cheatsheet.md, guide.lean, "Each theorem below has a SKELETON").
  - Write `import Mathlib`, then `namespace <ID>`. The guide uses `namespace <ID>Guide`. Matrix problems put `open Matrix` between the import and `namespace` in all three .lean files (E172).
  - A problem that needs only `Relation.TransGen`/`Fin` (the E173 kind) is core-only: no import and no `mathlib` tag.
  - HINTS H1–H3 go after `end <ID>`, under the `HINTS (spoilers below)` banner. The solution carries `-- WHY:` comments.
- **Frozen vocabulary. Later problems copy these verbatim.**
  - **Collectives (E170):** the state is `x : Fin n → Fin n → ℝ`, read (node, chunk). The definitions are `allReduce x _i c := ∑ j, x j c`, `reduceScatter x i := ∑ j, x j i` and `allGather y _i c := y c`, each with implicit `{n : ℕ}`. M324 reuses them over ℝ as they stand.
  - **Ring addressing (E171):** `next i := i + 1` and `prev i := i - 1` on `ZMod n`. The defs take only `{n : ℕ}`; the theorems add `[NeZero n]`.
  - **Shards (E172):** `colShard A s := Matrix.of fun i j => A i (s, j)` and `rowShard B s := Matrix.of fun i j => B (s, i) j`, over `Fin k × Fin m`. Never `submatrix` or `s * m + j`.
  - **CDG (E173):** `dep (c c' : Fin 4) : Prop := c' = c + 1`, and `Acyclic {C : Type} (r : C → C → Prop) : Prop := ∀ c, ¬ Relation.TransGen r c c`. M330, M332 and H195 keep the names `dep` and `Acyclic`.
  - **Ring schedule (M323):** `pred j := j + 3`, never `j - 1`.
    - `rsSched s i` and `agSched s i` are "the chunk node `i` sends at step `s`".
    - Reduce-scatter adds: `rsStep s b j c := if c = rsSched s (pred j) then b j c + b (pred j) c else b j c`.
    - All-gather overwrites: `agStep s b j c := if c = agSched s (pred j) then b (pred j) c else b j c`.
    - `final := agStep 2 ∘ agStep 1 ∘ agStep 0 ∘ rsStep 2 ∘ rsStep 1 ∘ rsStep 0`.
    - Reference closed forms: `rsSched s i = i - Fin.ofNat 4 s` and `agSched s i = i + 1 - Fin.ofNat 4 s`.
    - General-n and later schedule problems keep these step names. When they need a run by recursion, name it `run`.
  - **Data types:** concrete `Fin 4`/`Fin 8` instances use data over ℤ, so `#eval` works (ℝ is not computable). General statements use ℝ or `[AddCommMonoid R]`.
- **Model blocks.**
  - Put a `/- MODEL: <real system>, reduced to this subset.` comment with `·` bullets before the first `BEGIN SPEC`. It states, in this order:
    - the node and chunk types;
    - the links ("directed ring `pred j → j`, reliable and synchronous … every step takes one time unit. No crashes, no losses");
    - the phase semantics, with ADDS and OVERWRITES in capitals;
    - the step count;
    - "the only freedom is …".
  - Pure-semantics easies say "fault-free, synchronous, stated by their result only (no schedule)" in a spec comment.
  - The topic has no crash, loss or leakage model. Do not add one.
- **SKELETONs.**
  - Head them `/- SKELETON · <name>`, or `<name> (definition body)` for a design hole. Use numbered steps with right-aligned R-numbers.
  - Checkpoints are written lowercase: `checkpoint   ⊢ …` (as in E171). E173's `Checkpoint: the goal is then …` is the outlier, so do not copy it.
  - Design holes state the rule as a recurrence first ("write `rsSched (s+1)` in terms of `rsSched s`"), then ask for the closed form. The learner said this alone was enough to design M323.
  - A design SKELETON's first proof step is the `#eval` test table on `x j c = 10 ^ j` (digit j counts node j's data), pointing to the cheatsheet entry that explains it (R3 in M323, not a W-entry).
  - Learner trap, which later problems must avoid: a spec theorem ends in `:=` and the hole is `sorry` after `-- END SPEC`. Say in the SKELETON that you replace the `sorry` with `by` and indented tactics, using the wording of lean 23 H198.
- **Guide placeholder objects. Never the problem's own objects.** Used so far:
  - E170: `allToAll` and `broadcast root`.
  - E171: `fwd2`, `back2` and `mirror`.
  - E172: `swapCols`, a split dot product, and `fromCols_mul_fromRows`.
  - E173: `NoLoops r` and `hop2` on `Fin 6`.
  - M323: `toyStep`/`toyRun` (a 3-node reduce) and `copyStep`/`bcast` (a 3-node broadcast).
  - Pick new 3-node or 6-node toys, or other relations.
- **Measured facts (at the pin).**
  - `ring` fails on `Fin n` and works on `ZMod n` after `rw [next, prev]`.
  - `ZMod.val_lt` and `ZMod.natCast_zmod_val` need `[NeZero n]`.
  - There is no coercion ℕ → `Fin 4`. Write `Fin.ofNat 4 s`. `simp` turns `Fin.ofNat 4 1` into `↑1`.
  - Concrete schedules: `fin_cases i <;> fin_cases c <;> simp +decide [run names, steps, pred, Fin.sum_univ_four] <;> ring`.
    - Plain `simp` leaves guards such as `0 = 2 - ↑1`. `ring` on the leftover `if`-tower hits the heartbeat limit; it does not fail quickly.
  - `simp` makes no progress and `grind` fails on E170 and on E172(b).
  - E172(a) is `rfl`. (b) needs `rw [Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]`, then `simp only` under `∑ s`, where `rw` cannot reach.
  - CDG hops:
    - `decide` fails because `dep` has no Decidable instance.
    - aesop, grind and simp do not close `TransGen`.
    - Write `refine Relation.TransGen.tail (b := m) ?_ (by rfl)`, peeling hops from the end of the chain.
    - A bare `rfl` argument is a type mismatch, or elaborates as `TransGen Eq`. Use `(by rfl)` or `(show dep a b from rfl)`.
- **Time.** The M323 learner took about 10 min (2 verifier runs, no hints) against a header of 10–15 min. Design mediums of this size should keep the 10–15 min header.


**Scope:** Topic 22 is about whether the communication layer of distributed ML and HPC is correct and what it costs. It covers the semantics of the collectives (reduce-scatter, all-gather, all-reduce, all-to-all, broadcast) and the schedules that implement them (ring, hypercube/butterfly, shift). It covers per-node traffic and round lower bounds, tensor- and pipeline-parallel identities and schedules, deadlock freedom of routing (Dally–Seitz channel-dependency graphs, XY turn restriction, dateline virtual channels, wormhole progress), and credit-based link flow control (no overflow, and buffer ≥ round trip for full throughput). Boundary: everything is fault-free and synchronous unless a problem says otherwise. Crash/consensus protocols, transport reliability (sequence numbers, retransmission) and cache coherence belong to neighbouring systems topics. Dense numerical linear algebra belongs to 07. The basic Matrix API was introduced in E074/E109.

**Libraries and features:** Mathlib (import Mathlib or the specific modules); no physlib. Finset sums and cards: Finset.sum, Finset.sum_mul/mul_sum, Finset.sum_comm, Fintype.sum_prod_type, Finset.sum_nbij', Finset.sum_union, Finset.card_union_le, card_image_le, card_insert_le, card_le_card_of_injOn, card_erase_of_mem, Nat.card_Ico. Node types: ZMod n with [NeZero n] (ZMod.natCast_self, ZMod.natCast_eq_natCast_iff', ZMod.val_natCast_of_lt, ZMod.natCast_zmod_val, Equiv.addRight), Fin 4 / Fin 8 for fixed instances, and Fin k → Bool for hypercubes (Function.update). Matrix: Matrix.mul_apply, Matrix.sum_apply, Matrix.map, dotProduct; shards are reindexings over Fin k × Fin m. Relations: Relation.TransGen, Relation.ReflTransGen, Finite.wellFounded_of_trans_of_irrefl, WellFounded.has_min, Finset.exists_max_image. Lists: List.IsChain, List.relationReflTransGen_of_exists_isChain, List.foldl/foldl_concat/reverseRecOn for traces, List.count/countP/take_append/flatMap/countP_flatMap/perm_iff_count for schedules, List.count_replicate/count_tail for shift registers. Nat: Nat.clog with Nat.clog_le_iff_le_pow, Nat.mod_eq_of_lt, Nat.mod_eq_sub_mod.

**Modeling rules** (every problem in this topic states these):

- The node set is a finite type and is fixed before anything else. General-n ring problems use `ZMod n` with `[NeZero n]`. At the pin, `Fin n` has no global CommRing instance, so `ring` fails on i ± 1 and i - s, and ℕ→Fin n casts need `open Fin.NatCast`. Fixed small instances use `Fin 4` (or another literal size) and come before the general version. The general n is a hard problem or a milestone.
- Data layout: a vector of size M is split into n equal chunks. Node state is a function `node → chunk → R`, where R is ℤ or ℝ in concrete statements, or an `AddCommMonoid` in general ones. Reduction is the commutative, associative sum of R. Byte counts are stated in ℚ as (number of chunks) · (M / n), never as floats.
- Time is a natural-number step or cycle counter. The synchronous state after t steps is defined by structural recursion on t (`run 0 = init`, `run (t+1) = step t (run t)`) or by an explicit composition of the steps. Every operation (a chunk transfer, a pipeline forward or backward) takes exactly one step.
- Communication model, frozen per problem: links are directed and reliable. Per step, a node sends at most one chunk on each outgoing link. The broadcast problem uses the single-port push telephone model: one call per informed node per round, and only informed callers inform anyone. There are no crashes, losses or duplicates anywhere in this topic.
- Traces: an asynchronous execution is a `List` of messages applied left to right with `List.foldl` from a frozen initial state. A nondeterministic system (credit flow control) is an inductive `Step` relation, and reachability is `Relation.ReflTransGen Step init`.
- Lower-bound models are explicit and frozen. A message carries exactly one chunk or block. Its information content is a `Finset` of contributing nodes (reduce-scatter) or a single block id (all-gather). Network coding that mixes different chunks in one message is outside the model, and the card says so. Lower bounds are stated for every trace that satisfies the frozen `Done` predicate, never for one particular schedule.
- Routing and deadlock: channels are directed links, optionally paired with a virtual-channel index `Fin 2`. The channel dependency graph (CDG) is derived from the routing function or from the packet paths: `dep c c'` iff some packet routed over c requests c' next. Acyclic means `∀ c, ¬ Relation.TransGen dep c c`. A Dally–Seitz numbering is a `rank : Chan → ℕ` that strictly increases along dep. A wormhole packet holds a nonempty dep-chain of channels whose last element is its head.
- Real specs are reduced to a named, frozen subset stated on the card. NCCL ring all-reduce becomes reduce-scatter then all-gather, n-1 steps each. Megatron-LM tensor parallelism becomes a column-parallel then a row-parallel linear layer. InfiniBand/PCIe credit flow control becomes one VC, one credit per flit slot, and a credit-return delay of L cycles. 1F1B (PipeDream-flush) becomes the per-stage op order with warm-up min(p - s, m). The CUDA warp shuffle becomes `__shfl_xor_sync` butterfly rounds on 32 = 2^5 lanes.
- Tensor-parallel shards are reindexings. A k-way split of a dimension is the index type `Fin k × Fin m`. Column shard s is `colShard A s i j = A i (s, j)`, and row shard s is `rowShard B s i j = B (s, i) j`. Do not use `Matrix.submatrix` with arithmetic on indices.
- Every number in a statement is in ℕ, ℤ, ℚ or ℝ. Specs pin down behaviour: correctness statements quantify over every node and every chunk, and a learner-designed object (a schedule or a rank function) is a spec `def` with a hole whose required property the frozen theorem states in full.

| ID | Title | Tier | Time | Was |
|---|---|---|---|---|
| E170 | Collectives as functions: all-gather after reduce-scatter is all-reduce | easy | 1-2 min |  |
| E171 | Ring addressing with ZMod n | easy | 2-3 min |  |
| E172 | Tensor-parallel shards: a column split gathers, a row split reduces | easy | 2-3 min |  |
| E173 | A unidirectional 4-ring has a cyclic channel dependency graph | easy | 2-3 min |  |
| M323 | Design the 4-node ring all-reduce schedule | medium | 10-15 min |  |
| M324 | Backward pass of collectives: reduce-scatter is the adjoint of all-gather | medium | 10-15 min |  |
| M325 | Megatron MLP: column-then-row split needs one all-reduce, and the other split is wrong | medium | 10-15 min |  |
| M326 | The shift all-to-all schedule delivers every block exactly once | medium | 10-15 min |  |
| M327 | All-gather: every node must receive n−1 blocks | medium | 15-20 min |  |
| M328 | Broadcast in the telephone model needs ⌈log₂ n⌉ rounds, and 3 suffice for 8 nodes | medium | 15-20 min |  |
| M329 | Pipeline fill: m microbatches on p stages need m + p − 1 cycles | medium | 15-20 min |  |
| M330 | Dally–Seitz with a channel numbering: no circular wait | medium | 10-15 min |  |
| M331 | XY routing on a mesh admits a channel numbering; adaptive minimal routing does not | medium | 15-20 min |  |
| M332 | Dateline virtual channels break the ring's dependency cycle | medium | 10-15 min |  |
| M333 | Credit-based flow control never overflows the receiver buffer | medium | 15-20 min |  |
| M334 | A Clos network with m ≥ 2n − 1 never blocks | medium | 15-20 min |  |
| H192 | Ring all-reduce is correct for every n | hard | 1.5-2 h |  |
| H193 | Recursive-doubling (butterfly) all-reduce on 2^k nodes and a warp of 32 | hard | 1-1.5 h |  |
| H194 | Reduce-scatter: every node must send n−1 chunks | hard | 1-1.5 h |  |
| H195 | Dally–Seitz: an acyclic CDG guarantees wormhole progress | hard | 45-75 min |  |
| H196 | Credit loop: the buffer must cover the round trip for full throughput | hard | 1-1.5 h |  |
| H197 | 1F1B: a valid pipeline order with at most p − s activations in flight | hard | 1.5-2 h |  |

#### E170 · Collectives as functions: all-gather after reduce-scatter is all-reduce

`collective_specs` · easy · 1-2 min

- **Spec:** Node state is x : Fin n → Fin n → ℝ (node, chunk). Define allReduce x i c = ∑ j, x j c, reduceScatter x i = ∑ j, x j i (node i owns chunk i, fully reduced) and allGather y i c = y c (every node gets every owner's chunk). Prove allGather (reduceScatter x) = allReduce x. Prove that after an all-reduce all nodes hold identical data: ∀ i i', allReduce x i = allReduce x i'.
- **Constructs:** collective semantics as functions, ∑ j notation, funext, rfl
- **Notes:** This problem introduces the node × chunk layout that every later collective problem uses. Both goals close by funext + rfl, which is fine for a warm-up. It is stated over ℝ so the adjoint medium can reuse the definitions verbatim.

#### E171 · Ring addressing with ZMod n

`ring_addressing_with_zmod` · easy · 2-3 min

- **Spec:** On a ring of n nodes indexed by ZMod n with [NeZero n], let next i = i + 1 and prev i = i - 1. Prove next (prev i) = i and prev (next i) = i. Prove that n hops return home: i + (n : ZMod n) = i. Prove Function.Bijective next, so every node has exactly one downstream and one upstream neighbour.
- **Constructs:** ZMod n, NeZero, ring, ZMod.natCast_self / simp, Equiv.addRight
- **Notes:** The card explains why ZMod and not Fin. At the pin `ring` fails on Fin n, which has no global CommRing instance (reconfirmed), and ℕ→Fin n casts need `open Fin.NatCast`. Every general-n ring problem below uses ZMod n. E072 only shows concrete ZMod literals; variable n with NeZero is new here.

#### E172 · Tensor-parallel shards: a column split gathers, a row split reduces

`tensor_parallel_shards` · easy · 2-3 min

- **Spec:** Over ℝ, define k-way shards by reindexing: for A : Matrix (Fin d) (Fin k × Fin m) ℝ let colShard A s i j = A i (s, j), and for B : Matrix (Fin k × Fin m) (Fin e) ℝ let rowShard B s i j = B (s, i) j. Prove (a) X * colShard A s = colShard (X * A) s: each rank computes its own output shard, and an all-gather assembles the output. Prove (b) X * B = ∑ s, colShard X s * rowShard B s: splitting the contraction dimension leaves partial products that need a sum (an all-reduce).
- **Constructs:** Fin k × Fin m index splitting, rfl, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type, ext + simp
- **Notes:** Reshaped from the draft's fromCols/fromRows warm-up, whose API no later problem used. This one introduces the shard convention that the Megatron medium uses. Probed: (a) is rfl (plain simp makes no progress), and (b) is `ext i j; simp [Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type, colShard, rowShard]`. grind fails on (b). The cheatsheet may show Matrix.fromCols_mul_fromRows as the k = 2 block-matrix form.

#### E173 · A unidirectional 4-ring has a cyclic channel dependency graph

`ring_channel_dependency_cycle` · easy · 2-3 min

- **Spec:** Channels of a unidirectional 4-node ring are Fin 4 (channel c goes from node c to node c + 1). Minimal routing makes channel c depend on channel c + 1: dep c c' := c' = c + 1. Prove Relation.TransGen dep 0 0, i.e. the CDG has a cycle, the Dally–Seitz precondition for deadlock.
- **Constructs:** Relation.TransGen, TransGen.single/tail, show … from rfl
- **Notes:** Trap for the cheatsheet: a bare `rfl` argument elaborates as TransGen Eq, so write `(show dep 2 3 from rfl)`. aesop, grind and simp do not close it. This problem introduces the CDG vocabulary reused by the numbering, XY and dateline mediums and by the wormhole hard problem.

#### M323 · Design the 4-node ring all-reduce schedule

`four_node_ring_allreduce_schedule` · medium · 10-15 min

- **Spec:** Frozen semantics on Fin 4 nodes and chunks, with data x : Fin 4 → Fin 4 → ℤ and pred j = j + 3. Reduce-scatter step: rsStep s b j c = if c = rsSched s (pred j) then b j c + b (pred j) c else b j c. All-gather step: agStep s b j c = if c = agSched s (pred j) then b (pred j) c else b j c. Here final = agStep 2 ∘ agStep 1 ∘ agStep 0 ∘ rsStep 2 ∘ rsStep 1 ∘ rsStep 0. The learner defines the spec defs rsSched, agSched : ℕ → Fin 4 → Fin 4 (the chunk each node sends to its successor at step s) and proves ∀ x i c, final x i c = ∑ j, x j c.
- **Constructs:** schedule design as a def hole, step composition, fin_cases, simp +decide with Fin literals, Fin.sum_univ_four, ring
- **Notes:** The spec fixes the communication pattern (each node sends one chunk to its ring successor per step) and exactly 2(n-1) = 6 steps. Any schedule that passes is therefore a correct ring all-reduce. Intended schedules: i - s and i + 1 - s. Probed: with rsSched s i := i - Fin.ofNat 4 s, `fin_cases i <;> fin_cases c <;> simp +decide [...] <;> ring` closes it. Plain simp leaves guards like `0 = 2 - ↑1` (trap). Write pred as j + 3, not j - 1. Tier check: no automation can produce the schedule; the content is the design plus unfolding 16 cases.

#### M324 · Backward pass of collectives: reduce-scatter is the adjoint of all-gather

`collective_adjoints_backward_pass` · medium · 10-15 min

- **Spec:** Use the collective-specs definitions over ℝ and the inner product inner2 x z = ∑ i, ∑ c, x i c * z i c on node × chunk arrays. Prove (a) ∑ i, reduceScatter x i * y i = inner2 x (allGather y): RS is the adjoint of AG, the FSDP/ZeRO gradient rule. Prove (b) inner2 (allReduce x) z = inner2 x (allReduce z): all-reduce is self-adjoint. Prove (c), with bcast v = fun _ => v for v : Fin m → ℝ and reduceSum w = ∑ i, w i for w : Fin n → Fin m → ℝ: ∑ i, bcast v i ⬝ᵥ w i = v ⬝ᵥ reduceSum w, so the adjoint of broadcast is reduce.
- **Constructs:** Finset.sum_mul, Finset.mul_sum, Finset.sum_comm (targeted rw, not simp), dotProduct, Finset.sum_apply / dotProduct_sum
- **Notes:** Probed: `simp [..., Finset.sum_comm]` hits maximum recursion depth (sum_comm loops), and `grind [Finset.sum_comm]` is rejected (no usable pattern). The learner must place sum_comm by hand with rw/conv, which is the trap for the card. Domain point: (c) is why Megatron's f operator (identity/copy forward) needs an all-reduce backward, and (a) is why ZeRO/FSDP's backward of all-gather is reduce-scatter.

#### M325 · Megatron MLP: column-then-row split needs one all-reduce, and the other split is wrong

`megatron_mlp_one_allreduce` · medium · 10-15 min

- **Spec:** Use the shard definitions of the tensor-parallel warm-up, with X : Matrix (Fin b) (Fin d) ℝ, A : Matrix (Fin d) (Fin k × Fin m) ℝ and B : Matrix (Fin k × Fin m) (Fin e) ℝ. Prove for any σ : ℝ → ℝ that (X * A).map σ * B = ∑ s, (X * colShard A s).map σ * rowShard B s: the nonlinearity runs locally and one all-reduce finishes the layer. Then, with relu x = max x 0, prove that row-splitting the first layer is wrong: ∃ (X : Matrix (Fin 1) (Fin 2 × Fin 1) ℝ) (A : Matrix (Fin 2 × Fin 1) (Fin 1) ℝ), (X * A).map relu ≠ ∑ s, (colShard X s * rowShard A s).map relu.
- **Constructs:** Matrix.map, shard reindexing, reuse of the warm-up's row-split identity, counterexample witnesses with fun-defined matrices, congrFun, Fin.sum_univ_two, max
- **Notes:** Probed: the identity closes by `ext; simp [Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type, colShard, rowShard]`, or more instructively by rewriting (X * colShard A s).map σ = colShard ((X * A).map σ) s (rfl) and applying warm-up (b). The counterexample compiled with X = 1 and A p _ = if p.1 = 0 then 1 else -1. Matrices indexed by Fin 2 × Fin 1 cannot use !![..], which is a card trap. Tier check: plain simp/grind do not close the identity without the lemma list.

#### M326 · The shift all-to-all schedule delivers every block exactly once

`shift_all_to_all_schedule` · medium · 10-15 min

- **Spec:** On ZMod n nodes with [NeZero n], in step s ∈ Finset.Ico 1 n node i sends its block for destination i + s (the MoE expert-parallel dispatch pattern). Prove (a) delivery: for every ordered pair i ≠ j, ∃! s, s ∈ Finset.Ico 1 n ∧ i + (s : ZMod n) = j. Prove (b) no incast: in every step the destination map i ↦ i + s is a bijection, so each node receives exactly one block per step. Prove (c) no self-sends: ∀ s ∈ Ico 1 n, i + (s : ZMod n) ≠ i.
- **Constructs:** ZMod.val, ZMod.natCast_zmod_val, ZMod.natCast_eq_natCast_iff', ZMod.val_natCast_of_lt, ∃!, Equiv.addRight, Nat.mod_eq_of_lt
- **Notes:** The witness is s = (j - i).val, which needs j ≠ i to land in Ico 1 n. Uniqueness and (c) need cast injectivity below n. Probed: grind fails on (a). The lesson is a permutation-per-step schedule, not the accumulation of the ring problems.

#### M327 · All-gather: every node must receive n−1 blocks

`all_gather_receive_lower_bound` · medium · 15-20 min

- **Spec:** Frozen knowledge model on Fin n: know : Fin n → Finset (Fin n), initially know v = {v}. A message m = (src, dst, blk) is effective only if blk ∈ know src, and then inserts blk into know dst (Function.update); otherwise it changes nothing. A trace is a List of messages applied with foldl. Prove: if after the trace every node knows every block (∀ v, run tr v = univ), then ∀ v, n - 1 ≤ (tr.filter (·.dst = v)).length. Also prove, over ℚ with M ≥ 0, ((n : ℚ) - 1) * (M / n) ≤ (tr.filter (·.dst = v)).length * (M / n).
- **Constructs:** List.foldl traces, induction on the trace generalizing the state, Finset.card_insert_le, Function.update_apply, Finset.card_univ / Fintype.card_fin, omega, casts to ℚ
- **Notes:** Key invariant: #(foldl apply k tr v) ≤ #(k v) + #(messages to v in tr), proved for every starting state k. Not generalizing k is the trap. Probed: the one-message card step compiles with split_ifs + simp_all [Function.update_apply] + card_insert_le. This is a receive bound with a cardinality potential, a different technique from the provenance argument in the reduce-scatter hard problem.

#### M328 · Broadcast in the telephone model needs ⌈log₂ n⌉ rounds, and 3 suffice for 8 nodes

`telephone_broadcast_round_lower_bound` · medium · 15-20 min

- **Spec:** Frozen single-port push model on a Fintype V with DecidableEq. A round is call : V → V, and round call S = S ∪ S.image call (each informed node calls one node). A schedule is a List of rounds folded by run. Prove #(run calls S) ≤ 2 ^ calls.length * #S. Conclude that run calls {root} = univ implies Nat.clog 2 (Fintype.card V) ≤ calls.length. Show the bound is tight for V = Fin 8 by exhibiting a 3-round schedule with run calls {0} = univ.
- **Constructs:** Finset.card_union_le, Finset.card_image_le, induction on a List generalizing S, calc with Nat.mul_le_mul_left, Nat.clog_le_iff_le_pow, decide on Finset (Fin 8)
- **Notes:** Probed: the bound compiles by induction generalizing S. `run [(· + 1), (· + 2), (· + 4)] {0} = univ` on Fin 8 closes by decide. The tightness part is new versus the draft: it makes the latency bound concrete and previews the butterfly hard problem. This is a round (latency) bound, distinct from the per-node bandwidth bounds.

#### M329 · Pipeline fill: m microbatches on p stages need m + p − 1 cycles

`pipeline_fill_makespan` · medium · 15-20 min

- **Spec:** A forward schedule assigns start cycles t : ℕ → ℕ → ℕ (microbatch k < m, stage s < p) to unit-time ops. It is valid if (i) t k (s+1) ≥ t k s + 1 for s + 1 < p (stage s+1 needs stage s's output) and (ii) for each s < p, k ↦ t k s is injective on k < m (one op per stage per cycle). Prove that every valid schedule with m, p ≥ 1 has some k < m, s < p with t k s + 1 ≥ m + p - 1. Prove that the diagonal schedule t k s = k + s is valid and has t k s + 1 ≤ m + p - 1 for all k < m, s < p.
- **Constructs:** Set.InjOn / Finset.card_le_card_of_injOn into Finset.range, pigeonhole, induction along stages, omega
- **Notes:** Proof path: the m distinct stage-0 start times cannot all lie in range (m - 1), so some t k 0 ≥ m - 1. Chaining (i) over p - 1 stages then gives t k (p-1) ≥ m + p - 2. The pipeline bubble is the p - 1 idle cycles. Activation memory (1F1B) is the hard problem.

#### M330 · Dally–Seitz with a channel numbering: no circular wait

`dally_seitz_numbering` · medium · 10-15 min

- **Spec:** Frozen single-flit-buffer model: channel type C, packets P with [Fintype P], a relation dep on C, held : P → C and wants : P → C with ∀ p, dep (held p) (wants p). A deadlock configuration is a nonempty Finset S of packets in which every p ∈ S wants a channel held by some q ∈ S (∀ p ∈ S, ∃ q ∈ S, held q = wants p). Prove: if rank : C → ℕ satisfies ∀ c c', dep c c' → rank c < rank c', then no deadlock configuration exists.
- **Constructs:** Finset.exists_max_image, extremal argument, Finset.Nonempty, obtain/rcases, omega
- **Notes:** Proof: take p ∈ S maximizing rank (held p). The q holding wants p has rank (held q) = rank (wants p) > rank (held p), a contradiction. Probed: grind fails and aesop makes no progress. The general acyclic multi-channel wormhole version is the hard problem.

#### M331 · XY routing on a mesh admits a channel numbering; adaptive minimal routing does not

`xy_routing_is_deadlock_free` · medium · 15-20 min

- **Spec:** Frozen 2D mesh on ℕ × ℕ inside Wd × Ht. A channel is a source node and a direction in inductive Dir = E | W | N | S, and head c is the neighbour in that direction. route u t = some E if u.1 < t.1, some W if t.1 < u.1, else some N / some S by the y comparison, else none. dep c c' iff c'.src = head c ∧ ∃ t, route c.src t = some c.dir ∧ route (head c) t = some c'.dir. (a) Prove ∀ Wd Ht, ∃ rank : Chan → ℕ, ∀ c c', inMesh Wd Ht c → inMesh Wd Ht c' → dep c c' → rank c < rank c'. (b) For fully adaptive minimal routing (depA uses 'd is productive from u toward t' in place of route = some d), prove Relation.TransGen depA c c for some channel c of the 2×2 mesh.
- **Constructs:** inductive Dir, structure Chan, ranking-function design, route characterisation lemmas with split_ifs, cases on directions, omega/grind, Relation.TransGen with explicit witnesses
- **Notes:** Probed: rank E = x, W = Wd - x, N = Wd + 1 + y, S = Wd + 1 + Ht - y works. Once the rank is supplied, `grind [dep, inMesh, rank, head, route]` closes (a) (reviewer probe; the draft's 'automation times out' was only true of simp_all), so the content of (a) is designing the rank, which no tactic can do. (b) is the cycle E(0,0) → N(1,0) → W(1,1) → S(0,1) → E(0,0), with destinations (1,1), (0,1), (0,0), (1,0). It teaches turn restriction, different from the virtual-channel fix in the dateline problem.

#### M332 · Dateline virtual channels break the ring's dependency cycle

`dateline_virtual_channels` · medium · 10-15 min

- **Spec:** On a unidirectional ring of n nodes (Fin n), a packet from s to t takes the hops k < dist s t = (t + n - s) % n. Hop k uses channel hop s k = (⟨(s + k) % n, _⟩, if n ≤ s + k then 1 else 0) : Fin n × Fin 2, so VC 1 is used after crossing the dateline at node 0. dep c c' iff ∃ s t k, k + 1 < dist s t ∧ c = hop s k ∧ c' = hop s (k + 1). Prove that rank (i, v) = v * n + i strictly increases along dep, so the CDG with two VCs is acyclic.
- **Constructs:** Fin n × Fin 2 channels, existential path definition, a rank-of-hop helper lemma, Nat.mod_eq_sub_mod, Nat.mod_eq_of_lt, by_cases on n ≤ s + k, omega
- **Notes:** Probed: the helper rank (hop s k) = s + k for k < n (by_cases + Nat.mod_eq_sub_mod / Nat.mod_eq_of_lt) followed by omega proves it in about 10 lines. grind fails, and simp + split_ifs + omega fails on the % goals. That omega cannot reason about % by a variable n is the card's trap. The fact used is dist < n: a path never crosses the dateline twice. Contrast with the 4-ring warm-up, where one VC gives a cycle.

#### M333 · Credit-based flow control never overflows the receiver buffer

`credit_flow_control_safety` · medium · 15-20 min

- **Spec:** Frozen asynchronous link with buffer capacity B. The state is structure St (credits wire buf ret : ℕ): sender credits, flits on the data wire, receiver buffer occupancy, credits on the return wire. Inductive Step has four constructors. send needs credits > 0 and moves one unit credits → wire. arrive needs wire > 0 and moves a flit into buf unconditionally. drain needs buf > 0 and moves buf → ret. creditReturn needs ret > 0 and moves ret → credits. Starting from ⟨B, 0, 0, 0⟩, prove that every Relation.ReflTransGen-reachable state has buf ≤ B, and that for B > 0 every reachable state s has some s' with Step s s' (no deadlock).
- **Constructs:** inductive step relation, Relation.ReflTransGen induction, strengthening to an inductive invariant (credits + wire + buf + ret = B), structure update syntax, cases on Step, omega
- **Notes:** The lesson: buf ≤ B is not inductive by itself (probed: grind [Step] gets stuck on the arrive case), so the learner must find the conservation invariant. Do NOT give it in the warm-ups or the card; H3 may hint at it. Arrivals are accepted unconditionally, so overflow is possible in the model and the theorem is not vacuous.

#### M334 · A Clos network with m ≥ 2n − 1 never blocks

`clos_strict_nonblocking` · medium · 15-20 min, moved here from topic 14

- **Spec:** A 3-stage Clos fabric has r ingress and r egress switches, each with n ports, and m middle switches. A connection is `Conn := {ing : Fin r, mid : Fin m, eg : Fin r}` (deriving DecidableEq). `Valid n S` (S : Finset Conn): each ingress–middle link and each middle–egress link carries at most one connection (∀ x y ∈ S, x.ing = y.ing → x.mid = y.mid → x = y, likewise for eg), and each ingress and egress switch has at most n connections. If `2n − 1 ≤ m`, `Valid n S`, and ingress i and egress e each have fewer than n connections in S, prove `∃ k : Fin m, Valid n (insert ⟨i, k, e⟩ S)`.
- **Constructs:** Finset.image and card_image_le, card_union_le, Finset.exists_mem_notMem_of_card_lt_card, filter_insert / card_insert_of_notMem
- **Notes:** Middles busy at i = image mid (S.filter (ing = i)), card ≤ n − 1 by card_image_le (link injectivity is not needed for the count). Same at e. The union has ≤ 2n − 2 < m, so some k is free; then check the four Valid clauses for the insert. n = 0 makes the hypotheses contradictory. try? fails (draft). Tightness at m = 2n − 2 is out of scope.

#### H192 · Ring all-reduce is correct for every n

`ring_allreduce_general_n` · hard · 1.5-2 h

- **Spec:** On ZMod n nodes and chunks with [NeZero n], let x : ZMod n → ZMod n → R with R an AddCommMonoid. Reduce-scatter step: rsStep s b j c = if c = j - 1 - (s : ZMod n) then b j c + b (j - 1) c else b j c. All-gather step: agStep s b j c = if c = j - (s : ZMod n) then b (j - 1) c else b j c. rs t and ag t are defined by recursion on t, with rs 0 = x, ag 0 = rs (n - 1), and steps s = 0, 1, …, so there are n - 1 RS steps then n - 1 AG steps, 2(n-1) in total. Prove ∀ j c, ag (n - 1) j c = ∑ i, x i c.
- **Constructs:** ZMod n arithmetic with ring, ZMod.natCast_eq_natCast_iff', recursion on steps, induction generalizing the node, Finset.sum_range_succ, Finset.sum_nbij' reindexing range n ≃ ZMod n
- **Milestones:**
  1. RS untouched: for s ≤ t < n - 1, rs s j (j - 1 - t) = x j (j - 1 - t): chunks a node has not yet updated still hold its input.
  2. RS accumulation: for s ≤ n - 1 and every j, rs s j (j - s) = ∑ k ∈ range (s + 1), x (j - k) (j - s).
  3. After n - 1 RS steps node j owns chunk j + 1 fully reduced: rs (n - 1) j (j + 1) = ∑ i, x i (j + 1), by reindexing k ↦ j - k from range n onto ZMod n.
  4. AG invariant: for s ≤ n - 1 and every j and d ≤ s, ag s j (j + 1 - d) = ∑ i, x i (j + 1 - d).
- **Notes:** Solution path: milestone 1 by induction on s, using that j-1-u ≠ j-1-t for u < s ≤ t < n (cast injectivity below n). Milestone 2 by induction on s generalizing j, with step value x j c + rs s (j-1) ((j-1) - s). Milestone 3 by sum_nbij' with inverse i ↦ (j - i).val, using -(n-1) = 1 in ZMod n. AG has the same shape, and every c equals j + 1 - d for d = (j + 1 - c).val. n = 1 is degenerate with 0 steps. The 4-node medium is the fixed instance and comes first.

#### H193 · Recursive-doubling (butterfly) all-reduce on 2^k nodes and a warp of 32

`hypercube_recursive_doubling_allreduce` · hard · 1-1.5 h

- **Spec:** Nodes are bit vectors Fin k → Bool, and flipAt t v = Function.update v t (!v t). step t b v = b v + b (flipAt t v): exchange with the partner across dimension t and add (the __shfl_xor_sync pattern). run x 0 = x, and run x (t+1) = if h : t < k then step ⟨t, h⟩ (run x t) else run x t, with values in ℤ. Prove ∀ v, run x k v = ∑ u, x u. As a corollary for k = 5, with Fintype.card (Fin 5 → Bool) = 32, five xor-shuffle rounds give every lane of a 32-lane warp the warp sum.
- **Constructs:** bit-vector nodes, Function.update, Finset.filter, Finset.sum_union with disjointness, involution flip ∘ flip = id, induction on rounds, Finset.sum_nbij' / Equiv for reindexing the partner's set
- **Milestones:**
  1. flipAt t (flipAt t v) = v, and (flipAt t v) j = v j for every j ≠ t.
  2. Invariant: for t ≤ k, run x t v = ∑ u ∈ univ.filter (fun u => ∀ j : Fin k, t ≤ j.val → u j = v j), x u.
  3. Split: for t < k, the agree-set of v at level t+1 is the disjoint union of the agree-sets of v and of flipAt ⟨t, _⟩ v at level t.
- **Notes:** Solution path: prove the invariant by induction on t using the split milestone and sum_union. At t = k the filter is all of univ. Probed: card (Fin 5 → Bool) = 32 by simp, and the run definition elaborates. A different topology and invariant shape (sums over subcubes) from the ring. The warp corollary is the GPU fixed instance.

#### H194 · Reduce-scatter: every node must send n−1 chunks

`reduce_scatter_send_lower_bound` · hard · 1-1.5 h

- **Spec:** Frozen support model on Fin n: supp : node → chunk → Finset node, initially supp v c = {v}. A message m = (src, dst, chunk) carries src's partial of that chunk, and the receiver combines: supp' w c = if w = m.dst ∧ c = m.chunk then supp w c ∪ supp m.src c else supp w c. Traces are Lists applied with foldl, and node c owns chunk c. Prove: if ∀ c, run tr c c = univ, then ∀ u, n - 1 ≤ (tr.filter (·.src = u)).length. Also prove, over ℚ with M ≥ 0, that u sends at least ((n : ℚ) - 1) * (M / n) bytes.
- **Constructs:** provenance invariant over traces (List.reverseRecOn / foldl_concat), existential witnesses in a list, injection chunk ↦ message, Finset.card_le_card_of_injOn, List.toFinset_card_le, Finset.card_erase_of_mem
- **Milestones:**
  1. Provenance: if u ∈ run tr w c and w ≠ u, then ∃ m ∈ tr, m.src = u ∧ m.chunk = c.
  2. (univ.erase u) ⊆ ((tr.filter (·.src = u)).map (·.chunk)).toFinset.
  3. #((tr.filter (·.src = u)).map (·.chunk)).toFinset ≤ (tr.filter (·.src = u)).length.
- **Notes:** Solution path: milestone 1 by snoc induction. A new member u of supp w c arrived from m.src, and either m.src = u (done) or u ∈ supp m.src c in the prefix (IH). Then the card chain gives n - 1 = #(univ.erase u) ≤ length. The model excludes coding across chunks, and the card says so. This problem and the all-gather medium give the per-phase bounds that ring all-reduce meets with equality.

#### H195 · Dally–Seitz: an acyclic CDG guarantees wormhole progress

`dally_seitz_wormhole_progress` · hard · 45-75 min

- **Spec:** Frozen wormhole model: channels C with [Finite C], packets P with [Nonempty P], and a relation dep. Each packet p holds worm p : List C with hne p : worm p ≠ [] and List.IsChain dep (worm p). Its head is (worm p).getLast (hne p). It requests a next channel wants p with dep (head p) (wants p). Prove: if ∀ c, ¬ Relation.TransGen dep c c, then some packet can advance: ∃ p, ∀ q, wants p ∉ worm q.
- **Constructs:** Relation.TransGen as a strict order, Finite.wellFounded_of_trans_of_irrefl with local IsTrans/Std.Irrefl instances, WellFounded.has_min, List.IsChain, List.relationReflTransGen_of_exists_isChain, TransGen.trans_left
- **Milestones:**
  1. Finite C and acyclic dep ⇒ WellFounded (flip (Relation.TransGen dep)).
  2. Every channel in a worm reaches that worm's head: c ∈ worm q → Relation.ReflTransGen dep c (head q).
  3. Some packet has a TransGen-maximal head: ∃ p, ∀ q, ¬ Relation.TransGen dep (head p) (head q).
- **Notes:** Solution path: take p with a maximal head (has_min on the range of head, nonempty since P is). If wants p is in q's worm, then dep (head p) (wants p) and ReflTransGen (wants p) (head q) give TransGen (head p) (head q), a contradiction. q = p is covered. Milestone 2 needs splitting the worm at c and applying relationReflTransGen_of_exists_isChain to the suffix. Probed milestone 1. Time lowered from 1-1.5 h: with milestones the path is short. Necessity (cyclic CDG ⇒ reachable deadlock) is out of scope.

#### H196 · Credit loop: the buffer must cover the round trip for full throughput

`credit_loop_bandwidth_delay_product` · hard · 1-1.5 h

- **Spec:** Cycle-level credit loop with B credits and a credit-return shift register pipe : List Bool of length L ≥ 1. Each cycle the saturated sender sends iff credits > 0 (send = decide (0 < credits)). Then credits' = credits - send + (pipe.headD false) and pipe' = pipe.tail ++ [send], starting from ⟨B, List.replicate L false⟩, and sent t is the send bit of run t. Prove (a) conservation: (run t).credits + (run t).pipe.count true = B. Prove (b) if B ≥ L + 1 (the buffer covers the round trip), then ∀ t, sent t. Prove (c) ∀ t, ∑ u ∈ range (L + 1), (if sent (t + u) then 1 else 0) ≤ B, so throughput is at most B/(L+1) when B < L + 1.
- **Constructs:** structure state + recursion on cycles, List.count_append/count_tail/count_replicate, shift-register characterisation, Finset.sum_range_succ of indicators, case analysis, omega
- **Milestones:**
  1. (run t).pipe.length = L for all t.
  2. Conservation: (run t).credits + (run t).pipe.count true = B.
  3. Window: (run (t + L)).pipe = (List.range L).map (fun u => decide (sent (t + u))).
- **Notes:** Probed the length invariant and the count lemmas. Solution path: (b) follows from conservation and count ≤ length = L. For (c), sends in [t, t+L) = count true of pipe(t+L) = B - credits(t+L), plus sent(t+L), which is at most 1 and only if credits(t+L) > 0. B = L stalls at cycle L, which shows the +1 in the bound. A distinct lesson from the safety medium: deterministic cycle timing and the bandwidth-delay product.

#### H197 · 1F1B: a valid pipeline order with at most p − s activations in flight

`one_f_one_b_memory_bound` · hard · 1.5-2 h

- **Spec:** inductive Op | F (k : ℕ) | B (k : ℕ) deriving DecidableEq. For stage s < p and m ≥ 1, let w = min (p - s) m and ops = (range w).map F ++ (range (m - w)).flatMap (fun k => [B k, F (k + w)]) ++ (range w).map (fun k => B (m - w + k)). inflight l = (#F in l : ℤ) - (#B in l). Prove (a) ops.Perm ((range m).map F ++ (range m).map B). Prove (b) ∀ j k, B k ∈ ops.take j → F k ∈ ops.take j. Prove (c) ∀ j, 0 ≤ inflight (ops.take j) ∧ inflight (ops.take j) ≤ w. Prove (d) ∃ j, inflight (ops.take j) = w, while the GPipe order reaches inflight m.
- **Constructs:** inductive Op, List.flatMap, List.take_append, List.countP_append/countP_flatMap, List.perm_iff_count, prefix reasoning, induction on steady-state pairs
- **Milestones:**
  1. inflight (l₁ ++ l₂) = inflight l₁ + inflight l₂.
  2. Steady phase: for every j, inflight (take j ((range r).flatMap fun k => [B k, F (k + w)])) ∈ {-1, 0}.
  3. Each F k and each B k with k < m occurs exactly once in ops (count = 1), and none with k ≥ m.
- **Notes:** Probed by #eval: for p = 4, s = 1, m = 6 the prefix inflights are [0,1,2,3,2,3,2,3,2,3,2,1,0]. Solution path: split take j over the three phases with take_append. The warm-up phase gives j, the steady phase gives w + {-1, 0}, and the cooldown decreases from w. (a) via perm_iff_count and milestone 3. (b) uses that F k sits in the warm-up (k < w) or immediately after B (k - w). The model covers only each stage's local op order, and the card says so.

**Features checked at the pin:**

| Feature | OK | Evidence |
|---|---|---|
| ZMod n as the ring node type: Fintype/DecidableEq with NeZero, ring arithmetic with casts | yes | Reviewer re-ran: `example (n : ℕ) [NeZero n] (i : ZMod n) : i - 1 + 1 = i := by ring`, `example (n) [NeZero n] (i : ZMod n) : i + (n : ZMod n) = i := by simp`, and `(Equiv.addRight (1 : ZMod n)).bijective : Function.Bijective (· + 1)` all compiled. ZMod.natCast_self : ∀ n, (n : ZMod n) = 0. |
| ZMod cast distinctness and val API | yes | #check ok: ZMod.natCast_eq_natCast_iff' : ↑a = ↑b ↔ a % c = b % c; ZMod.val_natCast_of_lt : a < n → (↑a).val = a; ZMod.natCast_zmod_val : [NeZero n] → ↑a.val = a. ZMod.natCast_self_eq_zero is an unknown constant (reconfirmed). |
| Fin n has no global CommRing instance (ring fails on Fin n) | **no** | Reviewer re-ran `example (n : ℕ) [NeZero n] (i : Fin n) : i - 1 + 1 = i := by ring`, which fails with 'ring_nf made no progress on the goal'. Decision: ZMod n for general rings, Fin 4 for fixed instances. |
| Fin 4 fixed ring: the 4-node all-reduce evaluates after fin_cases | yes | Reviewer probe with pred j := j + 3, rsSched s i := i - Fin.ofNat 4 s, agSched s i := i + 1 - Fin.ofNat 4 s, final = ag2∘ag1∘ag0∘rs2∘rs1∘rs0. `intro i c; fin_cases i <;> fin_cases c <;> simp +decide [final, agStep, rsStep, rsSched, agSched, pred, Fin.sum_univ_four] <;> ring` compiled. Plain `simp` (without +decide) leaves guards like `0 = 2 - ↑1` unnormalized for this schedule shape (trap for the card). |
| Finset sum API | yes | #check ok: Fin.sum_univ_four, Finset.sum_comm, Fintype.sum_prod_type, Finset.sum_nbij' (with i, j, hi, hj, left_inv, right_inv, h), Finset.sum_union, Finset.sum_mul, Finset.mul_sum. |
| Finset card API for the lower bounds | yes | #check ok: Finset.card_le_card_of_injOn (f) (MapsTo) (InjOn), Finset.card_erase_of_mem, Finset.card_univ_sdiff, List.toFinset_card_le, Nat.card_Ico. Finset.card_Ico is an unknown constant (use Nat.card_Ico). Reviewer compiled the one-message all-gather step `#(apply k m v) ≤ #(k v) + (if m.dst = v then 1 else 0)` with split_ifs + simp_all [Function.update_apply] + card_insert_le. |
| Telephone broadcast bound and the tight Fin 8 instance | yes | Reviewer compiled `#(run cs S) ≤ 2 ^ cs.length * #S` by induction cs generalizing S, with card_union_le + card_image_le + omega and a calc step. `run [fun i : Fin 8 => i + 1, fun i => i + 2, fun i => i + 4] {0} = univ := by decide` compiled. Nat.clog_le_iff_le_pow : 1 < b → (Nat.clog b x ≤ y ↔ x ≤ b ^ y) and `(Nat.clog_le_iff_le_pow (by norm_num)).2 h` compiled. |
| Tensor-parallel shards by reindexing | yes | Reviewer probe: `X * colShard A s = colShard (X * A) s := rfl` compiled (plain simp makes no progress). `X * B = ∑ s, colShard X s * rowShard B s` closes by `ext i j; simp [Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type, colShard, rowShard]`, and grind with the same lemmas fails. The Megatron σ-identity closes by the same simp call; without Fintype.sum_prod_type it does not. |
| ReLU counterexample for row-splitting the first layer | yes | Reviewer compiled `∃ (X : Matrix (Fin 1) (Fin 2 × Fin 1) ℝ) (A : Matrix (Fin 2 × Fin 1) (Fin 1) ℝ), (X * A).map relu ≠ ∑ s, (colShard X s * rowShard A s).map relu` with witnesses X = 1 and A p _ = if p.1 = 0 then 1 else -1, via congrFun twice and simp [Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type, colShard, rowShard, relu, Fin.sum_univ_two]. |
| Block-matrix 2-way lemmas (kept for the cheatsheet only) | yes | Matrix.mul_fromCols and Matrix.fromCols_mul_fromRows #check ok, and each closes its identity by rw. Plain `simp` closes the mul_fromCols identity (it is a simp lemma) but makes no progress on the fromCols_mul_fromRows one. |
| Tier check: the collective adjoint identities resist automation | yes | Reviewer probe: `simp [reduceScatter, inner2, allGather, Finset.sum_mul, Finset.sum_comm]` fails with 'maximum recursion depth' (sum_comm loops). `grind [Finset.sum_mul, Finset.sum_comm]` is rejected: 'invalid grind theorem, failed to find an usable pattern'. Same for the all-reduce self-adjoint goal. |
| Tier check: Dally–Seitz numbering medium resists automation | yes | Reviewer probe: `grind` fails and `aesop` reports 'made no progress' on the deadlock-configuration statement (S nonempty, ∀ p ∈ S, ∃ q ∈ S, held q = wants p, rank increasing ⇒ False). |
| XY routing rank: proof shape and tier | yes | Reviewer probe with rank E = x, W = Wd - x, N = Wd + 1 + y, S = Wd + 1 + Ht - y. Route lemmas rE/rW/rN/rS (`unfold route; split_ifs <;> simp_all <;> omega`) plus `cases d <;> cases d' <;> simp only [head, rank, rE, rW, rN, rS, Prod.mk.injEq] at * <;> omega` compiled. Once the rank is given, `grind [dep, inMesh, rank, head, route]` ALSO closes the verification in about 3 s, so the draft's 'naive automation times out' is wrong for grind. The medium's content is designing the rank (∃ rank is not closed) plus the adaptive cycle. |
| Dateline VC rank proof | yes | Reviewer compiled rank_hop : k < n → rank (hop s k) = s.val + k, via by_cases n ≤ s+k, Nat.mod_eq_sub_mod, Nat.mod_eq_of_lt. The main theorem is `obtain ⟨s,t,k,hk,rfl,rfl⟩ := h; rw [rank_hop .., rank_hop ..]; omega` with dist_lt. `grind [dep, hop, rank, dist]` fails, and `simp ...; split_ifs; omega` fails on the % goals. |
| Credit safety is not closed without the invariant | yes | Reviewer probe: `induction h with \| refl => simp [init] \| tail _ hs ih => grind [Step]` fails on buf ≤ B (the arrive case is stuck at B + 1 ≤ c.buf). The inductive Step with structure-update constructors compiled. |
| Relation.TransGen / ReflTransGen API and the 4-ring cycle | yes | Reviewer re-ran `.tail (.tail (.tail (.single (show dep4 0 1 from rfl)) (show dep4 1 2 from rfl)) (show dep4 2 3 from rfl)) (show dep4 3 0 from rfl) : Relation.TransGen dep4 0 0` with dep4 c c' := c' = c + 1 on Fin 4; it compiled. #check ok: Relation.reflTransGen_iff_eq_or_transGen, Relation.TransGen.trans_left. |
| Finite + acyclic ⇒ well-founded (wormhole hard path) | yes | Reviewer re-ran `haveI : IsTrans C (flip (TransGen dep)) := ⟨fun a b c h1 h2 => TransGen.trans h2 h1⟩; haveI : Std.Irrefl (flip (TransGen dep)) := ⟨fun a => hac a⟩; exact Finite.wellFounded_of_trans_of_irrefl _`; it compiled. WellFounded.has_min #check ok. |
| List.IsChain for wormhole worms | yes | #check ok: List.relationReflTransGen_of_exists_isChain : IsChain r l → ∀ (hne : l ≠ []), ReflTransGen r (l.head hne) (l.getLast hne); List.isChain_cons_cons. |
| Max-element lemma for the numbering medium | yes | Finset.exists_max_image : s.Nonempty → ∃ x ∈ s, ∀ x' ∈ s, f x' ≤ f x (#check ok). |
| Hypercube (bit-vector) nodes | yes | Reviewer probe: flipAt t v := Function.update v t (!v t), and run x (t+1) := if h : t < k then step ⟨t, h⟩ (run x t) else run x t elaborates. `Fintype.card (Fin 5 → Bool) = 32 := by simp` compiled. Function.update_apply #check ok. |
| Trace folding | yes | #check ok: List.foldl_concat, List.reverseRecOn. Reviewer compiled an induction on a foldl trace generalizing the state (the all-gather invariant step). |
| Schedule lists for 1F1B | yes | #check ok: List.take_append : take i (l₁ ++ l₂) = take i l₁ ++ take (i - l₁.length) l₂; List.countP_flatMap; List.perm_iff_count. Reviewer #eval of the inflight prefixes of ops 4 1 6 (w = 3) gives [0,1,2,3,2,3,2,3,2,3,2,1,0], which confirms the frozen formula peaks at w and ends at 0. Op needs `deriving DecidableEq`. |
| Credit loop shift register | yes | Draft probe (length invariant by induction t; simp [run, CL.step, ih]; omega). Reviewer reconfirmed List.count_tail, List.count_replicate and Nat.mod_eq_sub_mod #check ok. |
| Missing names (do not use on cards) | **no** | The reviewer reconfirmed unknown constants List.prefix_append_iff, Finset.card_Ico and ZMod.natCast_self_eq_zero. The draft also reported Finset.exists_le_card_fun_of_mul_le_card, Set.Finite.exists_maximal_wrt, Finset.pow_card_le_card, Nat.pow_le_iff_le_clog, Nat.pow_lt_iff_lt_clog, Nat.le_pow_iff_clog_le, List.count_map and List.isPrefix_append as unknown. |

**Open questions for the topic pilot:**

- The brief's claim that ring all-reduce is bandwidth-optimal at 2(n-1)/n·M for arbitrary all-reduce algorithms (Patarasuk–Yuan) is not formalized. The catalog proves per-phase bounds instead: the reduce-scatter send bound (hard) and the all-gather receive bound (medium), both assuming one chunk per message and no coding across chunks. Is that reduction acceptable?
- Fin n has no global CommRing instance at the pin (reconfirmed), so the catalog uses ZMod n with [NeZero n] for general rings and Fin 4 / Fin 8 for fixed instances. Confirm this convention across systems topics 11-22 so ring problems look alike.
- Counts are 4 easy / 11 medium / 6 hard against targets 3 / 10 / 6. None looks like padding: each warm-up's API is used by later problems, and each medium teaches a distinct technique. If the integrator wants exactly 3 easy, the ZMod ring-addressing warm-up is the one to drop, provided an earlier systems topic introduces ZMod n with NeZero.
- 1F1B is modelled only as each stage's local op order. A cross-stage timing model (start cycles respecting the F/B dependencies, makespan m + p - 1 plus cooldown) could be a seventh hard problem.
- The necessity direction of Dally–Seitz (under deterministic routing, a cyclic CDG admits a reachable deadlock) is omitted because it needs a packet-injection semantics. The 4-ring warm-up and XY part (b) only exhibit cycles.
- Two mediums (the 4-node schedule and XY part (a)) are closed by automation once the learner's def (schedule or rank) is supplied. Their content is the design. Confirm the integrator accepts this pattern rather than banning grind/simp +decide, since a ban would turn them into tedious case bashing without adding insight.
- Easy-tier IDs: §11 numbers the easy tier E001-E127, with domain warm-ups grouped by topic. Where the topic-22 warm-ups go (appended after E127, or after other new topics' warm-ups) is up to the integrator, followed by tools/lean_renumber.py.

<details><summary>Reviewer's changes to the draft</summary>

- Replaced the easy two_way_tensor_parallel_split (fromCols/fromRows, where plain `simp` closes the first identity and no later problem used that API) with tensor_parallel_shards. It introduces the colShard/rowShard reindexing convention that the Megatron medium actually uses: (a) the column split is rfl, and (b) the row split is ext + simp with Matrix.mul_apply/sum_apply/Fintype.sum_prod_type (probed; grind fails).
- Megatron medium: restated to build on the new warm-up, fixed the counterexample statement (the draft's undefined `rowShardX` is now colShard X with explicit types Fin 1 × (Fin 2 × Fin 1) × Fin 1), probed the witnesses, and lowered the time to 10-15 min.
- 4-node ring medium: wrote the frozen step definitions out in full. Corrected the tactic claim: with the natural schedule `i - Fin.ofNat 4 s`, `simp ... <;> ring` leaves guards such as `0 = 2 - ↑1`, and `simp +decide` is needed (probed). Recorded this as a card trap.
- XY routing medium: the reviewer probe shows `grind [dep, inMesh, rank, head, route]` closes the rank verification once the rank is supplied. The draft's 'automation times out' applied only to simp_all. The notes now say the content is designing the rank (the ∃ is not closed) plus the adaptive cycle. Gave the explicit 4-channel cycle and destinations for part (b), made the ∀ Wd Ht ∃ rank quantifier order explicit, and lowered the time to 15-20 min.
- Dateline medium: froze the exact hop/dist/dep definitions. Reviewer proved it in about 10 lines (rank-of-hop helper with Nat.mod_eq_sub_mod / Nat.mod_eq_of_lt, then omega); grind and simp+split_ifs+omega fail. Time lowered to 10-15 min.
- Collective adjoints medium: completed the tier check the draft left open. `simp [..., sum_comm]` hits maximum recursion and `grind [Finset.sum_comm]` is rejected as having no usable pattern, so the medium tier stands. Part (c) is now stated precisely (bcast/reduceSum with ⬝ᵥ). Corrected the Megatron attribution: broadcast/reduce adjointness is Megatron's f operator, not 'all-reduce self-adjoint = g'.
- Collective-specs warm-up switched from ℤ to ℝ, so the adjoint medium's 'use the warm-up definitions over ℝ' is consistent.
- Telephone medium: added a tightness part (an explicit 3-round schedule informs all of Fin 8, probed by decide), made the push-only model explicit, and probed the bound proof.
- All-gather medium: made the effective-message semantics precise (Function.update, no-op otherwise) and stated the ℚ byte bound exactly. Reviewer compiled the one-message card step.
- Credit safety medium: probed that grind [Step] fails on buf ≤ B without the conservation invariant, which confirms the lesson. Described the constructors precisely.
- Pipeline fill medium: added the s + 1 < p guard to the dependency condition and made the diagonal upper bound an explicit ∀ statement.
- Ring all-reduce hard: specified how rs/ag are sequenced (ag 0 = rs (n-1)) and sharpened the milestone and solution-path notes (-(n-1) = 1 in ZMod n, surjectivity of d ↦ j + 1 - d).
- Hypercube hard: froze the run definition with `if h : t < k`, the value type ℤ and the flipAt definition (probed to elaborate), and added the t ≤ k guard to the invariant milestone.
- Reduce-scatter hard: froze the combine rule as an explicit if-update and recast milestone 2 as a Finset subset statement.
- Wormhole hard: made [Nonempty P], hne and the head definition explicit, noted the worm-splitting step for milestone 2, and lowered the time to 45-75 min.
- Credit loop hard: froze send = decide (0 < credits) and headD false, stated (c) as a Finset.range indicator sum, and noted that B = L stalls.
- 1F1B hard: added `deriving DecidableEq`, verified the formula by #eval of the prefix inflights, and added 'none with k ≥ m' to the count milestone.
- Re-verified 20+ features myself (WF from acyclic, the TransGen cycle, clog, IsChain→ReflTransGen, exists_max_image, ZMod cast lemmas, sum_nbij', card_le_card_of_injOn, perm_iff_count, take_append, countP_flatMap, Fin ring failure, missing names). Added Nat.card_Ico as the existing replacement for the missing Finset.card_Ico.
- Reordered the entries into teaching order: collective semantics, then lower bounds and latency, then pipeline, then routing/deadlock, then flow control. No duplicates were found against lean/INDEX.md (no networking or collective problems exist in topics 01-10).

</details>
