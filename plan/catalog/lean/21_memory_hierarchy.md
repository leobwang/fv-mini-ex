# Lean 21 · Memory hierarchy and caching theory

Catalog section for `lean/medium|hard/21_memory_hierarchy/` (warm-ups in `lean/easy/`). Part of `plan/BUILD_SPEC.md`; index and change log in [`../lean.md`](../lean.md). Source: catalog run, reviewed.

## Topic conventions

**Topic conventions (lean 21_memory_hierarchy, fixed by the pilot E166–E169 and M313)**

- **Files and header.** Each problem has four files: `problem.lean`, `solution.lean`, `guide.lean` and `cheatsheet.md`. The header line is `/- ID | Title | time | tags…, mathlib`, followed by `GOAL` and then a `GUIDE` block. The GUIDE block lists the R-range, points to cheatsheet.md and guide.lean, and says "Each theorem below has a SKELETON".
  - Imports and namespaces: `import Mathlib`, then `namespace <ID>` (for example `namespace M313`). The guide uses `namespace <ID>Guide`.
  - If a problem uses `*ᵥ`, put `open Matrix` after the import and before `namespace` in all three .lean files.
  - Spec text sits between `-- BEGIN SPEC`/`-- END SPEC`, each definition with a one-line comment that says what it models. `HINTS` H1–H3 come after `end <ID>`.
  - The solution carries `-- WHY:` comments on the non-obvious steps.
- **Frozen vocabulary. Later problems copy these verbatim.**
  - **Roofline (E166):** `def attainable (P β I : ℝ) : ℝ := min P (β * I)` and `noncomputable def ridge (P β : ℝ) : ℝ := P / β`. The memory roof is always written `β * I`, never `I * β`.
  - **Run (E167):** `inductive Run {α : Type} [DecidableEq α] (k : ℕ) : Finset α → List α → ℕ → Prop`.
    - Constructors: `nil (C)`, `hit (hx) (rest)`, `load (hx) (hroom : C.card < k) (rest)` and `evict {x v} (hx) (hv : v ∈ C) (hfull : C.card = k) (rest)`.
    - The cache after `evict` is `insert x (C.erase v)`, and the miss count is `c + 1`.
    - Keep the premise names exactly as given, because cheatsheets refer to `case hx`, `case hroom` and `case rest`.
    - Every card that uses `Run` says that "demand paging loses nothing" is assumed and not proved.
  - **FIFO (E168):** `fifoStep k q x := if x ∈ q then q else if q.length < k then q ++ [x] else q.tail ++ [x]`, and `fifoMisses k : List α → List α → ℕ` with the pattern `| q, x :: σ => (if x ∈ q then 0 else 1) + …`. Belady's sequence is `beladySeq`.
  - **LRU:** `lruStep k c x := (x :: c.erase x).take k`, and `lruMisses` has the same shape as `fifoMisses`. E168's guide W2 already defines both and measures LRU = 10 misses with k = 3 and 8 with k = 4 on Belady's sequence. LRU problems must reproduce that text exactly, with the type variable `α`.
  - **ECC (E169):** `H : Matrix (Fin 3) (Fin 7) (ZMod 2)` as a `!![…]` literal, with row 0 holding the least significant bit. `enc m` is a `![…]` with data at Lean positions 2, 4, 5, 6. An error is `+ Pi.single j 1`.
    - Positions are 0-based in Lean and 1-based in the Hamming layout. Every ECC card has to say so.
  - **Layout (M313):** an address `x` lies in line `x / B`. A scan is `scanLines B a L := (Finset.Ico a (a + L)).image (· / B)`.
    - Bounds are multiplied out rather than divided (`card * B ≤ L + 2 * B - 1`).
    - Write products as `ℓ * B`, the form R9/R10 produce (`x / B * B`). Use `B * z` only where `Nat.add_mul_div_left` needs it.
- **SKELETONs.**
  - Format: numbered steps, with R-numbers right-aligned, and each step says which hypothesis or goal it acts on.
  - Checkpoints use the form `checkpoint   h : …` or `checkpoint   ⊢ …`, lowercase as in E166. E167 writes `Checkpoint:`, so make it consistent.
  - Every SKELETON gives the "on paper" plan first: the trace table, or the witness idea.
- **Lessons from the M313 learner run. Do not repeat these gaps.**
  - When a SKELETON cites floor or monotonicity facts, name the term each one is applied to, for example "R9 on `a`, R10 on `a + L - 1`, R11 on `h1` and `h2`".
  - When one `rw [lemma _ h]` has to fire on several occurrences, say "twice" or have the entry name the argument. R20 now does this.
  - When a trap names an idea, show its concrete form in the SKELETON. Example: "the first word of line ℓ, not below a: `max a (ℓ * B)`".
  - Time: the learner measured 25–35 min against a header of 15–20 min. For Nat-division and witness mediums, budget the upper end or more.
- **Guide placeholder objects.** Never use the problem's own objects in the guide.
  - Used so far:
    - E166: `capped c x = min c (x + 1)` and `perUnit x n = x / n`.
    - E167: `Route E a b n` with constructors `arrive`, `road` and `via (m := …)`.
    - E168: `coldMisses`, an unbounded cache.
    - E169: the 3-bit repetition code `R`/`rep`.
    - M313: generic Finset/Nat placeholders, with the shift `(· + 1)` as W3.
  - Reuse these where they fit. Where the problem has a peak `P`, the cheatsheet must say that the entry's `P` means "rest of goal" and is not the peak.
- **Measured automation facts.**
  - `decide` works on:
    - the FIFO and LRU simulators on 12 requests;
    - `Finset` `∈`, `∉` and `card` built from `insert`/`erase`/`∅`;
    - `∀ m : Fin 4 → ZMod 2` and `∀ j : Fin 7` on `*ᵥ` (both checked);
    - 112 cases for revert m j.
  - Where `decide` fails:
    - It needs `revert` (or `decide +revert`) when variables are in the context.
    - It fails on `?v` metavariables, so name implicits like `(v := 2)`.
    - It cannot decide `∀` over lists. Use `push Not` (not `push_neg`), then `refine ⟨w, ?_⟩`.
  - `native_decide` is banned.
  - `simp`, `grind`, `linarith` and `nlinarith` cannot clear `P / β`. The fix is `rw [ridge, div_le_iff₀ hβ, mul_comm] at h`, or `le_div_iff₀` for the mirrored case, because both lemmas put the divisor last.
  - On `Run` goals, `repeat' constructor`, `aesop` and `grind` all fail. Apply the constructors explicitly, with `(by decide)` for the side conditions.
  - `omega` and simulators: `omega` treats `x / B`, `ℓ * B` and `max` as atoms, but it does not run a simulator; `decide` is the tool for that. Two caveats:
    - It fails on `(y + 1 - x) * B` until you `rw [Nat.sub_mul, Nat.add_mul]`.
    - `ℓ * B` and `B * ℓ` are different atoms to it.
  - Lemma signature quirks:
    - `Nat.lt_div_mul_add (a := x) hB` needs the named argument.
    - In `Nat.mul_le_mul_right k h`, the factor `k` comes first.
    - `Nat.div_eq_iff hB` produces `ℓ * B ≤ x ∧ x ≤ ℓ * B + B - 1`.
  - `simp [scanLines]` closes the empty-scan case.
- **ℕ subtraction trap.** `a + L - 1` is the last address only when `0 < L`. Specs either assume `0 < L` or split off the `L = 0` (or `m = 0`) case on its own.

No files were edited.


**Scope:** Topic 21 proves what caches and memory hierarchies guarantee. It covers address-to-line and set mapping and paging theory: demand-paging runs, compulsory and conflict misses, LRU's stack and marking properties, LRU's worst case on loops, Belady's OPT, Sleator-Tarjan k-competitiveness and the deterministic lower bound. It also covers ideal-cache I/O bounds (scans, cache-oblivious transpose under the tall-cache assumption, tiled matmul traffic), roofline and bandwidth-bound LLM decode (dense and MoE), SECDED Hamming ECC, and consistent hashing. Out of scope, because they belong to systems or concurrency topics: cache coherence protocols (MESI and the like), DRAM timing and concurrency. Unlike topic 07 there is no floating point. Every performance quantity is a real number in a frozen roofline model, and every cache is a spec-level state machine over Finset or List.

**Libraries and features:** Mathlib only, no physlib (`import Mathlib`; header tag `mathlib`). Finset: card, insert/erase, image, biUnion, product, filter, sdiff, Icc/Ico, exists_min_image/exists_max_image. List: take, erase, toFinset, idxOf, flatten, replicate, finRange, find?, take_append. Nat: division, mod and testBit. `ZMod 2` with `Matrix`/`*ᵥ` (needs `open Matrix`) and `Pi.single`. Real `min`/`max` and division lemmas. `decide` for fixed small instances. One shared inductive `Run` relation (demand paging) is defined, with the same frozen text, in every paging problem. One shared operational LRU (`lruStep`/`lruMisses`) is used in every LRU problem.

**Modeling rules** (every problem in this topic states these):

- Pages and requests: a page is any `α` with `[DecidableEq α]` (ℕ or `Fin n` in concrete instances). A request sequence is a `List α` served head first, and time is the list position. The cache is fully associative with capacity k pages, and its contents are a `Finset α`. A miss costs 1 and a hit costs 0; nothing else is counted.
- Shared demand-paging run model. Its frozen text is identical in every problem that uses it: `inductive Run (k : ℕ) : Finset α → List α → ℕ → Prop` with constructors `nil C : Run k C [] 0`, `hit : x ∈ C → Run k C σ c → Run k C (x :: σ) c`, `load : x ∉ C → C.card < k → Run k (insert x C) σ c → Run k C (x :: σ) (c+1)` and `evict : x ∉ C → v ∈ C → C.card = k → Run k (insert x (C.erase v)) σ c → Run k C (x :: σ) (c+1)`. The last index is the number of misses. A page enters only on its own miss, loading is forced while there is room, and exactly one page is evicted per miss when the cache is full: no prefetch and no eviction on hits. That demand paging loses nothing (any run can be made a demand run without more misses) is a standard fact that is NOT proved in this topic, and cards must say so. `Run` exposes no final state, so a composition lemma takes the form `Run k D σ c → Run k C (block ++ σ) (c + d)`.
- Offline vs online. An offline algorithm (OPT, the ideal cache) is the existence of a `Run`, so it sees the whole sequence. A deterministic online policy is `structure Policy α where victim : List α → Finset α → α → α; victim_mem : ∀ h C x, C.Nonempty → victim h C x ∈ C`. It sees only the history (most recent first), the cache and the current request. Its cost is the frozen `onlineMisses k P h C σ`: a hit costs 0; on a miss it loads if `C.card < k`, otherwise it evicts `P.victim h C x`.
- Next use: `nextUse σ p := σ.idxOf p`, which equals σ.length when p never occurs again. Belady/FF evicts a page that maximizes nextUse over the remaining sequence (the tail after the current request).
- LRU is the frozen operational definition on a list ordered most-recent-first: `lruStep k c x := (x :: c.erase x).take k` and `lruMisses k c (x :: σ) := (if x ∈ c then 0 else 1) + lruMisses k (lruStep k c x) σ`. FIFO is a queue ordered oldest-first: on a miss, append, and drop the head when the queue is full. Both start from [] unless stated otherwise.
- Memory layout: addresses are ℕ word addresses. A line holds B words (B > 0; B = 2^β where alignment matters), and address a lies in line a / B. A cache with S sets and line size B maps a to set (a / B) % S and tag a / B / S. An n×n row-major matrix at base address base stores (i, j) at base + i*n + j. Matrix sizes are fixed first (n = 2^k for recursive algorithms).
- Ideal-cache model (Frigo et al.): fully associative, capacity M lines, optimal offline replacement. 'The ideal cache incurs at most c misses on trace τ' is stated as `∃ c', Run M ∅ (τ.map (· / B)) c' ∧ c' ≤ c`. The tall-cache assumption is stated in lines: `2 * B ≤ M`. Bounds avoid ℕ division by multiplying out (`c * 2^β ≤ 2 * 4^k`).
- Roofline performance model over ℝ, never floats. A kernel with F flops and Q bytes of slow-memory traffic, on a machine with peak P > 0 flop/s and bandwidth β > 0 byte/s, takes time max (F / P) (Q / β). Attainable throughput is min P (β * I), with intensity I = F / Q. Compute and transfer overlap perfectly, and there are no other costs.
- LLM decode model. One decode step for a batch of b sequences reads every active weight byte from HBM exactly once, plus each sequence's KV-cache bytes, and does 2 flops per active parameter per token. On-chip memory holds nothing across steps. Dense: the active parameters are all N parameters at w bytes each. MoE: shared bytes plus the union of the experts routed to by the batch's tokens, each expert costing e bytes. All quantities are reals with positivity hypotheses stated.
- ECC: bits are `ZMod 2`, words are `Fin n → ZMod 2`, a single-bit error at position j is `+ Pi.single j 1`, and a double error is the sum of two singles at distinct positions. The concrete matrices (Hamming(7,4), extended (8,4)) are frozen in the spec. In the general extended Hamming code of length 2^r, position 0 is the overall parity bit and check row i covers the positions j with `Nat.testBit j i`. Spec decoders must not build terms with tactics (a `Fin` built `by omega` blocks `decide`).
- Consistent hashing: the ring is the positions 0..m-1 (ℕ < m, all node and key positions assumed < m). The clockwise distance is `cw m p q := (q + m - p) % m`. A key at position p is owned by a node q ∈ N that minimizes cw m p q (its clockwise successor, inclusive). Ownership is the relation `IsOwner m N p q := q ∈ N ∧ ∀ q' ∈ N, cw m p q ≤ cw m p q'`, not a computed function, and owner existence is part of the spec so the relation is not vacuous.
- Fixed small instances come first: the FIFO anomaly on [1,2,3,4,1,2,5,1,2,3,4,5], the LRU loop over 4 pages with k = 3, Hamming(7,4) and (8,4), and the k = 2 adversary over Fin 3. General k, general r and general n = 2^k appear only in hard problems or milestones.

| ID | Title | Tier | Time | Was |
|---|---|---|---|---|
| E166 | Roofline: the ridge point | easy | 2-3 min |  |
| E167 | A paging run by hand | easy | 2-3 min |  |
| E168 | FIFO's Belady anomaly | easy | 1-2 min |  |
| E169 | Hamming(7,4) codewords have zero syndrome | easy | 2-3 min |  |
| M313 | Cache lines touched by a scan | medium | 15-20 min |  |
| M314 | A power-of-two stride thrashes a direct-mapped cache | medium | 15-20 min |  |
| M315 | Any window with k new pages forces a miss | medium | 10-15 min |  |
| M316 | Cold-start misses: every new page costs a miss | medium | 15-20 min |  |
| M317 | LRU thrashes on a loop one page too big | medium | 15-20 min |  |
| M318 | Roofline: kernel fusion never hurts | medium | 10-15 min |  |
| M319 | LLM decode is bandwidth-bound | medium | 15-20 min |  |
| M320 | MoE decode reads the union of routed experts | medium | 15-20 min |  |
| M321 | Tiled matmul: traffic, reuse and the best tile | medium | 15-20 min |  |
| M322 | Write a SECDED(8,4) decoder | medium | 15-20 min |  |
| H185 | LRU is a stack algorithm: no Belady anomaly | hard | 45-75 min |  |
| H186 | LRU keeps every page of a phase | hard | 45-75 min |  |
| H187 | Belady's farthest-in-future is optimal | hard | 1.5-2 h |  |
| H188 | Sleator-Tarjan: LRU is k-competitive | hard | 1.5-2 h |  |
| H189 | No deterministic paging policy beats ratio k (k = 2) | hard | 45-75 min |  |
| H190 | Cache-oblivious transpose needs only compulsory misses | hard | 1.5-2 h |  |
| H191 | Extended Hamming codes are SECDED (and (72,64) is one) | hard | 60-90 min |  |

#### E166 · Roofline: the ridge point

`roofline_ridge_point` · easy · 2-3 min

- **Spec:** Let `attainable P β I := min P (β * I)` over ℝ (P peak flop/s, β bytes/s, I flops per byte). For 0 < β, prove two facts. If P / β ≤ I then attainable P β I = P (compute-bound). If I ≤ P / β then attainable P β I = β * I (bandwidth-bound).
- **Constructs:** the roofline definition, min_eq_left / min_eq_right, div_le_iff₀ / le_div_iff₀
- **Notes:** Introduces the frozen roofline vocabulary that the fusion, decode, MoE and tiling mediums reuse. The automation sweep fails, because the division must be cleared by hand.

#### E167 · A paging run by hand

`a_paging_run_by_hand` · easy · 2-3 min

- **Spec:** Using the shared demand-paging relation `Run` (hit / load / evict, with the number of misses as the last index), prove `Run 2 ∅ [1, 2, 1, 3, 1] 3` by applying the constructors. Choose the victim 2 at the request for 3.
- **Constructs:** the shared Run inductive, constructor application `.load/.hit/.evict`, named implicit argument `(v := 2)`, decide for side conditions
- **Notes:** The core definition of the paging block, used by 4 mediums and 5 hards. The card explains each constructor and that runs are demand paging (no prefetch, forced loads). Probe: the explicit term compiles; `repeat' constructor`, aesop and grind fail. Do not also ask for optimality, which is the cold-start medium.

#### E168 · FIFO's Belady anomaly

`fifo_belady_anomaly` · easy · 1-2 min

- **Spec:** With the frozen FIFO simulator (`fifoStep k q x := if x ∈ q then q else if q.length < k then q ++ [x] else q.tail ++ [x]`, and `fifoMisses k q σ`), prove fifoMisses 3 [] σ = 9 ∧ fifoMisses 4 [] σ = 10 for σ = [1,2,3,4,1,2,5,1,2,3,4,5]: a bigger cache causes more misses.
- **Constructs:** decide on a computable cache simulator, structural recursion on the request list
- **Notes:** Probe passed by decide. Sets up the LRU stack-property hard (LRU has no such anomaly). The card shows the LRU counts (10 and 8) as a contrast, not as a spec.

#### E169 · Hamming(7,4) codewords have zero syndrome

`hamming_7_4_syndrome` · easy · 2-3 min

- **Spec:** Take the frozen parity-check matrix H : Matrix (Fin 3) (Fin 7) (ZMod 2), whose column j is the binary expansion of j+1, and the encoder enc : (Fin 4 → ZMod 2) → Fin 7 → ZMod 2, which puts data at 1-indexed positions 3,5,6,7. Prove ∀ m, H *ᵥ enc m = 0. Also prove ∀ j, H *ᵥ Pi.single j 1 = fun i => H i j: the syndrome of a single-bit error is that position's column.
- **Constructs:** ZMod 2, !![..] matrix literals, *ᵥ (open Matrix), Pi.single, decide over Fin 4 → ZMod 2
- **Notes:** Both theorems were re-probed by decide. Trap for the card: `*ᵥ` needs `open Matrix`. Introduces the ECC notation used by the SECDED(8,4) medium and the general extended-Hamming hard.

#### M313 · Cache lines touched by a scan

`cache_lines_of_a_scan` · medium · 15-20 min

- **Spec:** For B > 0 and L > 0, prove three facts. First, the lines touched by the contiguous address range [a, a+L) form exactly an interval: (Finset.Ico a (a+L)).image (· / B) = Finset.Icc (a / B) ((a + L - 1) / B). Second, the interval's card is ≤ (L + B - 1) / B + 1. Third, the card is exactly L / B when B ∣ a and B ∣ L (the scan bound of the ideal-cache model).
- **Constructs:** Finset.ext with mem_image/mem_Icc, Nat.div_le_div_right, Nat.div_mul_le_self / Nat.lt_div_mul_add (witness max a (ℓ*B)), Nat.card_Icc
- **Notes:** Surjectivity is the real step: for a line ℓ in the interval, the witness address is max a (ℓ * B). omega cannot handle division by a variable B. The sweep (re-run) fails on the image equation.

#### M314 · A power-of-two stride thrashes a direct-mapped cache

`direct_mapped_conflict_thrash` · medium · 15-20 min

- **Spec:** With set (a/B) % S and tag a/B/S (S, B > 0), first prove that addresses a and a + S*B fall in the same set with tags differing by 1. Then take two frozen caches, both starting empty: the direct-mapped cache (state ℕ → Option ℕ, set ↦ tag) and the 2-way LRU set-associative cache (state ℕ → List ℕ, at most 2 tags per set, MRU first). On the alternating trace alt a n, which is [a, a + S*B] repeated n times, prove that the direct-mapped cache misses on all 2n accesses, while the 2-way cache misses exactly 2 times for n ≥ 1.
- **Constructs:** Nat.add_mul_div_right (stride written a + S * B), Nat.add_mul_mod_self_right, Function.update / update_self / update_of_ne, induction on n with a generalized cache-state invariant
- **Notes:** Conflict misses vs associativity. Both simulators are frozen computable defs. n is a variable, so decide cannot brute-force it. The induction needs the state invariant after each pair of accesses (direct-mapped: the set holds the tag of a + S*B; 2-way: the set holds both tags), so the learner must generalize.

#### M315 · Any window with k new pages forces a miss

`a_full_window_forces_a_miss` · medium · 10-15 min

- **Spec:** For the shared `Run` relation, prove that if Run k D w c, p ∈ D, D.card ≤ k and k ≤ (w.toFinset.erase p).card, then 1 ≤ c. In words: if the cache holds p and the next window requests k distinct pages other than p, every paging algorithm misses inside the window.
- **Constructs:** rule induction / cases on Run with a fixed index (the `generalize` index trap), Finset.card_le_card, Finset.erase_subset_erase, Finset.card_erase_of_mem
- **Notes:** Key step: a zero-miss run never changes the cache, so w.toFinset ⊆ D, and then (w.toFinset.erase p).card ≤ D.card - 1 < k (k ≥ 1 because p ∈ D). The sweep (re-run) fails. This is the OPT lower-bound lemma that the LRU-competitive hard reuses as a milestone.

#### M316 · Cold-start misses: every new page costs a miss

`cold_start_misses` · medium · 15-20 min

- **Spec:** For the shared `Run` relation, prove that Run k ∅ σ c implies σ.toFinset.card ≤ c: from an empty cache, every algorithm misses at least once per distinct page.
- **Constructs:** rule induction on Run generalizing the start state, Finset sdiff (subset of insert x (σ.toFinset \ C')), Finset.card_insert_le, Finset.card_le_card
- **Notes:** Generalize to Run k C σ c → (σ.toFinset \ C).card ≤ c. In the evict case use (x::σ).toFinset \ C ⊆ insert x (σ.toFinset \ insert x (C.erase v)), which holds because v ∈ C. This differs from the window medium, which is a zero-miss invariant rather than counting. It is the lower half of the remark that the transpose is I/O-optimal. The sweep (re-run) fails.

#### M317 · LRU thrashes on a loop one page too big

`lru_loop_thrash` · medium · 15-20 min

- **Spec:** Fixed instance k = 3 with cyc n := (List.replicate n [0,1,2,3]).flatten (n passes over 4 pages). First, for the frozen operational LRU, prove lruMisses 3 [] (cyc n) = 4 * n: LRU misses every request. Second, prove ∀ m, ∃ c, Run 3 ∅ (cyc (3*m)) c ∧ c ≤ 4*m + 2: an offline algorithm misses about once per three requests, so on this input LRU is a factor k = 3 worse than optimal.
- **Constructs:** generalizing the start state to a periodic LRU state ([3,2,1] after each pass), List.replicate_succ / flatten_cons unfolding with decide on concrete states, a Run block lemma `Run 3 {1,2,3} σ c → Run 3 {1,2,3} (cyc 3 ++ σ) (c + 4)` built by constructors, induction on n and m
- **Notes:** Replaces the draft's 'LRU compulsory misses' medium, whose content is now the corollary of the LRU marking hard. It shows that the ratio k in the competitive hard is attained. Feasibility: OPT(cyc (3m)) = 4m+2 by FF simulation, and the FF cache is {1,2,3} after cycles 3 and 6, so a 12-request block with 4 misses returns to {1,2,3}; the initial cyc 3 from ∅ costs 6 and ends at {1,2,3}. The card must say a Run has no final state, so composition is written as the block lemma above. Part 1 is not closed by `induction n <;> simp_all` (re-probed). If the two 12-step constructor chains blow the 20 min budget, the authoring agent may give the periodic state {1,2,3} in a hint.

#### M318 · Roofline: kernel fusion never hurts

`roofline_kernel_fusion` · medium · 10-15 min

- **Spec:** Let kTime P β F Q := max (F/P) (Q/β) over ℝ (P, β > 0). Take two kernels (F₁,Q₁) and (F₂,Q₂), and an intermediate of X bytes that kernel 1 writes and kernel 2 reads (0 ≤ X ≤ Q₁, X ≤ Q₂). Prove that the fused kernel's time kTime (F₁+F₂) (Q₁+Q₂-2X) is ≤ kTime F₁ Q₁ + kTime F₂ Q₂. Then prove that if both kernels and the fused one are bandwidth-bound (F/P ≤ Q/β), the fused time equals the unfused time minus 2X/β.
- **Constructs:** max_le, le_max_left/right, max_eq_right, add_div / sub_div, div_le_div_of_nonneg_right
- **Notes:** Uses the frozen roofline time model (compute and transfer overlap). The sweep (re-run) fails on part 1. Part 2 pins down the exact saving, so a vacuous ≤ proof is not enough.

#### M319 · LLM decode is bandwidth-bound

`decode_is_bandwidth_bound` · medium · 15-20 min

- **Spec:** Dense decode: N parameters at w bytes each, batch b, kv KV-bytes per sequence, all positive reals. One step takes stepTime = max (2*N*b/P) ((w*N + b*kv)/β). Prove three parts. (i) Tokens per second b / stepTime is ≤ β*b/(w*N + b*kv), with equality when 2*N*b*β ≤ P*(w*N + b*kv) (below the ridge), so at b = 1 throughput is at most β/(w*N + kv). (ii) For b₁ < b₂, both below the ridge, throughput strictly increases. (iii) Generating T tokens for one sequence, whose KV grows by kv bytes per generated token from c₀, takes at least (T*(w*N + kv*c₀) + kv*T*(T-1)/2)/β, by summing the per-step times over Finset.range T.
- **Constructs:** le_max_right, max_eq_right, div_le_div_iff₀ / div_lt_div_iff₀, Finset.sum_le_sum, Finset.sum_range_id_mul_two (cast to ℝ), Finset.sum_add_distrib
- **Notes:** The headline fact 'tokens/s ≤ HBM bandwidth / bytes read per token'. The equality case in (i) rules out a vacuous bound. (iii) makes it about the decode loop, not one inequality. Draft automation sweep fails on (i).

#### M320 · MoE decode reads the union of routed experts

`moe_decode_expert_union` · medium · 15-20 min

- **Spec:** A batch of b ≥ 1 tokens is routed by route : Fin b → Finset (Fin E), with each (route t).card = topK. The step reads shared + U*e bytes, where U = (Finset.univ.biUnion route).card. Prove topK ≤ U ≤ min (b*topK) E. Then over ℝ prove the bandwidth roofline bound for b tokens, tokens/s ≤ β*b/(shared + topK*e) (the active-parameter bound), and prove that when U = E it equals the dense bound β*b/(shared + E*e).
- **Constructs:** Finset.card_biUnion_le, Finset.card_le_univ + Fintype.card_fin, Finset.card_le_card with subset_biUnion_of_mem, le_min, Nat.cast_le into ℝ, div_le_div_of_nonneg_left
- **Notes:** The real MoE fact: per-step weight traffic is the union of the activated experts, between one token's top-k and all experts. The statement elaborates (re-probed); grind and aesop fail on the card bounds. Push the ℕ → ℝ casts carefully.

#### M321 · Tiled matmul: traffic, reuse and the best tile

`tiled_matmul_traffic` · medium · 15-20 min

- **Spec:** Let tile b I J := Ico (I*b) (I*b+b) ×ˢ Ico (J*b) (J*b+b), with b ∣ n and 0 < b. The output-stationary schedule visits each output tile (I,J); for each K < n/b it loads A-tile (I,K) and B-tile (K,J), then it stores C-tile (I,J). The frozen traffic n b is the sum of these tile cards. Prove three facts. (1) traffic n b * b = 2*n^3 + n^2*b. (2) Each A element (i,k) with i,k < n is loaded exactly n/b times: the triples (I,J,K) in range (n/b)³ with (i,k) ∈ tile b I K number exactly n/b. (3) Among divisors b of n with 3*b^2 ≤ M (three tiles fit in SRAM), the largest one minimizes traffic.
- **Constructs:** Finset.card_product, Nat.card_Ico, Finset.sum_const, Nat.mul_div_cancel_left, a filter-card characterization via I = i / b and K = k / b (bijection with J), Nat.div_le_div_left for monotonicity
- **Notes:** Tier check (re-confirmed): equation (1) alone falls to `obtain ⟨q, rfl⟩ := h; simp [traffic, tile, Finset.sum_const, Nat.mul_div_cancel_left _ hb]; ring`. That is why the reuse count (2) and the SRAM-optimal tile (3) are in the spec. The card explains that arithmetic intensity 2n³/traffic grows with b.

#### M322 · Write a SECDED(8,4) decoder

`secded_8_4_decoder` · medium · 15-20 min

- **Spec:** The spec freezes the extended Hamming(8,4) check matrix H8 (rows 0-2 Hamming, row 3 all ones), the encoder enc8 and a data extractor. The learner writes decode : (Fin 8 → ZMod 2) → Res, where Res = ok m | corrected m | detected. Prove three theorems. decode (enc8 m) = .ok m. For every single-bit error j, decode (enc8 m + Pi.single j 1) = .corrected m. For every i ≠ j, decode (enc8 m + Pi.single i 1 + Pi.single j 1) = .detected.
- **Constructs:** writing a def from the syndrome (H8 *ᵥ r), List.finRange / find? column lookup, an inductive result type with DecidableEq, decide over all messages and error patterns
- **Notes:** The work is designing the decoder. Syndrome 0 means ok. Overall parity 1 means a single error at the position whose column matches the syndrome. Parity 0 with a nonzero syndrome means a double error. Proofs are decide (the draft probed about 15 s at default heartbeats). Traps: a decoder that builds a Fin `by omega` blocks decide, and enc8's parity bit is m0+m1+m2. Together the three theorems pin down the decoder on every error of weight ≤ 2. Distinct from the general hard, where the decoder is frozen and r is general.

#### H185 · LRU is a stack algorithm: no Belady anomaly

`lru_stack_property` · hard · 45-75 min

- **Spec:** For the frozen operational LRU, prove lruMisses (k+1) [] σ ≤ lruMisses k [] σ for every σ and k. This is the opposite of FIFO, which has the anomaly shown in the easy warm-up.
- **Constructs:** List.take / erase lemmas (take_take, take_succ_cons, erase_cons_head, erase_cons_tail), a simulation invariant between two cache sizes, induction on σ generalizing both states, List.mem_of_mem_take
- **Milestones:**
  1. truncation commutes with a step: (lruStep (k+1) d x).take k = (x :: d.erase x).take k (List.take_take)
  2. key list lemma, no Nodup needed: (x :: (d.take k).erase x).take k = (x :: d.erase x).take k (induction on d generalizing k, cases y = x)
  3. inclusion invariant: lruStep k (d.take k) x = (lruStep (k+1) d x).take k, so the size-k LRU state is always the first k entries of the size-(k+1) state
  4. generalized statement: ∀ d, lruMisses (k+1) d σ ≤ lruMisses k (d.take k) σ, by induction on σ using x ∈ d.take k → x ∈ d
- **Notes:** The key lemma was checked exhaustively on small lists (#eval) and holds without Nodup, so the draft's Nodup milestone was dropped. Solution path: milestone 2 by induction (about 25 min), milestone 3 from 1-2, then a 10-line induction. About 1 h. The sweep (re-run) fails on the key lemma and the main theorem.

#### H186 · LRU keeps every page of a phase

`lru_marking_property` · hard · 45-75 min

- **Spec:** For the frozen operational LRU, prove two theorems. (1) Phase lemma: for any state p :: ℓ (p most recent, ℓ arbitrary) and any φ with (insert p φ.toFinset).card ≤ k, lruMisses k (p :: ℓ) φ ≤ (φ.toFinset.erase p).card. In a window with at most k distinct pages, LRU misses at most once per new page (LRU is a marking algorithm). (2) Corollary: if σ.toFinset.card ≤ k then lruMisses k [] σ = σ.toFinset.card, so only compulsory misses occur.
- **Constructs:** prefix decomposition invariant state = A ++ R with A.Nodup and A.toFinset = pages seen, List.take_append, List.erase_append_left / erase_append_right, Finset card arithmetic on sdiff/insert, a second invariant (state ⊆ seen pages) for the lower bound in (2)
- **Milestones:**
  1. take keeps a fitting prefix: A.length ≤ k → (A ++ R).take k = A ++ R.take (k - A.length)
  2. one LRU step preserves the decomposition: with A' = if x ∈ A then x :: A.erase x else x :: A, lruStep k (A ++ R) x = A' ++ R' for some R', provided A'.length ≤ k
  3. generalized phase bound: A.Nodup → (A.toFinset ∪ φ.toFinset).card ≤ k → lruMisses k (A ++ R) φ ≤ (φ.toFinset \ A.toFinset).card (induction on φ generalizing A R)
  4. lower bound from empty: every page in lruStep-reachable states from [] was requested before, so lruMisses k [] σ ≥ σ.toFinset.card
- **Notes:** New entry. The draft's LRU-competitive hard hid this lemma inside one milestone, but it is about an hour of work by itself. The phase lemma was checked exhaustively (#eval) for arbitrary ℓ, so Nodup of ℓ is not needed. (1) follows from milestone 3 with A = [p]. The corollary absorbs the draft's 'LRU compulsory misses' medium. Solution path: milestones 1-2 by list rewriting (about 20 min), milestone 3 by induction (about 25 min), milestone 4 (about 15 min). Distinct from the stack-property hard, which compares two cache sizes rather than tracking one cache's prefix.

#### H187 · Belady's farthest-in-future is optimal

`belady_opt_is_optimal` · hard · 1.5-2 h

- **Spec:** Use the shared Run relation, nextUse σ p := σ.idxOf p, and FFRun, which is Run except that the evict step additionally requires the victim v to maximize nextUse over C on the remaining sequence (the tail). Prove that for C.card = k, FFRun k C σ c → Run k C σ c' → c ≤ c'. Also prove 0 < k → C.card = k → ∃ c, FFRun k C σ c, so the optimality claim is not vacuous.
- **Constructs:** rule induction on Run/FFRun, simulation (coupling) of two runs that differ in one page, Finset.exists_max_image, List.idxOf_cons_ne, insert/erase algebra on Finsets
- **Milestones:**
  1. full states stay full: from C.card = k, every successor state has card k, so `load` never fires
  2. swap lemma: a ∉ X, b ∉ X, (insert b X).card = k → Run k (insert b X) σ c → ∃ c' ≤ c + 1, Run k (insert a X) σ c'
  3. exchange lemma: if also nextUse σ a ≤ nextUse σ b (a needed sooner), then ∃ c' ≤ c, Run k (insert a X) σ c'
  4. FF optimality by induction on σ generalizing C, c, c': at a miss where FF evicts w and the other run evicts v ≠ w, put R = insert x ((C.erase w).erase v); FF's state is insert v R, the other's is insert w R; apply the exchange lemma, then the IH
- **Notes:** Restricting to a full start state removes the load case from all couplings; say so on the card. Solution path: swap lemma by induction on σ generalizing X and c, with four cases. If x ∈ X, both hit. If x = b, evict a and the states sync. If x = a, the b side pays, then the swap continues with a new X. For any other x, mirror the eviction, or sync if the b side evicts b. Exchange lemma by the same induction, using the swap lemma when x = a; x = b is impossible because of nextUse. Then the main induction. Upper end of hard: the authoring agent must time the reference solution, and if it exceeds 2 h for a learner, move the swap lemma into the statement's preamble as a proved given lemma. Demand-paging WLOG is not proved (modeling rule).

#### H188 · Sleator-Tarjan: LRU is k-competitive

`lru_is_k_competitive` · hard · 1.5-2 h

- **Spec:** For the frozen operational LRU and the shared Run relation, prove that for every σ and every Run k ∅ σ c, lruMisses k [] σ ≤ k * c. From an empty cache, LRU with k pages misses at most k times as often as any algorithm, including the offline optimum.
- **Constructs:** phase decomposition (maximal prefixes with ≤ k distinct pages), splitting a Run at an append, splitting lruMisses at an append, strong induction on length, reuse of the LRU phase lemma and the window lemma
- **Milestones:**
  1. LRU phase lemma (reuse from the LRU-marking hard): (insert p φ.toFinset).card ≤ k → lruMisses k (p :: ℓ) φ ≤ (φ.toFinset.erase p).card, plus lruMisses k ℓ (φ ++ ρ) = lruMisses k ℓ φ + lruMisses k (φ.foldl (lruStep k) ℓ) ρ
  2. window lemma (reuse from the window medium): Run k D w r → p ∈ D → D.card ≤ k → k ≤ (w.toFinset.erase p).card → 1 ≤ r
  3. Run splits at an append: Run k C (σ₁ ++ σ₂) r → ∃ D r₁ r₂, Run k C σ₁ r₁ ∧ Run k D σ₂ r₂ ∧ r = r₁ + r₂ ∧ D.card ≤ k ∧ (σ₁ ≠ [] → σ₁.getLast _ ∈ D)  (given C.card ≤ k)
  4. maximal phase exists: ∀ p τ, ∃ φ ρ, τ = φ ++ ρ ∧ (insert p φ.toFinset).card ≤ k ∧ (ρ = [] ∨ k + 1 ≤ (insert p (φ ++ ρ.take 1).toFinset).card)
  5. main invariant by strong induction on τ: if p ∈ D, D.card ≤ k, and ℓ is an LRU state with head p, then Run k D τ r → lruMisses k ℓ τ ≤ k * r + (k - 1)
- **Notes:** Following the precedent of H081, this hard reuses the proofs of the marking hard and the window medium (the card says so and lists them as Assumed); without that reuse it would exceed 2 h. Solution path: at top level σ = p :: τ, OPT misses p from ∅ (c = r + 1) and LRU pays 1 + (k r + k - 1) = k c. In the invariant step, split τ at the maximal phase. The window φ ++ [p'] has k distinct pages other than p, so OPT pays ≥ 1 there, while LRU pays ≤ (k-1) + 1. Then recurse with head p'. k = 0 is vacuous. Checked on small cases: LRU ≤ k·FF for k ≤ 3, |σ| ≤ 7 (#eval). The ratio is tight (the LRU loop medium). If authoring still runs over 2 h, put Run splitting into the preamble as a proved given lemma.

#### H189 · No deterministic paging policy beats ratio k (k = 2)

`deterministic_paging_lower_bound_k2` · hard · 45-75 min

- **Spec:** Fixed instance: pages Fin 3, cache size 2, start cache {0, 1}. For every deterministic online Policy P (victim chosen from history, cache and request; victim ∈ C) and every n, prove there is σ with three properties. σ.length = n. onlineMisses 2 P [] {0,1} σ = n: the online policy misses every request. ∃ c, Run 2 {0,1} σ c ∧ 2 * c ≤ n + 1: an offline run misses at most about half as often.
- **Constructs:** adversary construction by recursion on fuel that simulates P (always request the unique page of Fin 3 outside the online cache), the Policy structure, existential Run construction by two-step strong induction, Fin 3 / Finset case analysis
- **Milestones:**
  1. the online cache keeps card 2, and the adversary's request (the page not in it) always misses
  2. the adversarial sequence never repeats a page twice in a row (the page just loaded is in the online cache)
  3. offline: for any C : Finset (Fin 3) with C.card = 2 and any σ with no immediate repeats, ∃ c, Run 2 C σ c ∧ 2 * c ≤ σ.length + 1 (on a miss for x, keep the page requested next, which must be in C since it differs from x; evict the other; the next request then hits)
- **Notes:** Statement re-elaborated (r3.lean); grind/aesop fail. Solution path: define the adversary as a function of (history, online cache, fuel), prove milestones 1-2 by induction, then milestone 3 by strong induction (a miss followed by a guaranteed hit). A general-k version needs a full FF analysis on k+1 pages and partly duplicates the Belady hard, so it is deliberately out of the spec (mentioned on the card). This is the matching lower bound to the LRU-competitive hard.

#### H190 · Cache-oblivious transpose needs only compulsory misses

`cache_oblivious_transpose` · hard · 1.5-2 h

- **Spec:** The frozen recursive transpose of an n×n matrix, n = 2^k, reads A (row-major at 0) and writes Aᵀ (row-major at n*n). Its trace: `trace n 0 r c = [r*n + c, n*n + c*n + r]`, and level j+1 concatenates the four level-j quadrant traces. The trace never mentions B or M. For line size B = 2^β with β ≤ k and the tall-cache assumption 2 * 2^β ≤ M (in lines), prove ∃ c, Run M ∅ ((trace (2^k) k 0 0).map (· / 2^β)) c ∧ c * 2^β ≤ 2 * 4^k. The ideal cache incurs at most 2n²/B misses, which equals the number of distinct lines, so every miss is compulsory.
- **Constructs:** induction on the block level, List.flatten of block traces, block-local ideal-cache run construction (evict a line not used in the current block), Finset.image / card_biUnion_le line counting for aligned rows, the shared Run relation
- **Milestones:**
  1. block-local ideal-cache run: for any list of blocks bs with each b.toFinset.card ≤ M and any start C with C.card ≤ M, ∃ c, Run M C bs.flatten c ∧ c ≤ (bs.map (fun b => b.toFinset.card)).sum (on a miss with a full cache, some cached line is outside the current block, by a card argument)
  2. the level-k trace is the flatten of the 4^(k-β) level-β block traces trace n β r c with 2^β ∣ r and 2^β ∣ c (induction on k - β)
  3. an aligned B×B block touches at most 2 * 2^β lines: with B ∣ n and B ∣ c, each of its B rows in A, and each in Aᵀ, lies in a single line
  4. arithmetic: 4^(k-β) * (2 * 2^β) * 2^β = 2 * 4^k
- **Notes:** Reshaped from the draft. The draft's hypothesis '∃ j, β ≤ j ≤ k, 2*4^j ≤ M*2^β' always lets the learner pick j = β, so it is replaced by the standard tall-cache assumption M ≥ 2B, with B×B blocks. This simplifies the alignment arithmetic (one line per block row). It stays in the ideal-cache model (an optimal offline run exists), so no LRU reasoning is needed; disjointness of lines across blocks is not needed either. Probe: `((trace 4 2 0 0).map (· / 2)).toFinset.card = 16 = 2·16/2` by decide. Solution path: milestone 1 by induction on blocks (with an inner induction like the cold-start medium's counting, about 45 min), milestone 2 by induction (about 20 min), milestone 3 via image card bounds (about 20 min). The matching lower bound follows from the cold-start medium plus an exact distinct-line count; it goes on the card, not in the spec.

#### H191 · Extended Hamming codes are SECDED (and (72,64) is one)

`extended_hamming_secded` · hard · 60-90 min

- **Spec:** The extended Hamming code of length 2^r has words c : Fin (2^r) → ZMod 2. Its syndrome is syn r c i := ∑ j, if (j:ℕ).testBit i then c j else 0, its parity is par r c := ∑ j, c j, and IsCode r c := syn r c = 0 ∧ par r c = 0. The frozen decoder returns .corrected j if par = 1 and find? over List.finRange (2^r) returns j, a position whose bits match the syndrome. It returns .detected if par = 1 and nothing is found. If par = 0, it returns .ok when syn = 0 and .detected otherwise. Prove that for every codeword c: decode c = .ok; decode (c + Pi.single j 1) = .corrected j for every j; and decode (c + Pi.single i 1 + Pi.single j 1) = .detected for i ≠ j. Optional final theorem: the same facts at r = 7 for words supported on positions < 72, the (72,64) shortening.
- **Constructs:** Nat.testBit, Nat.eq_of_testBit_eq + Nat.testBit_lt_two_pow (positions are determined by their low r bits), linearity of syn/par (Finset.sum_add_distrib, ite_add), Finset.sum_ite_eq' / Pi.single, List.find?_eq_some_iff_getElem / List.find?_eq_none
- **Milestones:**
  1. linearity: syn r (c + e) = syn r c + syn r e and par r (c + e) = par r c + par r e
  2. single-error syndrome: syn r (Pi.single j 1) i = if (j:ℕ).testBit i then 1 else 0, and par r (Pi.single j 1) = 1
  3. positions are determined by their bits: for i j : Fin (2^r), (∀ t : Fin r, (i:ℕ).testBit t = (j:ℕ).testBit t) → i = j (bits ≥ r vanish by Nat.testBit_lt_two_pow after 2^r ≤ 2^t)
  4. find? characterization: the search returns some j exactly when j's bits equal the syndrome (uniqueness from milestone 3)
- **Notes:** Re-probed: the spec elaborates and the r = 3 instance passes by decide; general r is not decidable, and grind/simp_all/aesop fail. The decode c = .ok clause was added so the codeword case is pinned too. Position 0 (overall parity) has syndrome 0, so a single error there is .corrected 0. The double-error case needs 1 + 1 = 0 in ZMod 2 and some bit t < r where i and j differ. Distinct from the SECDED(8,4) medium, where the learner designs a concrete decoder and proves it by decide.

**Features checked at the pin:**

| Feature | OK | Evidence |
|---|---|---|
| Shared Run relation elaborates; warm-up run built by constructors (re-verified) | yes | r1.lean: `example : Run 2 (∅ : Finset ℕ) [1, 2, 1, 3, 1] 3 := .load (by decide) (by decide) <\| .load (by decide) (by decide) <\| .hit (by decide) <\| .evict (v := 2) (by decide) (by decide) (by decide) <\| .hit (by decide) <\| .nil _` compiles under `variable {α : Type} [DecidableEq α]` |
| decide on FIFO/LRU simulators (re-verified) | yes | r2.lean: `fifoMisses 3 [] σ0 = 9 ∧ fifoMisses 4 [] σ0 = 10 := by decide` and `lruMisses 3 [] σ0 = 10 ∧ lruMisses 4 [] σ0 = 8 := by decide`, with σ0 = [1,2,3,4,1,2,5,1,2,3,4,5] and fifoStep `if x ∈ q then q else if q.length < k then q ++ [x] else q.tail ++ [x]` |
| Hamming(7,4) over ZMod 2 with !![..], *ᵥ and decide (re-verified) | yes | r2.lean with `open Matrix`: H = !![1,0,1,0,1,0,1; 0,1,1,0,0,1,1; 0,0,0,1,1,1,1], enc m = ![m0+m1+m3, m0+m2+m3, m0, m1+m2+m3, m1, m2, m3]; `∀ m, H *ᵥ enc m = 0 := by decide` and `∀ j : Fin 7, H *ᵥ Pi.single j 1 = fun i => H i j := by decide` pass |
| General extended Hamming spec (syn/par/IsCode/Res/decode) elaborates; r = 3 by decide (re-verified) | yes | r3.lean: decode r y := if par r y = 1 then match (List.finRange (2^r)).find? (fun (j : Fin (2^r)) => decide (∀ i : Fin r, ((j:ℕ).testBit i ↔ syn r y i = 1))) with \| some j => .corrected j \| none => .detected else if syn r y = 0 then .ok else .detected; `Res (n) \| ok \| corrected (j : Fin n) \| detected deriving DecidableEq`; `∀ j : Fin 8, decode 3 (Pi.single j 1) = .corrected j` and the double-error statement pass by decide; grind/simp_all/aesop fail on the general SEC theorem |
| SECDED(8,4) decoder by decide at default heartbeats | yes | Draft probe (not re-run): a find?-based decoder passes all 1024 single/double error cases in about 15 s. Trap: a decoder that builds a Fin `by omega` gets stuck in Eq.rec; the parity bit of enc8 is m0+m1+m2 |
| Nat bit API for general Hamming (re-verified) | yes | #check: Nat.testBit_lt_two_pow : x < 2 ^ i → x.testBit i = false (so bits t ≥ r of j < 2^r need 2^r ≤ 2^t first); Nat.eq_of_testBit_eq : (∀ i, x.testBit i = y.testBit i) → x = y; List.find?_eq_some_iff_getElem; List.find?_eq_none : find? p l = none ↔ ∀ x ∈ l, ¬p x = true |
| LRU list lemmas (re-verified, with exact statements) | yes | #check: List.take_take : take i (take j l) = take (min i j) l; List.take_append : take i (l₁ ++ l₂) = take i l₁ ++ take (i - l₁.length) l₂; List.take_append_of_le_length; List.erase_append_left (a ∈ l₁); List.erase_append_right (a ∉ l₁); List.erase_cons_tail; List.mem_of_mem_take; List.replicate_succ; List.flatten_cons; List.toFinset_card_of_nodup. List.take_append_eq_append_take does NOT exist (Unknown constant). From the draft: List.mem_take and List.erase_of_notMem do NOT exist |
| LRU lemma truth checked exhaustively before freezing | yes | r2.lean #eval over all lists on {0..3} (lengths up to 5): key lemma `(x :: (d.take k).erase x).take k = (x :: d.erase x).take k` has no counterexample WITHOUT Nodup; phase lemma `(insert p φ.toFinset).card ≤ k → lruMisses k (p :: ℓ) φ ≤ (φ.toFinset.erase p).card` has no counterexample for arbitrary ℓ; `lruMisses k [] σ ≤ k * FF(σ)` holds for k ≤ 3 and \|σ\| ≤ 7 |
| LRU loop thrash and OPT periodic state (fixed instance k = 3) | yes | r4.lean: `lruMisses 3 [] (cyc 5) = 20 := by decide` and `lruMisses 3 [3,2,1] [0,1,2,3] = 4` by decide, with cyc n = (List.replicate n [0,1,2,3]).flatten. The general-n theorem is not closed by grind/simp_all/aesop/`induction n <;> simp_all`. r5.lean: an FF simulation gives OPT(cyc (3m)) = 4m+2 (6, 10, 14), and the FF cache is {1,2,3} after cycles 3 and 6 (period 3 cycles, 4 misses) |
| Finset API for cache states and counting | yes | #check (re-verified subset): Finset.card_sdiff : (t \ s).card = t.card - (s ∩ t).card (new form, not s ⊆ t → ...); Finset.insert_erase; Finset.card_insert_of_notMem; Finset.exists_mem_notMem_of_card_lt_card; Finset.card_biUnion_le : (s.biUnion t).card ≤ ∑ a ∈ s, (t a).card; Finset.card_le_univ; Fintype.card_fin; Finset.exists_min_image. The draft's list (card_erase_of_mem, card_le_card, card_image_le, card_product, sum_const, Nat.card_Ico/Icc) was #checked OK by the draft |
| nextUse via List.idxOf | yes | #check List.idxOf_cons_ne : b ≠ a → List.idxOf a (b :: l) = (List.idxOf a l).succ (needs LawfulBEq; it holds for DecidableEq). Draft: idxOf_cons_eq, idxOf_lt_length_iff, idxOf_eq_length_iff OK |
| Nat division/mod lemmas for address mapping (re-verified forms) | yes | #check Nat.add_mul_div_right : 0 < z → (x + y * z) / z = x / z + y (so the stride must be written a + S * B); Nat.add_mul_mod_self_right : (x + y * z) % z = x % z; Nat.div_le_div_left : c ≤ b → 0 < c → a / b ≤ a / c (traffic monotone in tile size) |
| Real lemmas for roofline/decode (re-verified subset) | yes | #check div_le_iff₀ : 0 < c → (b / c ≤ a ↔ b ≤ a * c); max_div_div_right : 0 ≤ c → max (a / c) (b / c) = max a b / c; Finset.sum_range_id_mul_two : (∑ i ∈ range n, i) * 2 = n * (n - 1) (ℕ; cast before use over ℝ). Draft: min_eq_left/right, le_min_iff, max_le, le_max_right, add_div, sub_div, div_le_div_iff₀, div_lt_div_iff₀ OK; div_add_div_same does NOT exist |
| Policy / onlineMisses / det lower bound, transpose trace and tall-cache statement, tiling and MoE statements elaborate | yes | r3.lean: `structure Policy`, `onlineMisses` (history, cache, sequence), `det_lower_bound_k2 (P : Policy (Fin 3)) (n) : ∃ σ, σ.length = n ∧ onlineMisses 2 P [] {0,1} σ = n ∧ ∃ c, Run 2 {0,1} σ c ∧ 2 * c ≤ n + 1` elaborates; `trace n : ℕ → ℕ → ℕ → List ℕ` (quadrant recursion), `(trace 4 2 0 0).length = 32` and `((trace 4 2 0 0).map (· / 2)).toFinset.card = 16` by decide (only compulsory misses are possible); the reuse-count filter statement and moe_union elaborate; grind/aesop fail on all of them |
| Tier-honesty sweep (re-run on 12 statements) | yes | r1.lean, `first \| simp_all;done \| grind \| aesop \| omega \| decide \| linarith \| nlinarith \| positivity \| norm_num` fails on: LRU key lemma, stack property, phase lemma, window lemma, owner uniqueness, consistent-hash join, owner existence, roofline ridge, kernel fusion, scan image = Icc, cold start, compulsory-only. EXCEPTION (confirmed): the tiled-matmul traffic equation closes by `obtain ⟨q, rfl⟩ := h; simp [traffic, tile, Finset.sum_const, Nat.mul_div_cancel_left _ hb]; ring`, so M-tiling must keep the reuse and optimal-tile theorems. exact?/try? were not run: the authoring agent must run them per problem |

**Open questions for the topic pilot:**

- Belady and LRU-competitive are at the 2 h upper bound. Fallbacks are recorded in their notes: give the swap lemma, or Run splitting, as a proved preamble lemma. Is a proved given lemma outside the spec acceptable under §5, or should the problem instead be split into a separate medium?
- The LRU-competitive hard explicitly reuses the proofs of the LRU-marking hard and the window medium, following the H081 precedent. Its time estimate assumes that reuse. Is that acceptable for a hard, or must every hard be timed standalone?
- The deterministic lower bound is the fixed instance k = 2. Is a general-k version wanted as an extra hard? It needs an FF analysis on k+1 pages and partly duplicates Belady.
- Demand-paging WLOG (any run → a demand run with no more misses) is a stated modeling assumption. Should it become its own medium or hard?
- ID allocation: DESIGN.md §11 lists topics 01-10 only. The orchestrator must assign topic 21's IDs (4 easy, 11 medium, 7 hard here), add the §11 table row (Libraries: Mathlib), and decide where the 4 easy warm-ups go in the E-range.

<details><summary>Reviewer's changes to the draft</summary>

- Replaced the draft medium 'LRU: when the working set fits, only compulsory misses' with a new medium, 'LRU thrashes on a loop one page too big' (k = 3, 4-page cycle: LRU misses 4n, while an offline Run pays ≤ 4m+2 on 3m passes). It shows the ratio k is tight, teaches the Run composition and block lemma, and is backed by an FF simulation and a periodic state {1,2,3}. The compulsory-only fact is now the corollary of the new marking hard.
- Added the hard 'LRU keeps every page of a phase' (marking property, with the compulsory-only corollary). The draft's LRU-competitive hard hid this hour-long lemma inside one milestone. I checked the phase lemma exhaustively and found that ℓ need not be Nodup.
- LRU-competitive hard: its milestones now reuse the marking-hard and window-medium proofs (H081 precedent), with an lruMisses append split added to milestone 1. Without the reuse the stated 1.5-2 h was not honest.
- LRU stack property: dropped the Nodup milestone (an exhaustive #eval shows the key lemma holds without Nodup), added the take_take truncation milestone, and restated the generalized induction. Solution path unchanged.
- Cache-oblivious transpose: replaced the '∃ j with 2·4^j ≤ M·2^β' hypothesis (the learner could always take j = β) with the standard tall-cache assumption 2·2^β ≤ M, using B×B blocks. This simplifies the alignment milestone to one line per block row. Retitled: the bound equals the distinct-line count, so every miss is compulsory.
- Extended Hamming hard: added the codeword clause decode c = .ok and spelled out the decoder's par = 1 / not-found branch. The bit-uniqueness milestone now notes the 2^r ≤ 2^t step that Nat.testBit_lt_two_pow needs.
- Consistent hashing: added owner existence for nonempty N (Finset.exists_min_image) so the relation-based uniqueness and join theorems are not vacuous.
- Decode medium: part (i) now also asks for equality below the ridge (2Nbβ ≤ P(wN + b·kv)), which rules out a vacuous ≤ proof and states what 'bandwidth-bound' means.
- Window medium: noted the k ≥ 1 step and the erase-card argument. Cold-start medium: wrote down the exact subset fact for the evict case.
- Direct-mapped medium: the stride must be written a + S * B to match Nat.add_mul_div_right's (x + y * z) / z form.
- features_checked: re-ran the Run warm-up term, FIFO/LRU decide, Hamming(7,4) decide, general-Hamming decode elaboration with the r = 3 decide, the Policy, transpose, tiling and MoE statements, and the 12-statement automation sweep (all fail; the tiling traffic equation alone still closes by simp+ring, as claimed). Recorded exact forms that differ from what a learner might expect: Finset.card_sdiff is the new `t.card - (s ∩ t).card` form; List.take_append exists but List.take_append_eq_append_take does not. Added Nat.div_le_div_left, List.replicate_succ/flatten_cons and the exhaustive truth checks.
- Totals: 4 easy, 11 medium, 7 hard, with no duplicates against lean/INDEX.md (no paging, cache, roofline, consistent-hashing or classical ECC problems exist; M148 is a quantum bit-flip code, which is a different domain).

</details>
