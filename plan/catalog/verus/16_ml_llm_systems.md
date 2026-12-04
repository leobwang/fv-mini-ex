# Verus 16 · ML/LLM systems

Catalog section for `verus/medium|hard/16_ml_llm_systems/` (warm-ups in `verus/easy/`). Part of `plan/BUILD_SPEC.md`; index and change log in [`../verus.md`](../verus.md). Source: catalog run, reviewed.

## Topic conventions

**Topic conventions** (from the pilot: E126, E127, E128, M191. The learner solved M191 in 1 verifier run with no hints and took about 10-15 min. None of its checkpoints were tested, so they are measured only on the solution.)

- **Model shape:** there is no state machine yet, and no channel, crash or leakage model. Every problem is single-threaded, every theorem is a safety or functional postcondition, and the GOAL says so in a `Model:` line, for example "one sequence's block table (one row of vLLM's block_tables), one thread". Later state-bearing problems (pool, block manager, scheduler) use an explicit `spec fn well_formed(&self)` in requires/ensures, never `#[verifier::type_invariant]`. Ownership is a `Ghost<Map<nat, …>>` or `Ghost<Set<nat>>`, sharing is a holder `Set` per block, and a target model is a `Ghost<spec_fn(Seq<u32>) -> u32>` (catalog Modeling rules).
- **Frozen spec fns. Copy them verbatim, as private `spec fn` inside the user's BEGIN SPEC:**
  - `spec fn blocks(len: int) -> int { (len + 15) / 16 }` (E126). It is shared by every KV and scheduler problem. Its exec form is `let q = len / 16; if len % 16 == 0 { q } else { q + 1 }`.
  - `spec fn attends(q: int, k: int, w: int) -> bool { k <= q && q - k < w }` (E127). It is reused by the rolling cache. Its exec form is `k <= q && q - k < w`, with the guard on the left.
  - `spec fn slot(table: Seq<u32>, bs: int, p: int) -> int { table[p / bs] * bs + p % bs }` (M191).
  - The acceptance rule is E128's three ensures, `k <= draft.len()`, the agreeing-prefix forall, and `k == draft.len() || draft[k as int] != target[k as int]`. Speculative-decoding problems restate it in that form.
- **Geometry:** use the literal B = 16 everywhere except M191, which takes a runtime `bs` with `1 <= bs <= 1024` and `num_blocks <= 65536`. An exec product is bounded by a literal (`0x400_0000` = 65536*1024). Physical block ids are `u32`, results are widened to `u64` and indices are cast with `as usize`.
- **Layout:**
  - Header line: `// ID | Title | time | constructs`. The time equals the catalog's Time column.
  - Then the GOAL, which names the real system (vLLM, Mistral, Leviathan greedy case), then the standard GUIDE block.
  - Imports go outside `verus!`: `use vstd::prelude::*;` plus one explicit line per lemma, e.g. `use vstd::arithmetic::div_mod::lemma_fundamental_div_mod;`.
  - Put one `/* SKELETON · <fn>` directly above each item's `// BEGIN SPEC`. HINTS H1–H3 go after `} // verus!`, and H3 is a near-solution.
  - Stubs: `0 // TODO`, `false // TODO`, or an empty body `{}` for a proof fn. Solutions carry one `// WHY:` comment per subtle line.
  - Paths: easy problems go in `verus/easy/E1xx_slug/`, mediums and hards in `verus/medium|hard/16_ml_llm_systems/<ID>_slug/`. The ANNOTATION_EFFECTS link is `../../` from easy folders and `../../../` from medium folders.
- **Cheatsheet order:** Assumed/New here, then a **Domain words** paragraph (KV cache, slot, block table, draft/target), then How to read, Reading the verifier output, one Part per fn, Traps, and `## Cheatsheet`.
- **SKELETON phrasing:**
  - Numbered steps, each ending with a right-aligned entry tag (`R1`, `R2, W1`).
  - Then a `Checkpoints.` paragraph in the forms `Without step k: "<exact message>" on <code>` and `With <wrong form>: …`, adding the `✘ …` tree line where it helps.
  - Strings used so far: "possible arithmetic underflow/overflow", "postcondition not satisfied", "precondition not satisfied", "requires not satisfied", "invariant not satisfied at end of loop body".
- **Calibration:**
  - M191's SKELETON plus the cheatsheet table was transcription: the learner took 1 run and called the W1/W2 examples "explicit enough to copy almost directly".
  - In later mediums, give each assert's role, its entry and which facts go in its `requires`, and leave at least one formula (an invariant or the asserted inequality) for the learner to work out.
  - The coordinator should confirm the checkpoints with `tools/guide_sync.py` and a problem.rs edit, because the learner did not test them.
- **Guide placeholders:** never the exercise's nouns (block, table, slot, sequence, draft, target, token, logit).
  - So far: `round8` on `u32` in groups of 8 (E126); cache-entry staleness `stale(now, t, ttl)` using `||` (E127); a stop token and vocab cap `cap` on one `&Vec<u32>` (E128, which drifts close to the domain, so avoid "token" from now on); a row-major `grid` with `h` rows and width `w` and cells `(r, c)` (M191).
  - Pick new non-ML objects for later guides (shelves, seats, parking bays, timetables, inventories) and say in "Part W: … objects that are not the exercise's (…)" what stands in for what.
- **Measured facts. Cite these, don't re-probe:**
  - `/` and `%` by a literal give `x == k*(x/k) + x%k` automatically. By a variable `d` the verifier knows only `0 <= x % d < d` and `x / d <= x`, and the link needs `lemma_fundamental_div_mod(x, d)`, called once per number.
  - `assert(F) by (nonlinear_arith) requires A;` sees only `A`: not the fn requires, earlier asserts or the branch condition. A branch-only fact such as `table[b1] != table[b2]` goes in `A`.
  - Exec `u32` variables (`blk`, `off`) and Seq entries (`table[b1]`) may appear inside the `nonlinear_arith` `F`/`A` beside `int` terms, as opaque in-range numbers. The M191 learner wondered about this, so say it in every cheatsheet entry that uses `nonlinear_arith`.
  - An exec product of two variables needs a nonlinear assert bounding it by a literal. A bound by another product leaves the overflow open. The chain `x*y + c < n*m <= LIT` works, and so does bounding `x*y + c` by `LIT` directly. Write "a chain ending in a literal" and give both forms: the M191 learner found "AND by a literal" ambiguous.
  - `s.no_duplicates()` gives `s[i] != s[j]` with no call, but only once both indices are known to be in range. Prove the index bounds first.
  - Every overflow goal on `usize` is checked at both 32 and 64 bits, and the tree shows two branches.
  - A failed overflow check is assumed afterwards, so it hides later postcondition errors.
  - `&&` and `||` guard their right side: the bounds test goes first. Loop isolation drops the fn requires even in the guard, so restate `draft.len() <= target.len()`.
  - A negated guard gives `>=`; the invariant `k <= len` turns it into `==`.
  - The widening alternative `((len as u128 + 15) / 16) as u64` also verifies.
- **Fix to carry (coordinator):** the HOW TO USE blocks in E126–E128 and M191's guide.rs lack topic 15's line "To try a SKELETON checkpoint, edit problem.rs in place and restore it", because `tools/check-file` refuses scratch copies. Add it there and in every later guide of this topic.


**Scope:** Verus 16 teaches verified pieces of an LLM serving and inference stack. Each piece is a small, single-threaded engine component. It covers KV-cache memory: slot addressing, the block pool, the rolling window cache, the block manager, fork with copy-on-write, and prefix caching. It also covers scheduling (token and block budgets, FCFS admission, recompute preemption), byte-level BPE tokenization, symmetric int8 quantization in fixed point, decoding (top-k, top-p, grammar-constrained steps, greedy speculative decoding), packed variable-length attention metadata, and mixture-of-experts routing. Boundaries: KV offload to CPU or over RDMA belongs to topic 18. GPU kernel index coverage, masked loads and accumulator overflow belong to topic 19. A generic FIFO ring buffer is H04, generic sorts are topic 03, and concurrency is topic 08, so this topic models the engine core as one thread.

**Libraries and features:** vstd prelude (Vec, Seq, Set, Map, Multiset, Ghost<T>, spec_fn types); vstd::arithmetic::div_mod (lemma_fundamental_div_mod, lemma_mod_bound); vstd::seq_lib (free fn lemma_flatten_concat; methods Seq::lemma_flatten_push, Seq::lemma_flatten_one_element; broadcast group_to_multiset_ensures); Seq::to_set / Set::filter / Set::union; vstd::hash_map::HashMapWithView with broadcast use vstd::std_specs::hash::group_hash_axioms (prefix cache only); traits with abstract spec fns (expert interface); spec_fn ghost parameters (target model); by (nonlinear_arith); u64 wrapping_mul/wrapping_add specs (nested-mod form, as in E43); Vec::clone/truncate/remove/insert/extend_from_slice/append/pop/set, std::mem::swap, vec![x; n].

**Modeling rules** (every problem in this topic states these):

- Single-threaded engine core: the scheduler, the block manager and the tokenizer run on one thread, as in vLLM's engine loop. There is no concurrency. Every theorem is a safety property (an invariant, a 'never' statement or a functional postcondition), and none says that something eventually happens.
- KV-cache geometry, a fixed small instance unless the GOAL says otherwise: B = 16 tokens per block (the vLLM default), N = 16 physical blocks, S = 4 sequences, MAXB = 4 logical blocks per sequence (at most 64 tokens). A physical block id is a u32 < N. The block tables of all sequences are one flat Vec<u32> of S*MAXB entries in row-major order: entry s*MAXB + i is the physical block of logical block i of sequence s, the same layout as vLLM's block_tables tensor. Only the first blocks(len[s]) entries of row s are meaningful. Exception: kv_slot_address takes the block size as a runtime value, because a literal 16 makes its lemma trivial.
- blocks(len: int) -> int = (len + 15) / 16 is the frozen spec fn shared by every KV problem. Exec code computes it without overflow (warm-up blocks_needed).
- Ownership and sharing are ghost state. Exclusive ownership is a Ghost<Map<nat, ...>> from block id to its owner, or a Ghost<Set<nat>> of the blocks in use. Sharing uses a holder set per block (block -> Set of sequence ids); the reference count is that set's len(). A block is writable by sequence s only if its holder set is exactly set![s]. Set::new returns Option<Set> at this version (finite sets only), so specs say 'the set of q with P' as forall-membership (holders[b].contains(q) <==> P(q)) or as a filter of a known set, never as a Set::new comprehension.
- The vocabulary is byte-level: token ids 0..255 decode to the single byte [id]. The vocab is a Vec<Vec<u8>> viewed as Seq<Seq<u8>>. decode(vocab, ids) = ids.map_values(|t| vocab[t]).flatten() is frozen. BPE merge rule r = (a_r, b_r) creates token 256 + r with vocab[256+r] = vocab[a_r] + vocab[b_r]. The encoding policy is frozen: apply the merges in rank order, each as one left-to-right non-overlapping pass (Sennrich order). It is not GPT-2's iterative min-rank loop, and the card says so.
- No floats anywhere. Logits are i32. Probabilities are u32 integer weights, and a threshold p is a fraction num/den compared by cross-multiplication.
- Quantization is symmetric int8: q in [-127, 127] (-128 is never produced), an integer scale s >= 1, and dequant(q) = q * s. Round-to-nearest, with ties going either way, is stated as 2*|x - q*s| <= s, never through a spec round function. Input magnitudes are bounded in the requires (|x| <= 2^24), so products fit in i64.
- Models are abstract. A target LLM is a ghost spec_fn(Seq<u32>) -> u32 (the greedy next token for a context) passed as Ghost<..>. An expert FFN is a trait with spec fn f(&self, ex, v) and an exec apply whose ensures say r == f(ex, v). `uninterp spec fn` is rejected under --no-cheating (re-probed).
- Each GOAL freezes a named subset of a real system: the vLLM block manager (allocate, append slot, free, fork, copy-on-write, automatic prefix caching; no CPU swap); vLLM FCFS scheduling with recompute preemption; the Mistral rolling buffer cache; FlashAttention varlen cu_seqlens; Switch Transformer top-1 routing with expert capacity (drop on overflow, residual passthrough); Outlines-style DFA token masks; greedy speculative decoding (Leviathan et al., greedy case only).
- Time is the scheduler step counter or the token position, both integers. There are no wall clocks.
- Struct invariants are an explicit `spec fn well_formed(&self)` in requires/ensures, not #[verifier::type_invariant]: a type invariant rejects calling Vec methods on fields through &mut (re-probed).
- Overflow bounds go in the requires: sequence lengths <= 2^16, weights <= 2^16, counts and Vec lengths <= 2^16, and the vocab size, expert count and capacity bounded, so every exec sum or product fits in u64 (or in i64 for signed values).

| ID | Title | Tier | Time | Was |
|---|---|---|---|---|
| E126 | KV blocks for a sequence | easy | 1-2 min |  |
| E127 | Sliding-window causal mask | easy | 1-2 min |  |
| E128 | Accepted draft prefix | easy | 2-3 min |  |
| M191 | Paged KV slot address | medium | 10-15 min |  |
| M192 | KV block pool | medium | 15-20 min |  |
| M193 | Rolling-buffer KV cache | medium | 10-15 min |  |
| M194 | Packed varlen position ids | medium | 15-20 min |  |
| M195 | FCFS admission under token and block budgets | medium | 10-15 min |  |
| M196 | One BPE merge pass | medium | 15-20 min |  |
| M197 | Symmetric int8 quantization | medium | 15-20 min |  |
| M198 | Top-k token selection | medium | 15-20 min |  |
| M199 | Nucleus (top-p) cutoff | medium | 10-15 min |  |
| M200 | Grammar-constrained greedy step | medium | 15-20 min |  |
| M201 | Greedy speculative decoding round | medium | 15-20 min |  |
| M202 | MoE expert capacity slots | medium | 15-20 min |  |
| M203 | Group-wise absmax int8 quantization | medium | 40-70 min |  |
| H107 | Paged KV-cache block manager | hard | 1-2 h |  |
| H108 | Fork and copy-on-write blocks | hard | 1-2 h |  |
| H109 | Prefix cache: never trust the hash | hard | 1.5-2 h |  |
| H110 | Continuous batching with preemption | hard | 1.5-2 h |  |
| H111 | BPE encode round trip | hard | 1-1.5 h |  |
| H112 | MoE dispatch and combine | hard | 1-1.5 h |  |

#### E126 · KV blocks for a sequence

`blocks_needed` · easy · 1-2 min

- **Spec:** Frozen spec fn blocks(len: int) -> int { (len + 15) / 16 } (B = 16 tokens per KV block). Implement fn blocks_needed(len: u64) -> (r: u64) ensures r == blocks(len as int), for every u64 len (no requires). This is the number of physical blocks a sequence of len tokens occupies.
- **Constructs:** overflow-safe ceiling division, / and % by a literal
- **Notes:** Trap: the obvious (len + 15) / 16 overflows near u64::MAX. The fix len / 16 + (if len % 16 == 0 { 0 } else { 1 }) verifies with no proof text (re-probed). The stub `0 // TODO` fails. The spec fn blocks is reused by every KV and scheduler problem in the topic.

#### E127 · Sliding-window causal mask

`sliding_window_mask` · easy · 1-2 min

- **Spec:** Frozen spec fn attends(q: int, k: int, w: int) -> bool { k <= q && q - k < w }: under causal attention with window w (Mistral sliding-window attention), query position q may attend key position k. Implement fn may_attend(q: usize, k: usize, w: usize) -> (r: bool) ensures r == attends(q as int, k as int, w as int).
- **Constructs:** usize subtraction underflow, && short-circuit guarding a subtraction
- **Notes:** The lesson is operand order: `q - k < w && k <= q` fails with an underflow error, while `k <= q && q - k < w` verifies with no proof (re-probed). The stub `false // TODO` fails. attends is reused by rolling_kv_cache.

#### E128 · Accepted draft prefix

`accepted_draft_prefix` · easy · 2-3 min

- **Spec:** fn accepted_len(draft: &Vec<u32>, target: &Vec<u32>) -> (k: usize) requires draft.len() <= target.len(); ensures k <= draft.len(), forall|i: int| 0 <= i < k ==> draft[i] == target[i], and (k == draft.len() || draft[k as int] != target[k as int]). This counts how many speculative draft tokens agree with the target model's tokens.
- **Constructs:** while loop whose two-part exit condition becomes a maximality postcondition
- **Notes:** The maximality clause rules out k = 0. It is close in shape to M02/M20, but as a domain warm-up it introduces the acceptance rule that speculative_greedy_accept builds on. One loop with a two-conjunct guard and one invariant.

#### M191 · Paged KV slot address

`kv_slot_address` · medium · 10-15 min

- **Spec:** Frozen spec fn slot(table: Seq<u32>, bs: int, p: int) -> int { table[p / bs] * bs + p % bs }. (1) fn slot_of(table: &Vec<u32>, bs: u32, num_blocks: u32, pos: u32) -> (r: u64) requires 1 <= bs <= 1024, num_blocks <= 65536, every table entry < num_blocks, pos < table.len() * bs; ensures r == slot(table@, bs as int, pos as int) and r < num_blocks * bs. (2) proof fn slots_distinct(table: Seq<u32>, bs: int, p1: int, p2: int) requires bs >= 1, table.no_duplicates(), 0 <= p1 < table.len() * bs, 0 <= p2 < table.len() * bs, p1 != p2; ensures slot(table, bs, p1) != slot(table, bs, p2): two tokens of one sequence never share a KV slot (vLLM slot_mapping).
- **Constructs:** vstd div_mod lemmas, by (nonlinear_arith) with requires, no_duplicates as injectivity, u32/u64/int index casts
- **Notes:** The block size is a runtime config value on purpose: with a literal 16 the injectivity lemma is nearly automatic, but with a variable bs it fails empty (draft probe slot_inj_var, re-run: fails). Proof path: lemma_fundamental_div_mod and lemma_mod_bound on both positions. The same block index means the same offset, which contradicts p1 != p2. Different block indices give different physical blocks (no_duplicates) and disjoint ranges (nonlinear_arith). The bound r < num_blocks*bs and the index bound p / bs < table.len() are also nonlinear. This is the topic's one deliberate exception to 'fixed instance first', and the card says why.

#### M192 · KV block pool

`kv_block_pool` · medium · 15-20 min

- **Spec:** struct BlockPool { free: Vec<u32>, n: u32, used: Ghost<Set<nat>> } with frozen spec fn well_formed: free@.no_duplicates(); every free id < n and not in used; every used id < n; every b < n is in used or in free@; free.len() + used.len() == n. Implement fn new(n: u32) -> (p) ensures wf, p.n == n, p.used@ == Set::empty(); fn alloc(&mut self) -> (r: Option<u32>) requires wf ensures wf, n unchanged, Some(b) ==> b < n && !old used.contains(b) && new used == old used.insert(b), None ==> new used == old used && forall b < n: old used.contains(b) (pool exhausted); fn release(&mut self, b: u32) requires wf, used.contains(b) ensures wf, new used == old used.remove(b).
- **Constructs:** Ghost<Set<nat>> field, explicit struct invariant with &mut self, Seq::no_duplicates, set cardinality
- **Notes:** The spec rules out leaking (None only when exhausted) and double allocation. Because release requires membership in used, a double free cannot be expressed. Set insert/remove cardinality is automatic (re-probed), so the count conjunct is cheap. no_duplicates after push needs !free@.contains(b), which comes from disjointness. new() needs a loop invariant over the pushed ids 0..i. Do not use #[verifier::type_invariant] (re-probed: Vec methods on fields are rejected). Models vLLM's free block queue (BlockAllocator).

#### M193 · Rolling-buffer KV cache

`rolling_kv_cache` · medium · 10-15 min

- **Spec:** struct RollingCache { slots: Vec<u32>, n: u64, seen: Ghost<Seq<u32>> } holds one token id per slot for sliding-window attention, with window W = slots.len() >= 1 (Mistral rolling buffer cache, slot = pos % W). Frozen well_formed: W >= 1, seen.len() == n, and forall p with 0 <= p < n and n - W <= p: slots[p % W] == seen[p]. Implement fn append(&mut self, tok: u32) requires wf, n < u64::MAX; ensures wf, W unchanged, n' == n + 1, seen' == seen.push(tok); and fn get(&self, p: u64) -> (r: u32) requires wf, n >= 1, attends(n - 1, p, W) (the newest query may attend p); ensures r == seen[p].
- **Constructs:** % indexing with a variable window, ghost history Seq, assert forall over the window, div_mod + nonlinear_arith distinctness lemma
- **Notes:** Not H04 (no FIFO). The spec is about absolute positions and the window. CORRECTED feasibility: get verifies with no help, but append's window invariant fails until the learner proves that distinct positions in the window map to distinct slots (p % W != q % W for 0 <= q < p, p - q < W). That fact does NOT verify empty (re-probed). It needs lemma_fundamental_div_mod on both values plus two nonlinear_arith steps (re-probed, r7_roll.rs). Then one assert forall with that helper closes append (r5d.rs pattern). Reuses attends from the warm-up.

#### M194 · Packed varlen position ids

`varlen_position_ids` · medium · 15-20 min

- **Spec:** S sequences are packed into one batch of T tokens with FlashAttention-style cu_seqlens: cu: Vec<u32> with cu.len() == S + 1 >= 2, cu[0] == 0, strictly increasing, cu[S] == T <= 2^20. Frozen spec fn in_seg(cu, k, i) = cu[k] <= i < cu[k+1]. (1) fn position_ids(cu: &Vec<u32>) -> (pos: Vec<u32>) ensures pos.len() == T and forall k < S, i with in_seg(cu, k, i): pos[i] == i - cu[k]. (2) proof fn mask_from_positions(cu: Seq<u32>, pos: Seq<u32>, k: int, i: int, j: int) requires cu well formed as above, pos satisfies (1), 0 <= k < S, in_seg(cu, k, i), 0 <= j < T; ensures (j <= i && i - j <= pos[i]) <==> (j <= i && exists|k2| 0 <= k2 < S && in_seg(cu, k2, i) && in_seg(cu, k2, j)). The block-diagonal causal mask is computable from position ids alone.
- **Constructs:** nested loop over segments, exists with explicit witness and trigger, uniqueness from strict monotonicity, nat subtraction
- **Notes:** RESHAPED: the lemma now takes i's segment index k as an argument, so the learner does not have to prove that every token lies in some segment (an induction unrelated to the lesson). The ==> direction picks k2 = k. The <== direction needs uniqueness: in_seg(cu, k2, i) and in_seg(cu, k, i) imply k2 == k, by a small helper with forall k1 < k2 ==> cu[k1+1] <= cu[k2] (strict monotonicity lifted from adjacent pairs, as in M06). Use in_seg as the trigger. (1) pins pos, so pos cannot be an arbitrary witness.

#### M195 · FCFS admission under token and block budgets

`admission_under_budgets` · medium · 10-15 min

- **Spec:** Waiting queue of prompt lengths lens: Vec<u32> (lens.len() <= 2^16, each <= 2^16), a per-step token budget: u32, and free_blocks: u32. Frozen sum(s) and sum_blocks(s) (adds blocks(len) per request), both recursive on drop_last. fn admit(lens: &Vec<u32>, budget: u32, free_blocks: u32) -> (k: usize) ensures k <= lens.len(), sum(lens[..k]) <= budget, sum_blocks(lens[..k]) <= free_blocks, and (k == lens.len() || sum(lens[..k+1]) > budget || sum_blocks(lens[..k+1]) > free_blocks). This admits the longest FCFS prefix that fits both budgets, with no skipping (head-of-line blocking).
- **Constructs:** two recursive sum specs over Seq, maximality postcondition, u64 accumulators with an overflow-bound lemma, reuse of blocks()
- **Notes:** Maximality rules out k = 0. There is no skipping on purpose, because vLLM FCFS stops at the first request that does not fit, and a learner who 'optimizes' by skipping violates the spec. The loop needs the =~= subrange step and a bound lemma like sum(s) <= 2^16 * s.len() (r6_topp.rs pattern, probed). The two-budget maximality and blocks() make it different from M15/M39.

#### M196 · One BPE merge pass

`bpe_merge_pass` · medium · 15-20 min

- **Spec:** Frozen spec fn apply_merge(ids: Seq<u32>, a: u32, b: u32, m: u32) -> Seq<u32> (decreases ids.len()): if ids.len() >= 2 and ids[0] == a and ids[1] == b, then seq![m] + apply_merge(ids.subrange(2, len)); else if ids.len() >= 1, then seq![ids[0]] + apply_merge(ids.subrange(1, len)); else empty. Frozen decode(vocab, ids) = ids.map_values(|t| vocab[t]).flatten(). (1) fn merge_pass(ids: &Vec<u32>, a: u32, b: u32, m: u32) -> (r: Vec<u32>) ensures r@ == apply_merge(ids@, a, b, m). (2) proof fn merge_preserves_decode(vocab: Seq<Seq<u8>>, ids: Seq<u32>, a, b, m) requires every id and a, b, m < vocab.len(), vocab[m] == vocab[a] + vocab[b]; ensures decode(vocab, apply_merge(ids, a, b, m)) == decode(vocab, ids).
- **Constructs:** recursive spec on subranges, loop invariant 'out + apply(rest) == apply(all)', vstd::seq_lib::lemma_flatten_concat, induction following the spec's recursion
- **Notes:** The functional spec (1) rules out returning ids unchanged, and (2) is the BPE text-preservation invariant. Loop invariant: apply_merge(ids@, ..) == r@ + apply_merge(ids@.subrange(i, n), ..), unfolded one step with =~= on subrange-of-subrange. Lemma (2): induction on ids.len() using lemma_flatten_concat(seq![x], rest) (a free fn, probed) and map_values of a concatenation (=~=). Put the map_values-of-concat fact in a helper.

#### M197 · Symmetric int8 quantization

`int8_quantize_round` · medium · 15-20 min

- **Spec:** fn quantize(x: &Vec<i32>, s: i32) -> (q: Vec<i8>) requires 1 <= s <= 2^15 and every |x[i]| <= 2^24; ensures q.len() == x.len() and for each i: -127 <= q[i] <= 127; if |x[i]| <= 127*s then 2*|x[i] - q[i]*s| <= s (round to nearest, ties either way); if x[i] > 127*s then q[i] == 127; if x[i] < -127*s then q[i] == -127 (saturation).
- **Constructs:** signed exec division truncates toward zero, rounding by an offset, lemma_fundamental_div_mod, nonlinear_arith, clamp before a narrowing cast
- **Notes:** Traps: exec / on a negative i32 truncates toward zero (E37), so round |x| and restore the sign. -128 must never appear. The saturation clauses rule out q = 0 and answers with a huge error. Per-element feasibility (draft probe p5_quant.rs at rlimit 5): a sign split, lemma_fundamental_div_mod, and three small nonlinear_arith asserts. Put the per-element work in a helper fn and keep the loop invariant pointwise.

#### M198 · Top-k token selection

`top_k_select` · medium · 15-20 min

- **Spec:** fn top_k(logits: &Vec<i32>, k: usize) -> (idx: Vec<usize>) requires 1 <= k <= logits.len(); ensures idx.len() == k, every idx[j] < logits.len(), idx@.no_duplicates(), logits[idx[j]] >= logits[idx[j+1]] for j + 1 < k (descending), and forall u < logits.len() with !idx@.contains(u), forall j < k: logits[idx[j]] >= logits[u].
- **Constructs:** Vec<bool> 'taken' mask, nested loops, separation invariant 'selected >= unselected', no_duplicates, Seq::contains
- **Notes:** The spec needs distinctness, separation and length together: without distinctness, returning the argmax k times would pass. The intended solution repeats a masked argmax k times (O(nk), as small-k samplers do). Invariants: taken[u] <==> idx@.contains(u), separation, and descending order. Unlike M03 (one max), this needs the separation invariant across rounds. Sorting the whole Vec also works but is heavier (topic 03). Ties are broken arbitrarily.

#### M199 · Nucleus (top-p) cutoff

`top_p_cutoff` · medium · 10-15 min

- **Spec:** Weights w: Vec<u32> sorted descending (the output order of top-k), 1 <= w.len() <= 2^16, each w[i] <= 2^16, total = sum(w@) > 0, and threshold p = num/den with 0 < num <= den <= 2^16. fn top_p(w: &Vec<u32>, num: u32, den: u32) -> (k: usize) ensures 1 <= k <= w.len(), den * sum(w[..k]) >= num * total, and den * sum(w[..k-1]) < num * total. This is the smallest prefix whose probability mass reaches p, computed without floats.
- **Constructs:** fixed-point threshold by cross-multiplication, minimality postcondition, nonlinear overflow bound on den * sum, two-pass loop (total, then scan)
- **Notes:** Together the two inequalities pin k uniquely, so neither k = n nor k = 1 passes in general. Existence of a k (the loop never runs off the end) uses num <= den, so den * total >= num * total. den * sum is nonlinear with a variable den, so bound it below 2^48 with nonlinear_arith. The sum loop pattern was probed (r6_topp.rs). The sorted requires gives the meaning but is not needed for the proof, and the card says so.

#### M200 · Grammar-constrained greedy step

`constrained_decode_step` · medium · 15-20 min

- **Spec:** A token DFA over Q states and V tokens (Outlines-style) is a flat table delta: Vec<u32> with delta.len() == Q*V and delta[q*V + t] = next state, where DEAD = u32::MAX means token t is disallowed in state q; 1 <= Q, V <= 2^16. fn step(delta: &Vec<u32>, nq: usize, nv: usize, q: usize, logits: &Vec<i32>) -> (r: Option<(usize, u32)>) requires delta.len() == nq*nv, q < nq, logits.len() == nv; ensures r matches Some((t, q2)) ==> t < nv && delta[q*nv + t] == q2 && q2 != DEAD && forall t2 < nv with delta[q*nv + t2] != DEAD: logits[t] >= logits[t2]; and r is None ==> forall t < nv: delta[q*nv + t] == DEAD.
- **Constructs:** masked argmax with Option, flat 2-D indexing with variable stride (nonlinear bound), Option<(usize, u32)> tuple return with matches
- **Notes:** The safety point: the chosen token never drives the grammar automaton to DEAD, so a constrained output is always a viable prefix. The index bound q*nv + t < nq*nv needs nonlinear_arith. The None clause rules out always returning None, and the 'best allowed' clause is a separation invariant over the scanned prefix restricted to allowed tokens. Option-of-tuple with matches was probed (r4_misc.rs).

#### M201 · Greedy speculative decoding round

`speculative_greedy_accept` · medium · 15-20 min

- **Spec:** Target model next: Ghost<spec_fn(Seq<u32>) -> u32>. Frozen greedy(next, ctx, n) (decreases n): greedy(0) = empty, greedy(n+1) = g.push(next(ctx + g)) with g = greedy(n). fn verify_round(next: Ghost<spec_fn(Seq<u32>) -> u32>, ctx: Ghost<Seq<u32>>, draft: &Vec<u32>, target: &Vec<u32>) -> (out: Vec<u32>) requires target.len() == draft.len() + 1, draft.len() < 2^16, forall i <= draft.len(): target[i] == next(ctx + draft@.subrange(0, i)) (one batched target forward pass); ensures 1 <= out.len() <= draft.len() + 1, out@ == greedy(next, ctx, out.len()), and (out.len() == draft.len() + 1 || draft[out.len() - 1] != target[out.len() - 1]). The output equals plain greedy decoding, and every agreeing draft token is accepted.
- **Constructs:** spec_fn ghost parameter as an abstract model, recursive spec over a growing context, induction lemma relating a draft prefix to the greedy rollout, Seq push/subrange
- **Notes:** `uninterp spec fn` is unavailable under --no-cheating (re-probed), so the model is a spec_fn parameter (probed, r4_misc.rs). Proof path: a lemma 'if draft[j] == target[j] for all j < i, then draft[..i] == greedy(next, ctx, i)', by induction on i. Then out = draft[..a].push(target[a]) unfolds greedy once. The maximality clause rules out always returning [target[0]]. Builds on accepted_draft_prefix.

#### M202 · MoE expert capacity slots

`moe_capacity_slots` · medium · 15-20 min

- **Spec:** Switch Transformer top-1 routing: e: Vec<u32> gives each token's expert (e.len() <= 2^16, each < ne <= 256), capacity c >= 1, and frozen spec fn rank(e: Seq<u32>, t: int) = count of t' < t with e[t'] == e[t] (count recursive on prefixes). (1) fn assign(e: &Vec<u32>, ne: u32, c: u32) -> (slot: Vec<u32>) ensures slot.len() == e.len() and for every t: slot[t] == rank(e@, t) if rank(e@, t) < c, else slot[t] == DROP (u32::MAX). (2) proof fn rank_strictly_increases(e: Seq<u32>, t1: int, t2: int) requires 0 <= t1 < t2 < e.len(), e[t1] == e[t2]; ensures rank(e, t1) < rank(e, t2). So no two kept tokens collide in an expert's buffer.
- **Constructs:** per-expert counter Vec (vec![0; ne]), count spec over prefixes, count-monotonicity induction, drop sentinel
- **Notes:** RESTATED: (2) is now a spec-level lemma over Seq (the draft stated it over the exec output). The counter invariant counts[x] == count(e[..t], x) is the M40 pattern, and the card points there. What is new is the capacity/drop rule and the injectivity lemma (induction on t2, splitting on e[t2 - 1] == e[t2]). Dropped tokens pass through the residual in moe_dispatch_combine, which uses this as a milestone.

#### M203 · Group-wise absmax int8 quantization

`groupwise_int8_quant` · medium · 40-70 min

- **Spec:** Group size G = 32 (GPTQ/AWQ-style per-group scales): x: Vec<i32> with x.len() == 32 * ng, ng <= 2^10, and every |x[i]| <= 2^24. Frozen spec fn absmax(x: Seq<i32>, g: int) = the max of |x[i]| over 32g <= i < 32g + 32 (recursive). fn quantize_groups(x: &Vec<i32>) -> (r: (Vec<i8>, Vec<i32>)) ensures, with (q, s) = r: s.len() == ng, q.len() == x.len(), for every group g: s[g] == max(1, ceil(absmax(x, g) / 127)) (written with int division as (m + 126) / 127), and for every i: -127 <= q[i] <= 127 and 2*|x[i] - q[i]*s[i/32]| <= s[i/32]. With the scale chosen from the absmax, nothing clips and every element is within half a step.
- **Constructs:** absmax spec over a group, ceiling division plus the 'scale covers absmax' lemma, nested loops with index 32g + j, reuse of the rounding helper, nonlinear_arith
- **Milestones:**
  1. fn group_absmax(x: &Vec<i32>, g: usize) -> (m: i32) ensures m == absmax(x@, g) (loop with the max invariant)
  2. proof fn lemma_scale_covers(m: int, s: int) requires 0 <= m, s == max(1, (m + 126) / 127) ensures m <= 127 * s
  3. fn round_div(x: i32, s: i32) -> (r: i32) ensures 2*|x - r*s| <= s and |r| <= 127 when |x| <= 127*s (the int8_quantize_round per-element step)
  4. outer loop invariant: groups before g are done, with the pointwise q and s facts for every i < 32g
- **Notes:** Pinning s exactly is essential: with a free scale, s = 2^25 and q = 0 satisfy the error bound trivially. New compared with the medium: computing the scale, the group structure, and the 'no clipping' theorem (absmax <= 127*s makes the saturation branch dead). Solution path (one line): per group, compute the absmax, then s by ceiling division, then the medium's rounding per element, with lemma_scale_covers discharging |x| <= 127*s. i/32 and 32g + j are literal-stride, so the index arithmetic is linear. RETIMED from 45-75 min to 40-70 min, since the rounding helper can be adapted from the medium.

#### H107 · Paged KV-cache block manager

`paged_kv_cache_manager` · hard · 1-2 h

- **Spec:** vLLM-style manager for S = 4 sequences, N = 16 blocks, B = 16, MAXB = 4: struct KvManager { table: Vec<u32> (S*MAXB entries, row-major), lens: Vec<u32> (S entries), free: Vec<u32>, owner: Ghost<Map<nat, (nat, nat)>> } (block -> (sequence, logical index)). The learner writes well_formed, which must imply the frozen spec fn safe(): every block b < 16 is in exactly one of free@ or owner.dom(); every lens[s] <= 64; for each s and i < blocks(lens[s]), owner[table[s*4+i]] == (s, i) (so no block serves two (seq, idx) positions); and free.len() + sum over s of blocks(lens[s]) == 16. Implement fn new() -> (m) ensures wf, all lens 0; fn append_token(&mut self, s: usize) -> (ok: bool) requires wf, s < 4, lens[s] < 64; ensures wf; ok ==> lens'[s] == lens[s] + 1, other lens unchanged, and table entries i < blocks(lens[q]) unchanged for every q; !ok ==> free was empty, lens[s] % 16 == 0, and the whole state is unchanged; fn free_seq(&mut self, s: usize) requires wf, s < 4 ensures wf, lens'[s] == 0, other sequences' lens and meaningful rows unchanged; and proof fn wf_implies_safe(m) requires m.wf() ensures m.safe().
- **Constructs:** learner-written struct invariant, ghost ownership Map, flat 2-D table with literal stride, conservation via a ghost sum over S, loop returning blocks to the pool, frame clauses
- **Milestones:**
  1. proof fn lemma_blocks_step(len: int) requires 0 <= len ensures blocks(len + 1) == blocks(len) + (if len % 16 == 0 { 1 } else { 0 })
  2. spec fn used_total(lens: Seq<u32>, k: int) and proof fn lemma_used_total_update: changing lens[s] changes used_total by blocks(new) - blocks(old)
  3. loop invariant for free_seq: blocks i' < i of row s are back in free and out of owner, blocks i' >= i are still owned by (s, i'), and free.len() + (blocks(lens[s]) - i) == old free.len() + blocks(lens[s])
  4. proof fn wf_implies_safe (the frozen safety property follows from the learner's well_formed)
- **Notes:** Solution path (one line): well_formed = free is no_dups, in range and disjoint from owner.dom(), plus total cover of 0..16, plus two-way agreement between owner and the meaningful table rows, plus the conservation equation; append_token pops a free block only when lens[s] % 16 == 0, and free_seq loops i over 0..blocks(lens[s]), pushing table[s*4+i] and removing it from owner. Stride 4 and B = 16 are literals, so the index arithmetic is linear. The frame clauses rule out a 'reset everything' free_seq. This extends kv_block_pool with tables, and the general S/N version is not required.

#### H108 · Fork and copy-on-write blocks

`fork_copy_on_write` · hard · 1-2 h

- **Spec:** Spec-level state machine of vLLM block sharing (parallel sampling / beam search) over N = 16 blocks. State { tables: Map<nat, Seq<nat>> (sequence -> its blocks), holders: Map<nat, Set<nat>> (dom = blocks 0..16), free: Set<nat> }. Frozen init: no tables, every holder set empty, every block free. Frozen actions: Create(s) with s fresh adds an empty table. Grow(s, b) with b in free pushes b onto tables[s], sets holders[b] = set![s] and removes b from free. Fork(src, dst) with dst fresh copies tables[src] and inserts dst into the holders of each of its blocks (Map::new comprehension). Write(s, b_new) needs tables[s] nonempty: if holders[last] == set![s], the state is unchanged (write in place); otherwise b_new in free replaces the last block, s leaves holders[last], holders[b_new] = set![s], and b_new leaves free (copy-on-write). Free(s) removes s from the holders of its blocks, adds blocks whose holders become empty to free, and deletes tables[s]. The learner writes inv and proves init ==> inv, inv(st) && action(st, st2) ==> inv(st2) for each action, and inv ==> safety. Safety: (b) a free block has empty holders and is in no table; (c) forall b, q: holders[b].contains(q) <==> (tables.dom().contains(q) && tables[q].contains(b)); (d) every block < 16 is free or has nonempty holders. Step lemma (a): after Write(s, ..), holders'[tables'[s].last()] == set![s] (no two sequences share a writable block).
- **Constructs:** spec-level state machine (init/actions/inv), Map::new over a domain, Set extensionality, per-action preservation lemmas, holder-set len as refcount
- **Milestones:**
  1. proof fn fork_preserves(st, st2, src, dst) requires inv(st), fork(st, st2, src, dst) ensures inv(st2)
  2. proof fn write_preserves (both the in-place and the copy-on-write branch) and the step lemma (a)
  3. proof fn free_preserves (blocks whose holder set becomes empty enter free)
  4. proof fn inv_implies_safety
- **Notes:** RESHAPED: the draft had no way for a sequence to obtain its first block, so Create/Grow were added, and safety (a) is now a step lemma, because it is a post-action fact, not an invariant. Membership (c) is stated with forall because Set::new returns Option at this version (probed). Key inv conjuncts: (c), (b), every table no_duplicates, and Map dom facts. Solution path (one line): prove each action lemma by extensional set equality per block b, splitting on b in tables[src] / b == old last / b == b_new / b in tables[s]. Map::new(dom, closure), to_set, filter and union were probed. There is no exec code: the exec block work lives in paged_kv_cache_manager.

#### H109 · Prefix cache: never trust the hash

`prefix_cache_lookup` · hard · 1.5-2 h

- **Spec:** vLLM automatic prefix caching with B = 16: struct PrefixCache { toks: Vec<u32>, parent: Vec<u32>, index: HashMapWithView<u64, u32> }, where block b holds toks[16b..16b+16] and parent[b] is its parent block (ROOT = u32::MAX). Frozen wf: toks.len() == 16 * parent.len(), parent.len() < 2^31, and for every b < parent.len(): parent[b] == ROOT or parent[b] < b. Frozen spec full_prefix(c, b) (decreases b) = toks block b when parent[b] is ROOT or not < b, else full_prefix(c, parent[b]) + toks block b. The index has NO invariant, so any hash may map to any value. Frozen hash_spec(prompt, i) folds h' = ((h * 1_000_003) % 2^64 + t) % 2^64 from h = 0 over prompt[..16(i+1)]; the stub gives a solved exec fn hash_block(h: u64, prompt, i) whose ensures extend the fold by block i. Frozen accepts(c, b, prev, prompt, i) = b < parent.len() && parent[b] == prev && toks block b == prompt[16i..16i+16]. fn lookup(&self, prompt: &Vec<u32>) -> (r: Vec<u32>) requires wf ensures r.len() <= prompt.len()/16; for each i < r.len(): r[i] < parent.len() and full_prefix(r[i]) == prompt[..16(i+1)]; and maximality: r.len() == prompt.len()/16, or the index has no key hash_spec(prompt, r.len()), or !accepts(index[that key], (if r.len() == 0 { ROOT } else { r.last() }), prompt, r.len()). fn insert(&mut self, prompt: &Vec<u32>) requires wf, parent.len() + prompt.len()/16 < 2^31 ensures wf; old toks and parent are prefixes of the new ones; and for every i < prompt.len()/16 there is a block b < parent'.len() with full_prefix(b) == prompt[..16(i+1)].
- **Constructs:** vstd::hash_map::HashMapWithView, recursive spec over a parent chain with a termination guard, content comparison loop, frame lemma for appended blocks, exists in a postcondition
- **Milestones:**
  1. proof fn lemma_full_prefix_step: accepts(b, prev, prompt, i) and (i == 0 ? prev == ROOT : full_prefix(prev) == prompt[..16i]) imply full_prefix(b) == prompt[..16(i+1)]
  2. fn block_matches(&self, b: u32, prompt: &Vec<u32>, i: usize) -> (r: bool) ensures r <==> toks block b == prompt[16i..16i+16]
  3. proof fn lemma_append_frame: pushing a block whose parent is ROOT or < its id leaves full_prefix of every older block unchanged (induction on b)
  4. insert loop invariant: every full prompt block before i has a block whose full_prefix equals prompt[..16(i'+1)], and the last one is the next parent
- **Notes:** FIXED: in the draft, maximality said 'the next entry points to a block whose full_prefix differs', which a correct parent-checking lookup can violate when two blocks share a full prefix (nothing forbids duplicates). Maximality is now relative to the frozen acceptance test. The hash mirror is a given helper with the robust nested-mod spec (the single-mod form hit rlimit in one probe), so learners do not re-do E43. insert is pinned by the exists clause, which rules out a no-op, and the simplest valid insert appends all prompt blocks chained, with no index invariant needed. Solution path (one line): lookup loops over prompt blocks keeping prev and r, computes the hash, gets the entry, and accepts iff accepts(..) (bounds check, parent check, block_matches), with invariant full_prefix(r[i]) == prompt[..16(i+1)] from milestone 1. HashMapWithView get/insert were re-probed and need only broadcast use group_hash_axioms.

#### H110 · Continuous batching with preemption

`batch_scheduler_preemption` · hard · 1.5-2 h

- **Spec:** vLLM-style FCFS scheduler over N = 16 blocks, B = 16: struct Sched { waiting: Vec<Req>, running: Vec<Req>, free_blocks: u32 } with Req { id: u32, len: u32 } (tokens whose KV is resident or to be prefilled). Frozen wf: free_blocks + sum over running of blocks(len) == 16; every request has 1 <= len <= 2^10; the ids of waiting ++ running have no duplicates. fn step(&mut self, budget: u32) -> (scheduled: u32) requires wf, running.len() <= budget. Phase 1 (decode): every running request gains one token, and one with len % 16 == 0 needs a new block. If none is free, preempt the newest running request by recompute: pop it from running, return its blocks(len) blocks, and insert it at the front of waiting. Phase 2: admit the longest FCFS prefix of waiting that fits the remaining token budget and free blocks (as in admission_under_budgets). Frozen ensures: wf; the multiset of ids in waiting ++ running is unchanged; scheduled <= budget; if old free_blocks >= the number of old running requests with len % 16 == 0, then nothing is preempted and every old running request is still running, in order, with len + 1; every request in new running that was in old running has len + 1; and admission maximality: the new waiting is empty, or its head does not fit the remaining budget or blocks.
- **Constructs:** Vec<struct> queues with remove/insert/pop, ghost multiset conservation (map_values + to_multiset), sum spec over Seq<Req>, two-phase loop invariants, reuse of blocks() and admission maximality
- **Milestones:**
  1. proof fn lemma_sum_blocks_push / lemma_sum_blocks_drop_last: the sum of blocks over running after a push or pop
  2. fn preempt_newest(&mut self) ensures blocks are conserved, the ids multiset is kept, running shrinks by one, and waiting gains the request at the front
  3. decode-phase loop invariant: requests before index i have grown by one token, conservation holds, and free_blocks does not underflow
  4. admission-phase loop invariant (reuses the admission medium's maximality and adds the moves from waiting to running)
- **Notes:** FIXED: the draft's safety clauses were met by 'preempt everything, admit nothing'. The no-spurious-preemption clause, the grew-by-one clause and admission maximality now rule that out. Safety only: no theorem says a waiting request is eventually admitted. Solution path (one line): keep a ghost Seq of all ids and assert after each Vec move that the multiset is unchanged; conservation is one equation updated by plus or minus blocks per move; iterate decode from the oldest request, preempting from the back and rechecking i < running.len(). Risk: plumbing-heavy. If the pilot exceeds 2 h, freeze phase 2 as a call to a given admit fn with the medium's contract and keep preemption as the core.

#### H111 · BPE encode round trip

`bpe_encode_round_trip` · hard · 1-1.5 h

- **Spec:** Byte-level BPE with ranked merges: Vec<(u32, u32)> (merges.len() <= 2^12), where rule r creates token 256 + r and requires both parts < 256 + r. Frozen wf_vocab(merges, vocab): vocab.len() == 256 + merges.len(), vocab[b] == seq![b as u8] for b < 256, and vocab[256+r] == vocab[a_r] + vocab[b_r]. (1) fn build_vocab(merges) -> (vocab: Vec<Vec<u8>>) ensures wf_vocab(merges@, vocab@ viewed as Seq<Seq<u8>>). (2) fn encode(merges, s: &Vec<u8>) -> (ids: Vec<u32>) requires s.len() <= 2^16 ensures ids@ == encode_spec(merges@, s@), where encode_spec folds apply_merge(., a_r, b_r, 256 + r) over r in rank order, starting from the byte ids s.map_values(|c| c as u32) (frozen; apply_merge as in bpe_merge_pass). (3) proof fn round_trip(merges, vocab, s) requires wf_vocab ensures every id of encode_spec(merges, s) is < vocab.len() and decode(vocab, encode_spec(merges, s)) == s.
- **Constructs:** building a Vec<Vec<u8>> by clone + extend_from_slice, fold spec over merges by recursion on rank, nested-view spec (map_values of views), induction over merges reusing the merge-pass lemma, ids-in-range invariant
- **Milestones:**
  1. proof fn lemma_bytes_decode(s): decode(vocab, s.map_values(|c| c as u32)) == s under wf_vocab (induction on s, lemma_flatten_push)
  2. proof fn lemma_merge_keeps_range: if all ids < 256 + r, then apply_merge(ids, a_r, b_r, 256 + r) has all ids < 256 + r + 1
  3. fn merge_pass and proof fn merge_preserves_decode (as in the bpe_merge_pass medium; may be copied)
  4. build_vocab loop invariant: the vocab built so far satisfies wf_vocab for the first i merges
- **Notes:** The functional spec (2) rules out the trivial 'return the bytes', which would satisfy the round trip alone. The GOAL states the policy (Sennrich rank-ordered single passes). Solution path (one line): induction on the number of merges with invariant decode(vocab, ids_r) == s and ids_r < 256 + r, each step by merge_preserves_decode. Flatten lemmas: lemma_flatten_concat(a, b) is a free fn, and lemma_flatten_push / lemma_flatten_one_element are methods (re-probed). The genuinely new parts relative to the medium are the fold over ranks, the vocab construction, and the range invariant.

#### H112 · MoE dispatch and combine

`moe_dispatch_combine` · hard · 1-1.5 h

- **Spec:** Top-1 MoE layer with capacity: tokens x: Vec<i32> (one hidden value per token, x.len() <= 2^16), experts e: Vec<u32> with e.len() == x.len() and each < ne <= 256, capacity 1 <= c <= 2^12, and the interface trait Experts { spec fn f(&self, ex: u32, v: i32) -> i32; fn apply(&self, ex: u32, v: i32) -> (r: i32) ensures r == self.f(ex, v); }. fn moe_layer<X: Experts>(ex: &X, x: &Vec<i32>, e: &Vec<u32>, ne: u32, c: u32) -> (y: Vec<i32>) ensures y.len() == x.len() and for each t: y[t] == ex.f(e[t], x[t]) if rank(e@, t) < c, else y[t] == x[t] (a dropped token passes through the residual). The GOAL fixes the algorithm: dispatch kept tokens into a buffer of ne*c slots at e[t]*c + rank(e, t), apply each expert to its filled slots, and gather back. The postcondition is purely functional, so the buffer is the intended (not enforced) route, and the card says so.
- **Constructs:** trait with abstract spec fn and exec contract (generic X: Experts), capacity buffer with a variable stride (nonlinear slot bound and injectivity), ghost inverse map slot -> token, three-phase loop invariants
- **Milestones:**
  1. fn assign (rank or DROP per token, as in the moe_capacity_slots medium) with its counter invariant
  2. proof fn lemma_slot_injective: kept t1 != t2 imply e[t1]*c + rank(t1) != e[t2]*c + rank(t2) (same expert: rank injectivity; different experts: nonlinear_arith with rank < c)
  3. dispatch loop invariant: a ghost Map<int, int> from slot to token with buf[slot] == x[owner[slot]] and exp_of[slot] == e[owner[slot]] for filled slots
  4. combine loop invariant: y[t'] is correct for every t' < t
- **Notes:** Note: a direct per-token loop y[t] = ex.apply(e[t], x[t]) also meets the functional spec. The draft did not say so, and the card must be honest about it: the GOAL presents the buffer route as the lesson, and the milestones scaffold it. An optional stricter variant, for the pilot to judge, ensures the returned buffer's contents too. Solution path (one line): assign, then buf = vec![0; ne*c] filled at slot(t) with a ghost slot -> token map, then out[k] = ex.apply(e_of_slot[k], buf[k]) for filled k, then y[t] = out[slot(t)], or x[t] if dropped; injectivity makes the gather read the token's own result. Trait abstract spec fns were probed (r4_misc.rs). ne*c <= 2^20 keeps indices in range.

**Features checked at the pin:**

| Feature | OK | Evidence |
|---|---|---|
| uninterp spec fn (abstract model function) | **no** | Re-probed r1_uninterp.rs: `uninterp spec fn next_tok(ctx: Seq<u32>) -> u32;` gives 'error: external_body/assume_specification not allowed with --no-cheating'. Models use a Ghost<spec_fn> parameter or a trait abstract spec fn instead. |
| #[verifier::type_invariant] with a Vec field mutated through &mut | **no** | Re-probed r2_typeinv.rs: self.free.pop() inside a method of a type-invariant struct gives 'this function call takes a &mut ref of a field of a datatype with a user-defined type invariant; thus, this function should be marked no_unwind'. The topic uses an explicit well_formed instead. |
| vstd::hash_map::HashMapWithView<u64, u32>: new, get, insert | yes | Re-probed r3_hm.rs (3 verified): use vstd::hash_map::HashMapWithView; broadcast use vstd::std_specs::hash::group_hash_axioms; get ensures m@.contains_key(k) ==> r == Some(m@[k]) and !contains ==> None; insert gives final(m)@ == old(m)@.insert(k, v); new() gives m@ == Map::empty(). No obeys_key_model requires needed for u64. |
| Rolling-window slot distinctness p % w != q % w (variable w) | yes | CORRECTION: the draft's claim that this verifies with an empty body is wrong. Re-running the draft's own p6_trivial.rs gives 'postcondition not satisfied' for roll (and for slot_inj_var). r7_roll.rs verifies with lemma_fundamental_div_mod(p, w), lemma_fundamental_div_mod(q, w), then assert(p - q == w * k) by (nonlinear_arith) and assert(false) by (nonlinear_arith) requires p - q == w*k, 0 < p - q < w. In r5_rolling.rs, get verified with no help, but append failed until this lemma was supplied, so the rolling cache is real medium work. |
| u64 wrapping_mul / wrapping_add exact spec | yes | Brittle form: `ensures r == (h * 1_000_003 + t) % 0x1_0000_0000_0000_0000` verifies alone (r10_wrap.rs, twice) but hit 'Resource limit (rlimit) exceeded' in a file with other functions (r8_flat.rs). Robust form (E43 style): `ensures r == ((h as int * 1_000_003) % 0x1_0000_0000_0000_0000 + t as int) % 0x1_0000_0000_0000_0000 { h.wrapping_mul(1_000_003).wrapping_add(t as u64) }` verified (r9_wrap.rs). Freeze the nested-mod form. |
| Seq::flatten lemmas (vstd::seq_lib) | yes | r4_misc.rs: vstd::seq_lib::lemma_flatten_concat(a, b) (free fn) proves (a+b).flatten() == a.flatten() + b.flatten(). r8_flat.rs: a.lemma_flatten_push(b) proves a.push(b).flatten() == a.flatten() + b, and seq![b].lemma_flatten_one_element() proves seq![b].flatten() == b. The method form a.lemma_flatten_concat(b) does not exist (draft, E0599). |
| decode via map_values + flatten | yes | r4_misc.rs: spec fn decode(vocab: Seq<Seq<u8>>, ids: Seq<u32>) -> Seq<u8> { ids.map_values(\|t: u32\| vocab[t as int]).flatten() } compiles. |
| spec_fn as a Ghost parameter + recursive greedy rollout | yes | r4_misc.rs: spec fn greedy(next: spec_fn(Seq<u32>) -> u32, ctx, n: nat) decreases n; fn one(next: Ghost<spec_fn(Seq<u32>) -> u32>, ctx: Ghost<Seq<u32>>, t: u32) requires t == (next@)(ctx@) ensures r@ == greedy(next@, ctx@, 1) verified (needs assert ctx@ + seq![] =~= ctx@). |
| trait with abstract spec fn + exec contract, generic client | yes | r4_misc.rs: trait Experts { spec fn f(&self, ex: u32, v: i32) -> i32; fn apply(&self, ex: u32, v: i32) -> (r: i32) ensures r == self.f(ex, v); } fn use_ex<X: Experts>(x: &X, ..) ensures r == x.f(e, v) verified. |
| Option<(usize, u32)> return with matches in ensures | yes | r4_misc.rs: fn opt(..) -> (r: Option<(usize, u32)>) ensures r matches Some((a, b)) ==> a == t && b == q verified. |
| Map::new(dom_set, closure) for holder-set updates | yes | r4_misc.rs: Map::new(h.dom(), \|b: nat\| if t.contains(b) { h[b].insert(d) } else { h[b] }) compiles and assert(h2.dom() == h.dom()) verified. |
| Set::new / set comprehension | **no** | r12_set.rs: Set::<nat>::new(\|x: nat\| x < 16).contains(3) gives E0599 'no method named contains found for enum Option<Set<nat>>'. Set::new returns Option at this version, and Set::int_range does not exist. Specs use forall-membership, or Seq::to_set().filter(..) / union (r11_set.rs, 2 verified). |
| Set insert/remove cardinality | yes | r8_flat.rs: proof fn requires !s.contains(x) ensures s.insert(x).len() == s.len() + 1, s.insert(x).remove(x) == s verified with an empty body. |
| i8 narrowing cast after clamp | yes | r8_flat.rs: fn q8(x: i32) -> (r: i8) ensures r as int == clamp(x) { if x < -127 { -127 } else if x > 127 { 127 } else { x as i8 } } verified. |
| Warm-up tier probes (blocks_needed, may_attend) | yes | r5_rolling.rs: `len / 16 + if len % 16 == 0 { 0 } else { 1 }` with ensures r == (len as int + 15) / 16, and `k <= q && q - k < w` with ensures r == attends(..), both verified with no proof text, so they are honest easy problems. The draft's probe shows that (len + 15) / 16 in u64 gives 'possible arithmetic overflow'. |
| Recursive sum spec + u64 accumulator loop with bound lemma (top-p, admission) | yes | r6_topp.rs (4 verified): sum on drop_last; lemma_sum_bound by induction; while loop with invariant t == sum(w@.subrange(0, i)) using =~= on subrange(0, i+1).drop_last() and a final =~= w@. |
| Vec ops: clone, truncate, remove, insert, vec![x; n], extend_from_slice, append, pop, mem::swap | yes | Draft p1_vec.rs (10 verified). Not re-probed. Low risk, and the same specs are used in existing problems E41 and M40. |
| Ghost<Map<nat,nat>> struct field updated in a proof block of a &mut self method | yes | Draft p4 probe: proof { self.owner@ = self.owner@.insert(b as nat, s@); } verified. r5_rolling.rs uses the same pattern with Ghost<Seq<u32>> (self.seen@ = self.seen@.push(tok)) and it compiles. |
| Round-to-nearest signed division 2\|x - q*s\| <= s | yes | Draft p5_quant.rs at rlimit 5 (6 verified): sign split, lemma_fundamental_div_mod, three nonlinear_arith asserts; the negative branch needs (-q0)*s == -(q0*s). Not re-probed. |
| Signed exec division truncates toward zero | yes | Draft probe: -7i32 / 2 == -3, -7i32 % 2 == -1 verified. Consistent with existing E37. |

**Open questions for the topic pilot:**

- moe_dispatch_combine: its functional postcondition can be met by a per-token loop that never builds the buffer. Should the spec also return and pin the dispatch buffer (buf[e[t]*c + rank(t)] == x[t] for kept t) so the dispatch route is enforced, at the cost of a more complex frozen signature?
- moe_dispatch_combine uses one i32 hidden value per token. Should hidden size D = 4 (a flat x of T*D) be used for realism, at the cost of another index layer?
- bpe_encode_round_trip freezes Sennrich rank-order single passes. Confirm this, or reshape encode_spec to GPT-2's 'repeatedly merge the lowest-rank adjacent pair', which needs a length-decreasing termination measure and an argmin over pairs and probably exceeds 2 h.
- batch_scheduler_preemption is plumbing-heavy even after the anti-triviality fix. The pilot should time it, and if it exceeds 2 h, freeze phase 2 as a call to a given admit contract.
- prefix_cache_lookup is estimated at 1.5-2 h with insert included. If the pilot runs long, the insert ensures could drop to wf + the prefix frame only, but then a no-op insert passes, so prefer keeping the exists clause and trimming elsewhere.

<details><summary>Reviewer's changes to the draft</summary>

- features_checked CORRECTED: the draft's claim that rolling-window slot distinctness (p % w != q % w with a variable w) verifies with an empty body is false. Re-running the draft's own p6_trivial.rs fails it, and so does r5_rolling.rs. A working proof (lemma_fundamental_div_mod twice + two nonlinear_arith steps) was probed in r7_roll.rs. rolling_kv_cache notes were updated to match: the medium tier is now justified by real work, not plumbing.
- features_checked CORRECTED: the single-mod wrapping spec `(h * 1_000_003 + t) % 2^64` is context-sensitive. It verifies alone but hit the rlimit in a multi-function file. The nested-mod E43-style form verified, and the prefix-cache hash spec now uses it.
- features_checked ADDED: Set::new returns Option<Set> at this version (E0599 on .contains), and Set::int_range does not exist. A modeling rule was added: set-builder facts are stated with forall-membership or with to_set/filter/union (probed).
- Re-verified uninterp spec fn (rejected), type_invariant + Vec field &mut (rejected), HashMapWithView get/insert/new (ok), flatten lemma names (free fn vs methods), Map::new(dom, closure), spec_fn ghost params, trait abstract spec fns, Option-of-tuple matches, Set cardinality, i8 clamp cast, and the warm-up bodies (blocks_needed and may_attend verify with no proof, so the easy tier is honest).
- prefix_cache_lookup FIXED: the draft's maximality clause ('next entry points to a block whose full_prefix differs') can be violated by a correct lookup when duplicate prefixes exist, because a parent-checking lookup rejects a block whose full prefix still matches. Maximality is now relative to a frozen accepts() test. Other changes: chain_hash is a given, solved helper with a frozen spec; the full_prefix termination guard is explicit; the layout is a growable Vec with toks.len() == 16*parent.len(); and insert's postcondition is pinned by an exists-block-per-prefix clause, since the old 'keeps wf and frames' was satisfied by a no-op. Retimed to 1.5-2 h.
- fork_copy_on_write RESHAPED: the draft's actions gave sequences no way to obtain blocks, so Create/Grow were added; safety (a) is now a step lemma about Write (a post-action fact, not an invariant); (c) is stated by forall-membership instead of a set comprehension; and the reference to a nonexistent BUILD_SPEC §3.7 was removed.
- batch_scheduler_preemption FIXED trivial solution: 'preempt everything, admit nothing' met all the draft's safety clauses. Added clauses: no preemption when enough blocks are free, every surviving running request grew by exactly one, admission maximality, requires running.len() <= budget, wf with len >= 1 and no duplicate ids.
- varlen_position_ids RESHAPED: the mask lemma now takes i's segment index k as an argument, removing an unrelated 'every token lies in some segment' existence induction; in_seg is a named spec fn used as the trigger.
- moe_capacity_slots: (2) was restated as a spec-level lemma over Seq (rank strictly increases among same-expert tokens) instead of a claim about the exec output.
- moe_dispatch_combine: the card is now honest that a per-token loop also meets the functional spec, the buffer route is the GOAL's intended algorithm, and an open question asks whether to pin the buffer.
- constrained_decode_step: added the requires delta.len() == nq*nv and explicit dimension parameters, and wrote the ensures with matches.
- kv_block_pool: alloc's Some branch now ensures b < n and the None branch ensures used is unchanged; new() ensures p.n == n.
- top_p_cutoff: added w.len() >= 1, and the note now explains why the scan cannot run off the end (num <= den).
- groupwise_int8_quant: retimed to 40-70 min, the ceil formula is fixed as (m + 126) / 127, and round_div's milestone carries the |r| <= 127 side fact.
- Duplicates checked against verus/INDEX.md: rolling cache vs H04 (different: absolute positions, no FIFO), moe_capacity_slots vs M40 (shared counter pattern, new capacity/drop rule + rank lemma), accepted_draft_prefix vs M02/M20 (similar loop shape; kept as the domain warm-up), top_k vs M03 (separation across rounds is new). No intra-topic duplicates beyond the intended medium-to-hard builds (pool to manager, merge pass to round trip, rounding to group-wise, capacity slots to dispatch/combine).
- Resolved two draft open questions: kv_slot_address keeps the runtime block size (documented exception), and the prefix cache hash is a given helper. The M40-overlap question is resolved by keeping the medium.

</details>
