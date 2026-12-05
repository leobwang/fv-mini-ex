# Verus 17 · Memory hierarchy

Catalog section for `verus/medium|hard/17_memory_hierarchy/` (warm-ups in `verus/easy/`). Part of `plan/BUILD_SPEC.md`; index and change log in [`../verus.md`](../verus.md). Source: catalog run, reviewed.

## Topic conventions

**Topic conventions (verus 17, fixed by the pilot E129, E130, E131, E132, M204. Learner on M204: solved on verifier run 1 of 4 with no hints, in about 15-25 min. Runs 2-4 tested three checkpoints, and all three matched.)**

- **Frozen address vocabulary, copied verbatim.** Fixed geometry (64-byte lines, 64 sets) uses E129/E130: `spec fn line_of(a: u64) -> nat { a as nat / 64 }`, `spec fn set_of(a: u64) -> int { (a as int / 64) % 64 }`, `spec fn tag_of(a: u64) -> int { a as int / 4096 }`. A direct-mapped cache is `tags: &Vec<u64>` plus `valid: &Vec<bool>`, both of length 64, and a hit is `valid[set_of(a)] && tags[set_of(a)] == tag_of(a)`. Variable geometry uses M204's `pub open spec fn off_of(a, ob)`, `idx_of(a, ob, ib)`, `tag_of(a, ob, ib)` and `addr_of(tag, idx, off, ob, ib) = tag * pow2(ob + ib) + idx * pow2(ob) + off`, all on `nat` with vstd `pow2`. Exec results are compared to them directly (`r.0 == tag_of(a as nat, ...)`). The exec mask is M204's frozen `fn mask(n: u64) -> (m: u64) requires n < 64 ensures m == low_bits_mask(n as nat)`, with body `(1u64 << n) - 1`.
- **Frozen policy specs, copied verbatim.** Tree-PLRU uses E131's `victim(s: u8) -> u8` and `touch(s: u8, w: u8) -> u8`: bit 0 is the root, bit 1 the left pair, bit 2 the right pair, and `touch` keeps its `!2u8`, `!1u8`, `!5u8` casts. FIFO uses E132's `mem(s: Seq<nat>, x: nat)` (recursive, never `Seq::contains`), `fifo_step(frames, cap, x)` with the oldest frame at index 0, and `fifo_faults(t, cap, frames)`. An LRU problem uses the same shape, with the MRU page at index 0, and reuses `mem`. Pages are `nat`. Traces are `seq![...]` literals behind a named spec fn, as in `belady_trace()`.
- **State machine, channel, crash and leakage models.** The pilot exercised none of them. Pilot problems are pure functions plus proof fns. Later problems follow the catalog's Modeling rules literally:
  - hardware state is a struct with `spec fn well_formed(&self)` and a view spec fn, not `type_invariant`;
  - histories are `Ghost<Seq<...>>`;
  - the coherence network is a `Set<Msg>` (loss and reordering allowed, no duplication) with a ghost `last`;
  - there is no crash model, and no `state_machine!`.
  
  The first problem that introduces a struct (M207) fixes its names, and later ones copy them.
- **Layout:**
  - The header is `// ID | Title | time | constructs`, and the time equals the catalog's Time column.
  - Then the GOAL, which names every geometry literal and states the bit numbering. An optional `// BANNED:` line follows. Operators can be banned: E129 bans `/, %, checked_div, checked_rem, checked_div_euclid, checked_rem_euclid`. The catalog's "operators cannot be BANNED" note is outdated.
  - Then the GUIDE block ("Entries R1–Rn [and worked combination W1]"). When the holes are `proof { }` blocks inside frozen exec code, the GUIDE says so ("only ghost code goes there").
  - `use vstd::prelude::*;` comes first. Then one explicit `use` line per vstd module, listing exactly the items used (`power2::{pow2, lemma_pow2_pos, lemma_pow2_adds}`, `div_mod::{...}`, `bits::{low_bits_mask, ...}`), all outside `verus! { }`.
  - Each function gets `/* SKELETON · <fn> */`, then `// BEGIN SPEC`/`// END SPEC`. In a frozen exec fn with a proof hole, END SPEC goes inside `proof {` and BEGIN SPEC again before its `}`.
  - HINTS H1–H3 go after the macro, and H3 is the answer. The solution adds only the bodies and `// WHY:` comments.
  - Easy problems sit in `verus/easy/`; mediums and hards sit in `verus/<tier>/17_memory_hierarchy/`.
- **Naming:** use domain names (`same_line`, `is_hit`, `split`, `join_split`, `split_join`, `plru_protects_two`, `fifo_belady_anomaly`). Easy problems may use plain `spec fn`. Multi-function mediums and hards use `pub open spec fn`. Both unfold inside `by (bit_vector)` within one file.
- **SKELETONs:**
  - Write numbered steps with the entry tags right-aligned.
  - When a step yields one ensures field, add a field column (as in M204's `tag`/`off`/`idx`).
  - Before a chain of division lemmas, write the equations the lemmas produce, with abbreviations (`P = pow2(ob)`, `Q = pow2(ib)`).
  - End with "Checkpoints." and give the exact Verus strings plus the clause each one points at, e.g. `"postcondition not satisfied" on the off clause` or `"precondition not satisfied" at the step-5 call`.
  - Checkpoints may be tried on a copy: `tools/check-file <copy>.rs` now accepts any `.rs` file (it runs `--scratch`). The verus 10 note that it refuses copies is outdated.
- **Fix the three gaps the M204 learner found in every later SKELETON:**
  1. For each lemma equation, say whether its product order matches the spec fn's order, and so whether a swap is needed. Say it even when no swap is needed.
  2. Name the nonzero or positive divisor precondition of every div_mod lemma, and the call that supplies it (`lemma_pow2_pos`, or the bound).
  3. Show `let idx = idx_of(a, ob, ib);` (or the `p`, `q`, `a` lets, as in `split_join`) so that the swap and regrouping asserts stay short.
- **Guide placeholders (never the exercise's cache or geometry):**
  - E129: `u32` addresses and 256-byte blocks, with `same_block` as a mask.
  - E130: a time in seconds, with `hour_of` and `day_of` read through 24-entry tables.
  - E131: a 2-bit saturating branch-predictor counter (`up`, `down`, `taken`).
  - E132: an MRU cache (`has`, `mru_step`, `mru_hits`; newest at the end, `drop_last`).
  - M204: `base(x, e)` block alignment, and a framebuffer pixel at `row * w + col`.
  
  Later guides pick similar sibling domains: other widths or sizes, other policies (MRU or LIFO for LRU or FIFO), and non-cache tables.
- **Measured facts, bit_vector:**
  - It unfolds non-recursive spec fns nested three deep, including `if` branches (E131, 0.4 s), and `/` by a power of two after `as nat` (E129).
  - It sees no `let`s and no fn `requires`. Restate each needed fact in the assert's `requires`, or state the fact about the parameters themselves.
  - A false-at-width fact (`<= 64` for `< 64`) gives "bitvector assertion not satisfied".
  - Bit facts on literals also need `by (bit_vector)`.
  - Shift and mask forms need the link stated explicitly, with the parentheses: `((a >> 6) & 63) == (a / 64) % 64 && a >> 12 == a / 4096`. `/` and `%` by a literal need nothing.
- **Measured facts, exists:** a witness counts only when it is written with the exists body's own `#[trigger]` term (`victim(touch(touch(touch(0u8, 0u8), 1u8), 2u8))`). A hand-reduced `victim(4u8) == 0u8` verifies, but the postcondition still fails.
- **Measured facts, compute:**
  - `by (compute_only)` runs Seq simulations (push, drop_first, drop_last, len, index) in about 0.3 s. A wrong value stops Verus with "evaluates to false".
  - `Seq::contains` gives `Instead got: (exists |i| ...)`, or runs past 60 s.
  - `by (compute)` on `contains` crashes Verus with an internal panic.
- **Measured facts, vstd::bits and pow2:**
  - Call `lemma_u64_pow2_no_overflow(n)` before `lemma_u64_shl_is_mul(1u64, n)`. Without it, the shift lemma fails its precondition and the `- 1` is flagged as an underflow.
  - `lemma_u64_shr_is_div` takes a `u64` shift. A computed shift must be written `(ob + ib) as u64`, or Verus reports E0308.
  - `lemma_u64_low_bits_mask_is_mod(x, n)` needs a no_overflow call for the same `n`.
  - `pow2` is opaque, so even `pow2(e) > 0` needs `lemma_pow2_pos`. `lemma_pow2_adds` turns `pow2(e1 + e2)` into a product.
  - div_mod lemmas take `int`, so pass `x as int`.
  - Without `requires`, the `nat` round trips need no `1 <= ob` and no upper bound.
- **Measured facts, nonlinear arithmetic:**
  - A product swap after `lemma_breakdown` must use `by (nonlinear_arith)`. A plain assert of the swap passed or failed depending on other functions in the file.
  - `nonlinear_arith` sees only its own `requires`. Keep each one to one bound or one regrouping, because a whole round trip runs out of resources.
- **Measured facts, casts:**
  - A `u64` to `usize` cast is narrowing, so reduce before the cast.
  - Writing `(a / 64) as usize % 64` keeps the reads in bounds but fails only the postcondition.
- **Catalog drift to fix in the topic file:**
  - M204 as built has no exec `join`. `mask` and `split` are frozen exec code with proof-block holes, and the requires are only `ob + ib < 64`.
  - E131 dropped the catalog's claim (b), that bits 3..7 are unchanged. Its GOAL mentions those bits only as unused.
- **Calibration:** keep mediums at about 8 guide entries and 3-4 functions, with each step mapped to exactly one cheatsheet row and each lemma call's argument shape given. M204's measured result is 15-25 min with no hints.


**Scope:** Verus 17 teaches how the memory hierarchy is specified and verified at the level of addresses, bits, replacement state, coherence state and DRAM command timing. It covers address decomposition and interleaving as bijections, replacement policies (FIFO, LRU, tree-PLRU, age counters) as frozen Seq-level or bit-level spec fns, write-back caches as refinements of flat memory, MSHR, store-buffer and inclusion invariants, SECDED codes, and JEDEC-subset timing and scheduling as safety properties over ghost command logs. Boundaries: page tables, TLBs and allocators belong to Verus 12; KV-cache block tables to 16; GPU shared-memory bank conflicts and swizzles to 19; RDMA to 18; generic bit and byte encodings (popcount, LEB128) to 10; weak memory models (TSO/SC litmus tests) to Lean 12; asymptotic results (roofline, cache-oblivious bounds, LRU competitiveness) to Lean 21.

**Libraries and features:** vstd::prelude (Seq: push, drop_first, drop_last, take, skip, remove, insert, index_of, no_duplicates, update, subrange; Map; Set; Vec: push, set, insert, remove, pop, vec![x; n]; Ghost<T>). vstd::bits (lemma_u64_shr_is_div(x: u64, s: u64), lemma_u64_low_bits_mask_is_mod(x, n: nat), lemma_u64_shl_is_mul(x, s), lemma_u64_pow2_no_overflow(n: nat), spec-only low_bits_mask). vstd::arithmetic::power2 (pow2, lemma_pow2_adds, lemma_pow2_pos, lemma_pow2_strictly_increases, lemma2_to64). vstd::arithmetic::div_mod (lemma_fundamental_div_mod, lemma_breakdown, lemma_div_denominator, lemma_mod_bound). vstd::arithmetic::mul. Proof modes: by (bit_vector) with requires, by (compute_only), by (nonlinear_arith). Not used: the state_machine! and tokenized_state_machine! macros, which are rejected under --no-cheating. #[verifier::type_invariant] is also not used: it works only with private fields in a mod and whole-struct reassignment, so well_formed spec fns are used instead.

**Modeling rules** (every problem in this topic states these):

- Addresses are u64 byte addresses, or word/line numbers when the GOAL says so. Every geometry constant (line size, sets, ways, field widths, number of channels/banks/bins) is a literal frozen in the spec and named in the GOAL. Fixed small instances come first (64 B lines, 64 sets, 2-4 ways, N <= 64 cores, 8 refresh bins). General versions are hard problems.
- Bit layouts are frozen as shift/mask spec fns when the layout itself is the subject (HBM map, SECDED(8,4), PLRU bits). Otherwise fields are stated arithmetically (a / pow2(k) % pow2(w)) and exec code uses shifts and masks. low_bits_mask is spec-only: exec code computes (1u64 << n) - 1 and links it with lemma_u64_pow2_no_overflow and then lemma_u64_shl_is_mul, in that order.
- by (bit_vector) unfolds open, non-recursive spec fns, including a struct built and then projected inside the same formula (probed). It does NOT accept field access on a struct variable, recursive spec fns, pow2, or variables bound outside its requires. Cards say to unpack struct fields into u64 locals and restate them in the bit_vector requires. Inside bit_vector formulas, int-widening + and - must be written add(x, y)/sub(x, y) or (x + y) as u64.
- Time is a u64 cycle counter passed by the caller. Every timed operation requires now >= the previous command time and now < 2^62, so overflow never depends on luck. Timing parameters are frozen integer literals from a NAMED JEDEC subset stated in the GOAL (for example 'one bank; ACT/RD/WR/PRE; tRCD, tRAS, tRP, tWR only'). Refresh postponement, power-down, bank-group tCCD_L/S splits and on-die ECC are out unless named. 'No prior command of this kind' is Option<u64> = None in the spec fns, and the constraint is then vacuous.
- Hardware state is a struct with a `spec fn well_formed(&self)` (not #[verifier::type_invariant]) and an abstract view spec fn. Each exec operation states its effect on the view in its ensures (a refinement step), with frame conditions for the state it must not touch. &mut self postconditions use old(self)/final(self).
- Histories (accesses, DRAM commands, writes) are Ghost<Seq<...>> fields. Safety is stated over the log: an operation returns true iff the frozen legality predicate holds for the old log plus the command, and appends iff it returned true, so 'always reject' fails. Fairness counters that matter are frozen spec fns, never learner-maintained ghost fields.
- Replacement policies are frozen spec fns with MRU at index 0 (LRU) or oldest at index 0 (FIFO). Any spec evaluated by by (compute_only) uses its own recursive membership fn, never Seq::contains, which runs past 60 s under compute.
- Coherence: one cache line, values are u64, a ghost `last` records the value of the most recent write, and the data-value invariant is 'every readable copy equals last'. Protocols are plain structs plus init/next spec fns plus learner proof fns (no state_machine! macro). When there is a network, it is a Set<Msg>: messages may be lost and reordered but never duplicated, and each step is atomic. Write-backs to memory are atomic with the step that causes them.
- Safety only (invariants, refinement, 'never'): no liveness, no 'eventually refreshed/served/granted'. Bounded bypass and deadlines are stated as counter or time bounds.
- No floats anywhere. Error-correcting codes are over bits (u8 or Vec<bool>) with XOR.

| ID | Title | Tier | Time | Was |
|---|---|---|---|---|
| E129 | Same cache line by XOR | easy | 1-2 min |  |
| E130 | Direct-mapped hit check | easy | 1-3 min |  |
| E131 | Tree-PLRU protects the two most recent ways | easy | 2-3 min |  |
| E132 | FIFO's Belady anomaly | easy | 1-2 min |  |
| M204 | Tag, index, offset round trip | medium | 15-20 min |  |
| M205 | HBM address map with XOR channel hashing | medium | 10-15 min |  |
| M206 | LRU recency list in a Vec | medium | 15-20 min |  |
| M207 | Write-back direct-mapped cache refines memory | medium | 15-20 min |  |
| M208 | Inclusive L2 with back-invalidation | medium | 15-20 min |  |
| M209 | MSHR file merges misses | medium | 15-20 min |  |
| M210 | Store buffer forwarding | medium | 15-20 min |  |
| M211 | MSI snooping on a shared bus | medium | 15-20 min |  |
| M212 | SECDED Hamming(8,4) | medium | 10-15 min |  |
| M213 | DRAM bank timing checker | medium | 15-20 min |  |
| M214 | tRRD and tFAW with a ring of four | medium | 15-20 min |  |
| M215 | Round-robin refresh meets tREFW | medium | 10-15 min |  |
| M216 | FR-FCFS with a row-hit cap | medium | 15-20 min |  |
| H113 | General bit-field address mapper | hard | 1-2 h |  |
| H114 | LRU has no Belady anomaly | hard | 1-2 h |  |
| H115 | Age-counter LRU refines the recency list | hard | 45-90 min |  |
| H116 | Two-way write-back cache with flush | hard | 1-2 h |  |
| H117 | SECDED (72,64) decoder | hard | 1-2 h |  |
| H118 | DRAM rank controller and the tFAW window | hard | 1-2 h |  |
| H119 | Directory MSI with in-flight invalidations | hard | 1-2 h |  |

#### E129 · Same cache line by XOR

`same_cache_line_by_xor` · easy · 1-2 min

- **Spec:** Implement `fn same_line(a: u64, b: u64) -> (r: bool)` with `ensures r == (a / 64 == b / 64)` (64-byte lines). The GOAL says to compute it as `(a ^ b) < 64` (the hardware comparator). The link between the XOR compare and equal line numbers is one `assert(((a ^ b) < 64) == (a / 64 == b / 64)) by (bit_vector)`.
- **Constructs:** by (bit_vector) linking XOR to division by a power of two
- **Notes:** Probed: verifies with the one-line bit_vector assert (r11_easy.rs). Operators cannot be BANNED, so a learner who returns a / 64 == b / 64 passes trivially. The guide entry carries the bit_vector lesson. Card: bit_vector sees only its own formula and requires, not exec let-bound values, so state the fact about a and b directly.

#### E130 · Direct-mapped hit check

`direct_mapped_hit_check` · easy · 1-3 min

- **Spec:** A direct-mapped cache with 64 sets of 64-byte lines is given as `tags: &Vec<u64>` and `valid: &Vec<bool>` (requires both of length 64). Spec fns `set_of(a) = (a / 64) % 64` and `tag_of(a) = a / 4096` are frozen. Implement `fn is_hit(tags, valid, a: u64) -> (r: bool)` with `ensures r == (valid[set_of(a)] && tags[set_of(a)] == tag_of(a))`.
- **Constructs:** computed Vec index from an address (u64 -> usize cast of a value known < 64), spec fns of the address in ensures
- **Notes:** Sets up the set/tag vocabulary for every later cache problem. Trap: the cast needs the bound < 64 known first (E44). Probe note: a shift-based body also needs a >> 12 == a / 4096 linked by bit_vector. The card should suggest the division form, or give that bit_vector line as the hint for the shift form.

#### E131 · Tree-PLRU protects the two most recent ways

`tree_plru_protects_two` · easy · 2-3 min

- **Spec:** 4-way tree pseudo-LRU state is a u8 whose bit 0 is the root and bits 1 and 2 are the left and right pair nodes. Frozen spec fns `touch(s, w)` (point each node on w's path away from w) and `victim(s)` (follow the bits) are given. Prove: (a) for w1 != w2 < 4, victim(touch(touch(s, w1), w2)) is neither w1 nor w2; (b) touch leaves bits 3..7 unchanged (touch(s, w) >> 3 == s >> 3); (c) PLRU is not LRU: exists s and distinct w1, w2, w3 < 4 with victim(touch(touch(touch(s, w1), w2), w3)) == w1.
- **Constructs:** by (bit_vector) over (unfolded) spec fns, proving an exists with a concrete witness
- **Notes:** RETIERED from medium. Probed (r06_plru_bv.rs): by (bit_vector) unfolds victim/touch, so (a), (b) and the witness for (c) are each one assert (0.4 s). The empty body fails. Witness: s = 0, w1 = 0, w2 = 1, w3 = 2 gives victim 0, where true LRU would evict 3. Keep the `as u8` casts in the frozen touch (spec `&` with `!` needs them).

#### E132 · FIFO's Belady anomaly

`fifo_belady_anomaly` · easy · 1-2 min

- **Spec:** Frozen spec fns: `mem(s, x)` (recursive membership), `fifo_step(frames, cap, x)` (oldest frame at index 0; a hit leaves frames unchanged; a miss appends, evicting the oldest when full) and `fifo_faults(trace, cap, frames)`. Prove `fifo_faults(t, 3, seq![]) == 9 && fifo_faults(t, 4, seq![]) == 10` for t = 1,2,3,4,1,2,5,1,2,3,4,5: more frames give more faults.
- **Constructs:** by (compute_only) on a recursive Seq simulation
- **Notes:** Probed: verifies in 0.3 s with compute_only and the recursive `mem`. With Seq::contains it runs past 60 s, so the frozen spec must use `mem`. The empty body fails. The construct repeats E35 (by (compute)), but the domain fact is new. The GOAL should point ahead to the hard 'LRU has no Belady anomaly'.

#### M204 · Tag, index, offset round trip

`tag_index_offset_round_trip` · medium · 15-20 min

- **Spec:** For a set-associative geometry with `ob` offset bits and `ib` index bits (requires 1 <= ob, 1 <= ib, ob + ib <= 63), implement exec `split(a, ob, ib) -> (tag, idx, off)` using shifts and masks, with `ensures off == a % pow2(ob), idx == (a / pow2(ob)) % pow2(ib), tag == a / pow2(ob + ib)` (as int). Also implement `join(tag, idx, off, ob, ib) -> u64` (requires off < pow2(ob), idx < pow2(ib), tag < pow2(64 - ob - ib)) with `ensures r == tag * pow2(ob + ib) + idx * pow2(ob) + off`. Prove both spec-level round trips: joining the split fields gives back a, and splitting a joined address gives back the three fields.
- **Constructs:** vstd::bits lemma_u64_shr_is_div / lemma_u64_low_bits_mask_is_mod / lemma_u64_shl_is_mul / lemma_u64_pow2_no_overflow, pow2 from vstd::arithmetic::power2, lemma_pow2_adds, lemma_breakdown / lemma_fundamental_div_mod
- **Notes:** Probed (r12_bits.rs): split verifies with a mask helper and four lemma calls. Traps for the card: low_bits_mask is spec-only, so exec code computes (1u64 << n) - 1 and calls lemma_u64_pow2_no_overflow BEFORE lemma_u64_shl_is_mul (its precondition), and lemma_u64_shr_is_div takes a u64 shift, so cast (ob + ib) as u64. The pure bit-level round trip is a one-line bit_vector proof (p02), which is why the spec is stated in pow2 div/mod. Join with | needs disjoint bits; using + after the shifts is simpler.

#### M205 · HBM address map with XOR channel hashing

`hbm_xor_channel_map` · medium · 10-15 min

- **Spec:** Named subset: one 8 GiB HBM stack, addresses a < 2^33, with fields byte[0,5) column[5,10) pseudo-channel[10] channel-field[11,15) bank[15,17) bank-group[17,19) row[19,33). The physical channel is channel-field XOR row[0,4). Frozen spec fns `decode_spec(a) -> DramCoord` (pub u64 fields row, bg, bank, ch, pc, col, byte), `encode_spec(c) -> u64` and `in_range(c)` are given. Implement exec `decode` and `encode` equal to them. Prove: decode_spec(a) is in range, encode_spec(decode_spec(a)) == a for a < 2^33, and decode_spec(encode_spec(c)) == c for in-range c. Prove `row_stride_spreads`: for a < 2^32 and distinct k1, k2 < 16, the addresses a + k1 * 2^19 and a + k2 * 2^19 (same column, consecutive rows) decode to different channels.
- **Constructs:** struct-valued spec fns, by (bit_vector) with struct fields unpacked into locals, (x + y) as u64 inside bit_vector, two-sided bijection
- **Notes:** Probed (r09b/r09c.rs): encode_spec(decode_spec(a)) == a is a one-line bit_vector proof. decode_spec(encode_spec(c)) == c by (bit_vector) fails with 'unsupported for bit-vector: ... Field', so the learner must unpack c.row..c.byte into locals and restate the encoding in the requires. That unpacking is the second construct. row_stride_spreads verifies with `(a + (k1 << 19u64)) as u64` inside the formula. Domain point for the card: without the XOR, a row-stride stream hits ONE channel (the guide can show the failing probe). Time lowered from 15-20 because bit_vector unfolds the frozen spec fns.

#### M206 · LRU recency list in a Vec

`lru_recency_list` · medium · 15-20 min

- **Spec:** `struct Lru { keys: Vec<u64>, cap: usize }` with `well_formed`: keys distinct (no_duplicates), keys.len() <= cap, cap >= 1. MRU is at index 0. Implement `access(&mut self, k) -> (ev: Option<u64>)`. On a hit at index i: the view becomes seq![k] + old.remove(i) and ev is None. On a miss with space: the view becomes seq![k] + old and ev is None. On a miss when full: ev is Some(old.last()) and the view becomes seq![k] + old.drop_last(). well_formed is preserved and cap is unchanged.
- **Constructs:** Vec::insert/remove/pop, Seq::remove/no_duplicates, search loop with not-found ==> absent, struct well_formed with &mut self + final(self)
- **Notes:** The spec fully determines the new view, so a trivial body fails. Trap: proving no_duplicates of seq![k] + old.remove(i) needs an assert forall over index pairs. This is the reference list that the hard age-counter problem refines and that the Mattson hard problem reasons about at spec level.

#### M207 · Write-back direct-mapped cache refines memory

`write_back_direct_mapped` · medium · 15-20 min

- **Spec:** Word-addressed memory `mem: Vec<u64>` of 1024 words sits behind a direct-mapped cache of 16 one-word lines (set = a % 16, tag = a / 16), stored as parallel Vecs `valid, dirty: Vec<bool>` and `tag, data: Vec<u64>`. The frozen view is `Seq::new(1024, |a| if valid[a%16] && tag[a%16] == a/16 { data[a%16] } else { mem[a] })`. well_formed (given) holds the lengths, tag < 64, and clean-means-clean: valid && !dirty ==> data == mem[tag*16 + set]. Implement `read(a) -> u64` (on a miss, write back a dirty victim, then fill) with ensures r == old view[a] and view unchanged, and `write(a, v)` (write-allocate; sets dirty) with ensures view == old view.update(a, v). Both preserve well_formed.
- **Constructs:** abstract view spec fn over parallel Vecs, refinement ensures, struct invariant with a cross-structure clause, =~= on Seq::new
- **Notes:** The SKELETON gives the clean-means-clean invariant (medium rule). Trap: after the victim write-back, the view is unchanged only because the victim's address maps to the same set and its data now equals mem. This needs an assert forall over a plus =~=. Parallel Vecs avoid Copy/Clone questions for a Line struct (unprobed).

#### M208 · Inclusive L2 with back-invalidation

`inclusive_l2_back_invalidation` · medium · 15-20 min

- **Spec:** L1 is 2-way set-associative with 4 sets, stored as `l1: Vec<Option<u64>>` (len 8; set s uses slots 2s and 2s+1) plus `l1_lru: Vec<bool>` (len 4; true means the victim is way 1). L2 is direct-mapped with 32 sets, stored as `l2: Vec<Option<u64>>` of line numbers. well_formed: every line in L1 slot 2s or 2s+1 satisfies x % 4 == s; every L2[s] == Some(x) has x % 32 == s; the two L1 ways of a set never hold the same line; and inclusion: every line in L1 is in L2 at L2[x % 32]. Implement `access(x) -> (back_inv: Option<u64>)`. back_inv == Some(v) exactly when old L2[x % 32] == Some(v), v != x, and v was in L1. Afterwards: x is in L2[x % 32] and in L1 set x % 4. On an L1 miss, x goes into an invalid way if there is one, else into the way named by l1_lru. The other way of set x % 4 keeps its old line unless that line is the back-invalidated v, in which case it becomes None. Every other L1 set and every other L2 set is unchanged, and well_formed holds.
- **Constructs:** cross-level inclusion invariant over two Vecs, Option match, frame conditions with forall, slot-index arithmetic 2s/2s+1
- **Notes:** RESHAPED: in the draft L1 was direct-mapped with 8 sets. Since x % 32 == v % 32 implies x % 8 == v % 8, the L2 victim always sat in the L1 slot that x overwrites, so back-invalidation was vacuous. With a 2-way L1, the victim can sit in the OTHER way, which is the real reason inclusive caches need back-invalidation. The fact x % 32 == v % 32 ==> x % 4 == v % 4 is automatic with literal moduli (probed in r11_easy.rs with 8), so the work is the inclusion and frame invariant. The frame conditions rule out 'flush everything'.

#### M209 · MSHR file merges misses

`mshr_merge` · medium · 15-20 min

- **Spec:** A miss-status holding register file of at most 8 entries is kept as parallel Vecs `lines: Vec<u64>` and `counts: Vec<u32>`. well_formed: equal lengths <= 8, lines distinct, 1 <= counts[i] <= 16. The view is a Map<u64, nat> from line to merged request count. `miss(line) -> MissResult` returns Merged if the line is present with count < 16 (its count becomes count + 1), Allocated if the line is absent and fewer than 8 entries exist (count 1), and otherwise Stall with the view unchanged. The result must be exactly the frozen case, and the view changes exactly as stated. `fill(line) -> u32` (requires line in the view's domain) returns view[line] and removes the line from the view.
- **Constructs:** Map view built from parallel Vecs, distinctness invariant, enum result tied to frozen cases, Vec::remove with index shifting
- **Notes:** Trap: after Vec::remove, showing the Map view =~= old.remove(line) needs distinctness and an explicit assert forall. The cap of 16 waiters makes u32 overflow impossible and gives the Stall case meaning (a full entry stalls even when slots are free).

#### M210 · Store buffer forwarding

`store_buffer_forwarding` · medium · 15-20 min

- **Spec:** A single core's store buffer `stores: Vec<(u64, u64)>` (address, value; oldest first) sits in front of `mem: Vec<u64>`, and every address in it is < mem.len(). The frozen spec `apply(m, s)` drains oldest first: apply(m.update(s[0].0, s[0].1), s.drop_first()). The view is apply(mem@, stores@). Implement `load(a) -> u64` (a < mem.len()), which scans youngest to oldest and falls back to mem, with ensures r == view[a]. Implement `store(a, v)`, which appends, with ensures view == old view.update(a, v). Implement `drain_one()` (requires nonempty), which writes the oldest store to mem and removes it, with ensures view unchanged and stores@ == old stores@.drop_first().
- **Constructs:** recursive spec over a Seq of tuples, induction lemma for apply on a pushed store, backward scan with a 'no younger match' invariant, Vec::remove(0)
- **Notes:** Lemmas needed: apply(m, s.push(x)) == apply(m, s).update(x.0, x.1), and 'no store to a in s ==> apply(m, s)[a] == m[a]', both by induction. drain is definitional because apply peels the oldest store. Single-thread view only: multi-core TSO reasoning belongs to Lean 12.

#### M211 · MSI snooping on a shared bus

`msi_snooping_bus` · medium · 15-20 min

- **Spec:** One cache line is shared by N <= 64 cores: `state: Vec<u8>` (0 = I, 1 = S, 2 = M), `copy: Vec<u64>`, `mem: u64`, and a Ghost<u64> `last` holding the most recently written value. The invariant (given in the SKELETON) has three parts. SWMR: at most one M, and if some core is M all others are I. Every S or M copy equals last. If no core is M, then mem == last. Implement `read(c) -> u64`: a miss downgrades an M owner to S with a write-back. It ensures r == last. Implement `write(c, v)`: it invalidates every other core in a loop. It ensures last == v, state[c] == M, and the invariant is preserved.
- **Constructs:** loop over a Vec of states with a per-index invariant, ghost value as data-value invariant, Vec::set, struct invariant across two Vecs
- **Notes:** Transitions are atomic (the bus serializes them) and there are no messages: the in-flight version is the directory hard problem. Plain struct, because the state_machine! macro is rejected under --no-cheating (re-probed). Trap: the invalidation loop invariant must also keep the not-yet-visited cores' S copies equal to the OLD last until last is updated at the end.

#### M212 · SECDED Hamming(8,4)

`secded_8_4` · medium · 10-15 min

- **Spec:** The learner writes the bodies of spec fns `enc(d: u8) -> u8` (meaningful for d < 16) and `dec(c: u8) -> Decoded`, with the frozen `enum Decoded { Clean(u8), Corrected(u8), DoubleError }`, plus exec `encode` and `decode` with ensures equal to them. Frozen theorems, for all d < 16 and i != j < 8: dec(enc(d)) == Clean(d); dec(enc(d) ^ (1u8 << i)) == Corrected(d); dec(enc(d) ^ (1u8 << i) ^ (1u8 << j)) == DoubleError.
- **Constructs:** learner-written spec fn bodies under frozen theorems, enum results, by (bit_vector) over unfolded spec fns, u8 shifts and XOR
- **Notes:** Probed (r04/r04b.rs): with positions 0 = overall parity, 1/2/4 = Hamming parity and 3/5/6/7 = data, each theorem is one bit_vector assert that unfolds enc/syn/par/data. The empty body fails. The work is DESIGNING the code: the three theorems force minimum distance 4, so a constant, identity or repetition encoder fails. If a learner simulation finishes in under 5 min, drop the time estimate to 5-10 but keep it medium for the code design. The general (72,64) code is the hard problem.

#### M213 · DRAM bank timing checker

`dram_bank_timing` · medium · 15-20 min

- **Spec:** Named JEDEC subset: one bank; commands ACT(row), RD, WR, PRE; tRCD = 14 (ACT to RD/WR), tRAS = 33 (ACT to PRE), tRP = 14 (PRE to ACT), tWR = 16 (WR to PRE). RD/WR are legal only while a row is open, ACT only while the bank is closed, and PRE only while a row is open. The frozen `legal_next(log, cmd, t)` is defined from recursive spec fns over the ghost log: `last_time(log, kind) -> Option<u64>` (None means no such command yet, and the constraint is then vacuous) and `open_row(log) -> Option<u64>`. `try_issue(&mut self, cmd, now) -> bool` (requires now >= the last logged time, now < 2^62) returns legal_next(old log, cmd, now), appends (cmd, now) to the log iff true, and runs in O(1) using cached fields.
- **Constructs:** Ghost<Seq<(Cmd, u64)>> log, recursive 'most recent' spec fns returning Option, invariant equating cached fields with spec fns of the log, iff-style result spec
- **Notes:** The iff spec rules out 'always reject'. The draft's open question is resolved: 'no prior command' is Option None in the spec (frozen here and in the modeling rules). The exec cache may use Option<u64> or a bool + u64 pair. Overflow: last + 33 fits because now < 2^62. Trap: the cached-field invariant must be re-proved for the pushed log by unfolding last_time once on log.push(x).

#### M214 · tRRD and tFAW with a ring of four

`tfaw_activation_ring` · medium · 15-20 min

- **Spec:** Rank-level ACT stream with named subset tRRD = 4 and tFAW = 16 cycles. The frozen `legal(acts: Seq<u64>)` says: nondecreasing; consecutive ACTs at least tRRD apart; acts[i] >= acts[i-4] + tFAW for i >= 4. The controller keeps the last 4 ACT times in `ring: Vec<u64>` (len 4) with `head` and `count`, plus a ghost log with legal(log) as invariant. `try_act(now) -> bool` (requires now >= last ACT, now < 2^62) returns legal(log.push(now)) and appends iff true.
- **Constructs:** ring buffer indexed (head + k) % 4 tied to the tail of a ghost Seq, constant-modulus index reasoning, iff result
- **Notes:** Invariant shape for the SKELETON: ring[(head + k) % 4] == log[log.len() - count + k] for k < count, and count == min(4, log.len()). The ring indexing resembles H04 (ring buffer), but the lesson here is the sliding-window legality check against a log tail. Only the 'i - 4' form is proved here. The windowed 'at most 4 ACTs in any tFAW window' theorem is a milestone of the hard rank-controller problem.

#### M215 · Round-robin refresh meets tREFW

`refresh_deadline` · medium · 10-15 min

- **Spec:** Named subset: 8 refresh bins, tREFI = 64 cycles, tREFW = 8 * tREFI = 512, no postponement. The controller has `ptr: usize` (< 8), `last_ref: u64`, and a ghost `last: Seq<int>` of each bin's last refresh time (all 0 at init, last_ref = 0). `refresh(&mut self, now)` (requires last_ref <= now <= last_ref + tREFI) refreshes bin ptr (last.update(ptr, now)), advances ptr to (ptr + 1) % 8 and sets last_ref = now. Prove `fresh(&self, now)` (requires last_ref <= now <= last_ref + tREFI): every bin b < 8 has now - last[b] <= tREFW.
- **Constructs:** ghost per-bin timestamps, modular round-robin invariant with constant multiples, deadline (safety) bound instead of liveness
- **Notes:** The SKELETON gives the invariant: for k < 8, last[(ptr + k) % 8] >= last_ref - (7 - k) * tREFI. Probed (r10_refresh.rs): with the invariant given, both refresh-preserves-inv and fresh still fail with empty bodies. The learner must re-index k -> k - 1 after ptr advances and pick k = (b - ptr + 8) % 8 in fresh. Liveness ('every bin is eventually refreshed') is deliberately not stated. JEDEC's postpone-up-to-8 rule is excluded by name.

#### M216 · FR-FCFS with a row-hit cap

`frfcfs_bounded_bypass` · medium · 15-20 min

- **Spec:** Frozen spec over S { q: Seq<(nat, u64)> (request id, row; oldest first), open: u64, streak: nat } with cap 4. `first_hit(q, row, i)` (recursive, the first index >= i with q[i].1 == row, else q.len()); `choice(s)` = first_hit(s.q, s.open, 0) if s.streak < 4 and that index is < q.len(), else 0; `pick(s)` removes q[choice], sets open to its row, and sets streak to streak + 1 if choice > 0, else 0; events `enum Ev { Arrive(nat, u64), Pick }`; and `bypasses(s, evs)` counts the Picks before the one that serves the current head (Arrive appends). Prove `bounded_bypass`: s.streak <= 4 ==> bypasses(s, evs) <= 4 - s.streak for every event sequence. Implement exec `pick(&mut self) -> usize` over `rows: Vec<u64>` and `ids: Vec<u64>` (parallel), `open_row`, `streak: u32` (requires nonempty, streak <= 4), with ensures result == choice(old view) and view == pick(old view).
- **Constructs:** recursive first-match spec + search loop with forall/exists ensures, induction over an event trace, fairness as a frozen counting spec fn
- **Notes:** RESHAPED. In the draft the learner maintained ghost head_bypassed themselves, so 'streak == head_bypassed <= 4' was trivial: set the ghost to streak. Now the fairness count is a frozen spec fn over arbitrary traces with arrivals. Probed (r13_frfcfs.rs): the empty proof fails, and a 6-line induction with a first_hit_bound helper verifies. Bounded bypass is the safety form of starvation freedom; no liveness. Trap: the head stays at index 0 when choice > 0 (remove(i), i > 0) and when a request arrives, which is why bypasses may keep counting against the same request.

#### H113 · General bit-field address mapper

`bitfield_address_mapper_general` · hard · 1-2 h

- **Spec:** A mapping is `widths: &Vec<u64>` (1 <= n <= 8 fields, each width >= 1, total = sum <= 63). off(k) is the sum of the widths before k (frozen recursive spec). `decode(a, widths) -> Vec<u64>` (requires a < pow2(total)) uses shifts and masks, with ensures fields.len() == n and fields[k] == (a / pow2(off(k))) % pow2(widths[k]). `encode(fields, widths) -> u64` (requires each field < pow2(its width)) has ensures r == enc_spec(fields, widths), where enc_spec is the sum over k of fields[k] * pow2(off(k)) (frozen recursive). Prove both spec round trips: enc_spec of the decoded fields is a, and decoding enc_spec(f) gives f.
- **Constructs:** loops over Vec with prefix-sum offsets, pow2 bounds as loop invariants, vstd::bits shift/mask lemmas, lemma_breakdown, lemma_pow2_adds, induction on the number of fields
- **Milestones:**
  1. lemma: a % pow2(o + w) == a % pow2(o) + ((a / pow2(o)) % pow2(w)) * pow2(o) (from lemma_breakdown and lemma_pow2_adds)
  2. lemma: enc_spec of the first k fields is < pow2(off(k)), and equals a % pow2(off(k)) when the fields come from decode(a)
  3. encode loop invariant: acc == enc_spec(fields.take(k)) and acc < pow2(off(k)), where the shift step equals multiplication by lemma_u64_shl_is_mul (call lemma_u64_pow2_no_overflow first)
  4. lemma: field k of decode(enc_spec(f)) == f[k], by dividing out the lower fields and taking the mod of the higher ones
- **Notes:** The general version of tag_index_offset_round_trip and of hbm_xor_channel_map without the XOR. The GOAL cites the HBM layout as an instance. Solution path: prove milestone 1 once, then both directions by induction on k. The exec loops only restate the spec through vstd::bits lemmas (shift = div, mask = mod via a (1 << w) - 1 helper as in r12_bits.rs, shl = mul). Use + rather than | in encode, so no bit-disjointness lemma is needed.

#### H114 · LRU has no Belady anomaly

`lru_no_belady_anomaly` · hard · 1-2 h

- **Spec:** Frozen spec: `erase(s, x)` (recursive, removes x), `trunc(s, c)` (first min(c, len) elements), `lru_step(s, x, c) = trunc(seq![x] + erase(s, x), c)`, `lru_run(t, c)` (from the empty state) and `hits(t, c)` (the number of accesses already resident). Prove Mattson's inclusion property: for c >= 1 and every trace t, lru_run(t, c) == trunc(lru_run(t, c + 1), c). Corollary: hits(t, c) <= hits(t, c + 1).
- **Constructs:** induction over traces with a generalized start state, lemmas about erase/trunc commuting, no_duplicates preservation, counting spec fn monotonicity
- **Milestones:**
  1. lemma: lru_step preserves no_duplicates and length <= c
  2. lemma (erase/trunc), for distinct s: if x is in trunc(s, c), then erase(trunc(s, c), x) == trunc(erase(s, x), c - 1); otherwise erase(trunc(s, c), x) == trunc(erase(s, x), c)
  3. lemma: for any distinct state S, lru_step(trunc(S, c), x, c) == trunc(lru_step(S, x, c + 1), c)
  4. generalized run lemma from arbitrary start states S_small == trunc(S_big, c). hits is monotone because a hit in the small state lies in its prefix of the big state
- **Notes:** Pairs with the easy FIFO anomaly: a counterexample by compute versus a theorem for all traces. The milestones were checked by hand: both cases of milestone 3 reduce to trunc(seq![x] + erase(S, x), c). Solution path: milestone 2 by induction on s (cases on x's position), milestone 3 from 2 by hit/miss cases, then run and hits by induction on t, generalized over the start states. Use the frozen recursive erase, not Seq::filter (opaque) or remove_value.

#### H115 · Age-counter LRU refines the recency list

`lru_age_counters` · hard · 45-90 min

- **Spec:** A W-way set (2 <= W <= 16) keeps hardware age counters `ages: Vec<u8>` (len W) and a ghost recency list `rec: Seq<u8>` (MRU first). well_formed: rec is a permutation of 0..W (len W, no_duplicates, all < W) and ages[rec[k]] == k for all k < W. `access(w)` (w < W) increments every age smaller than ages[w] and sets ages[w] = 0, with ensures rec == seq![w] + old rec.remove(old ages[w]) and well_formed preserved. `victim() -> u8` scans for the way with age W - 1, with ensures result == rec.last().
- **Constructs:** ghost permutation refinement, loop over ways with a mixed old/new invariant, Seq::remove index shifting, existence of the max-age way from the permutation
- **Milestones:**
  1. lemma: with p = old ages[w], the new list has new[0] == w, new[k+1] == old[k] for k < p, and new[k] == old[k] for k > p
  2. loop invariant for access: visited ways v have ages[v] == new position of v; unvisited ways keep their old ages
  3. lemma: well_formed implies ages[rec.last()] == W - 1 and no other way has age W - 1 (from the permutation)
- **Notes:** The real hardware encoding of true LRU (per-way age counters), as opposed to lru_recency_list, which manipulates the list directly. Solution path: state each way's new position as a spec fn of its old age (0 if it is w, +1 if smaller, unchanged if larger), prove the loop builds exactly that, then check ages[new[k]] == k with milestone 1. Updating rec is a single ghost assignment. The proof is in showing ages matches it.

#### H116 · Two-way write-back cache with flush

`two_way_write_back_cache` · hard · 1-2 h

- **Spec:** 256 words of memory sit behind a 2-way set-associative cache with 8 sets of one-word lines (set = a % 8, tag = a / 8). Each way has parallel Vecs valid, dirty, tag and data, and each set has a 1-bit LRU. The frozen view overlays the hitting line (if any) on mem. The learner writes well_formed, which must at least make the view well defined: the two valid ways of a set never hold the same tag, and clean valid lines equal memory. `read(a)` and `write(a, v)` (write-allocate; on a miss, write back a dirty LRU victim) refine the view as in the direct-mapped medium and update the set's LRU bit to point at the other way. `flush_all()` writes back every dirty line, with ensures mem@ == old view, no line dirty, and view unchanged.
- **Constructs:** learner-written well_formed, associativity (distinct-tags invariant), victim selection, flush loop over sets with a prefix invariant, view lemmas
- **Milestones:**
  1. lemma: with distinct tags in a set, at most one way hits a, so the overlay is unambiguous
  2. lemma: writing back a dirty victim and then invalidating it preserves the view
  3. lemma: filling a way with mem's value for a missed address preserves the view and the distinct-tags invariant
  4. flush loop invariant: for sets < i, every line is clean and mem agrees with the old view on addresses of those sets; mem is unchanged on the others
- **Notes:** Extends write_back_direct_mapped with associativity, LRU victim choice and flush. Here the learner finds the invariant (hard rule). Solution path: prove milestones 2-3 as standalone lemmas on spec state, then read/write are case splits (hit/miss × victim dirty/clean), and flush is one loop with milestone 4.

#### H117 · SECDED (72,64) decoder

`secded_72_64` · hard · 1-2 h

- **Spec:** A codeword is a `Vec<bool>` of length 72. Frozen spec fns: `syn(c)` is the XOR of the positions (as u64) of the set bits, `par(c)` is the XOR of all bits, `codeword(c)` means len 72 with syn == 0 and par == false (position 0 is the overall parity and contributes 0 to syn), and `dec_spec(c)` is Clean if syn == 0 and !par, Corrected(syn) if par, else DoubleError. Implement exec `decode(c: &Vec<bool>) -> Decoded` as one loop computing syn and par, with ensures r == dec_spec(c@). Prove, for a codeword w and p != q < 72: dec_spec(w) == Clean; dec_spec(flip(w, p)) == Corrected(p), and flipping p back gives w; dec_spec(flip(flip(w, p), q)) == DoubleError.
- **Constructs:** XOR fold over Seq<bool>, induction lemma on update, bit_vector facts about XOR of distinct small values, exec loop with subrange invariant, Seq extensionality
- **Milestones:**
  1. lemma flip_syn: syn(c.update(p, !c[p])) == syn(c) ^ (p as u64) for p < c.len() <= 128
  2. lemma flip_par: par(c.update(p, !c[p])) == !par(c)
  3. lemma: p != q < 128 implies (p as u64) ^ (q as u64) != 0 (bit_vector)
  4. decode loop invariant: s == syn(c@.subrange(0, i)) and b == par(c@.subrange(0, i))
- **Notes:** Probed: flip_syn by induction plus the exec syndrome loop verify (p08_syndrome.rs, re-run at --rlimit 10: 6 verified), so the hardest part is known to fit. The statement now freezes dec_spec, so the theorems are spec-level and decode only has to match it. (72,64) is the named DIMM ECC instance: 64 data bits at the non-power-of-two positions 3..71, Hamming parity at 1, 2, 4, ..., 64, overall parity at 0. The encoder is left out to stay within 2 h (open question). Solution path: milestones 1-2, then the three theorems are two or three lines each; then the loop.

#### H118 · DRAM rank controller and the tFAW window

`dram_rank_controller_tfaw_window` · hard · 1-2 h

- **Spec:** Named subset: one rank of 4 banks. Per bank there are ACT/RD/WR/PRE with tRCD, tRAS, tRP and tWR as in dram_bank_timing. Rank-wide constraints are tRRD = 4 and tFAW = 16 between ACTs of any banks, and tCCD = 4 between RD/WR of any banks. The frozen `legal_next(log, bank, cmd, t)` is over a ghost log of (bank, cmd, time), with Option-valued 'most recent' spec fns as in the bank medium. `try_issue(bank, cmd, now) -> bool` (requires now >= last logged time, now < 2^62) returns legal_next, appends iff true, and runs in O(1) with per-bank cached timestamps and a 4-entry ACT ring. Prove `window_bound`: for any log reachable by legal appends and any t, the number of ACTs with time in [t, t + tFAW) is at most 4 (frozen count spec fn).
- **Constructs:** per-bank state as spec fns of a filtered log, composing per-bank and rank invariants, counting spec fn over a sorted Seq, contradiction from five indices
- **Milestones:**
  1. lemma: per-bank cached fields equal the spec fns of the log restricted to that bank, and are preserved when another bank issues
  2. lemma: in a legal log the ACT times are nondecreasing, and acts[j] >= acts[i] + tFAW whenever i + 4 <= j
  3. lemma: in a nondecreasing Seq, the elements in [t, t + w) form a contiguous index range, so the count equals its length
  4. window_bound from the previous two: a range of length 5 would contain i and i + 4 less than tFAW apart
- **Notes:** Builds on dram_bank_timing and tfaw_activation_ring. The new parts are the multi-bank composition and the window theorem. Solution path: reuse the medium invariants per bank, prove milestone 2 by induction on j - i, milestone 3 by induction on the sequence, then conclude. If the learner simulation goes past 2 h, drop tCCD first (named in the GOAL as optional to cut at authoring time, not at solve time).

#### H119 · Directory MSI with in-flight invalidations

`directory_msi_invalidations` · hard · 1-2 h

- **Spec:** Three caches share one line, with a directory (owner, or a sharer set; at most one pending GetM requester; the set of acks received) and a network Set<Msg> of Inv(core) and Ack(core). Messages may be lost and reordered but never duplicated, and steps are atomic. The frozen init and next cover: GetS (blocked while a GetM is pending; if there is an owner, it downgrades to S atomically, writing back to memory); GetM (records the requester and sends Inv to every other sharer or owner); receive Inv (an M copy first writes back to memory atomically; the core goes I and sends Ack); receive Ack (added to the ack set); grant M when all acks are in (the data comes from memory); write by the M holder (updates the copy and ghost last); and evict (an M copy writes back atomically). The learner writes `spec fn inv(s)` and proves init ==> inv, inv && next ==> inv', and inv ==> safety, where safety is SWMR plus 'every readable (S or M) copy equals the ghost last written value'.
- **Constructs:** spec-level protocol state machine with structs, Set-of-messages network, learner-found inductive invariant, case split over transitions
- **Milestones:**
  1. invariant clause: an Inv(c) or Ack(c) in flight, or c in the ack set, implies a GetM is pending and c is not the requester
  2. invariant clause: while a GetM is pending, the requester is not M, and any core that is still S or M is a directory sharer or owner whose Ack has not been received
  3. invariant clause: if no core is M, memory == last; a core in S holds last
  4. lemma: inv implies safety (SWMR + data value) without the message clauses
- **Notes:** The hard counterpart of msi_snooping_bus: the learner must find the invariant that relates messages to directory state (hard rule). It uses plain structs and spec fns because state_machine! is rejected under --no-cheating (re-probed). The GetS/owner downgrade and the M write-backs are frozen as atomic, so data travels only through memory, which keeps the problem within 2 h. Solution path: write inv as the conjunction of the milestone clauses and prove each transition in its own lemma (about 8 lemmas, mostly automatic once inv is right). Loss is harmless for safety: a lost Inv or Ack only blocks the grant.

**Features checked at the pin:**

| Feature | OK | Evidence |
|---|---|---|
| by (bit_vector) UNFOLDS open non-recursive spec fns (corrects the draft's claim that definitions must be inlined) | yes | r04b.rs: with `pub open spec fn enc/syn/par/data` (shift/xor/mask bodies), `assert(syn(e) == i && par(e) == 1 && data(e ^ (1u8 << syn(e))) == d) by (bit_vector) requires d < 16, i < 8, e == enc(d) ^ (1u8 << i);` and the clean and double-flip analogues: 6 verified, 0 errors, 0.4 s. r06_plru_bv.rs: plain `spec fn victim/touch` with if-else chains used directly inside by (bit_vector): verified. |
| struct field access inside by (bit_vector) | **no** | r09_hbm_struct.rs: `assert(decode_spec(encode_spec(c)) == c) by (bit_vector) requires in_range(c)` -> 'error: unsupported for bit-vector: expression conversion UnaryOpr(Field(... field: "row" ...))'. Workaround that verified (r09c.rs): unpack c.row..c.byte into u64 locals and restate encode_spec(c) as an expression over them in the requires. Projection of a struct built inside the formula is fine: `encode_spec(decode_spec(a)) == a` by (bit_vector) verified (r09b.rs). |
| (a + (k << 19u64)) as u64 inside by (bit_vector) | yes | r09b.rs stride_plus_bv: `decode_spec((a + (k1 << 19u64)) as u64).ch != decode_spec((a + (k2 << 19u64)) as u64).ch` by (bit_vector) requires a < 2^32, k1,k2 < 16, k1 != k2: verified. Without the cast the draft's probe reports 'no method named spec_shr found for int'. |
| tree-PLRU 4-way properties are one-line bit_vector proofs (retier evidence) | yes | r06_plru_bv.rs: protects_two (victim(touch(touch(s,w1),w2)) != w1 and != w2), high_bits (touch(s,w) >> 3 == s >> 3) and the not-LRU witness s=0,w1=0,w2=1,w3=2 are each one `assert(...) by (bit_vector)`: 6 verified, 0.4 s. The draft's four-assert touch_facts lemma is unnecessary, so the problem is easy. |
| state_machine! macro (verus_state_machines_macros) under --no-cheating | **no** | Re-ran p04_sm.rs: with --no-cheating 'error: external_body/assume_specification not allowed with --no-cheating' at `state_machine!{ Msi3 {`; without --no-cheating 3 verified. Confirmed unusable. |
| Seq::contains inside by (compute_only) | **no** | Re-ran p03b_fifo_contains.rs under a 60 s perl alarm: killed after 60.1 s with no result. p03_fifo.rs (own recursive `mem`) gives 3 verified in 0.3 s. Confirmed. |
| by (compute_only) FIFO Belady simulation | yes | p03_fifo.rs re-run: fifo_faults(seq![1nat,2,3,4,1,2,5,1,2,3,4,5], 3, seq![]) == 9 and == 10 for 4 frames: 3 verified, 0 errors. |
| vstd::bits exec split with shifts and masks (tag/index/offset) | yes | r12_bits.rs: `use vstd::bits::*; use vstd::arithmetic::power2::*;` exec `fn mask(n) -> m ensures m == low_bits_mask(n as nat)` with body (1u64 << n) - 1 and proof { lemma_u64_pow2_no_overflow(n as nat); lemma_pow2_pos(n as nat); lemma_u64_shl_is_mul(1u64, n); } verifies. Calling shl_is_mul first fails its precondition. split(a, ob, ib) with ensures in pow2 div/mod via lemma_u64_shr_is_div(a, (ob + ib) as u64) (shift argument is u64: E0308 without the cast) and lemma_u64_low_bits_mask_is_mod: 2 verified. low_bits_mask in exec code fails ('nat and int can only be used in ghost code'). |
| vstd power2/div_mod/mul lemma names | yes | p11_names.rs re-run: 1 verified, 0 errors (lemma_pow2_adds, lemma_pow2_pos, lemma_breakdown, lemma_div_denominator, lemma_mod_bound, lemma_fundamental_div_mod, lemma2_to64, lemma_pow2_strictly_increases, lemma_mul_inequality). |
| SECDED(8,4) with learner-written spec enc/dec is not automatic | yes | r04_secded_full.rs: `proof fn t_clean_empty(d) requires d < 16 ensures dec(enc(d)) == Decoded::Clean(d) { }` fails (postcondition not satisfied). The double-flip theorem verifies with one bit_vector assert. |
| general Hamming syndrome over Seq<bool>: flip lemma by induction + exec loop | yes | p08_syndrome.rs re-run at --rlimit 10: 6 verified, 0 errors. |
| Seq/Vec API for recency lists; final(self) in &mut self ensures; #[verifier::type_invariant] | yes | p05_lru.rs re-run: 5 verified, 0 errors (Seq index_of/remove/insert, Vec remove/insert/pop/set, final(self).view(), and the type_invariant variant with use_type_invariant in a mod with private fields). Draft finding kept: v.swap is unsupported. |
| refresh round-robin deadline is not automatic even with the invariant given | yes | r10_refresh.rs: inv `forall k < 8, last@[(ptr + k) % 8] >= last_ref - (7 - k) * 64` given; refresh preserving inv and fresh(now) proving now - last@[b] <= 512, both with empty bodies: 0 verified, 2 errors (postcondition not satisfied). |
| FR-FCFS bounded-bypass with a frozen bypasses spec fn (reshape) | yes | r13_frfcfs.rs: recursive first_hit/choice/pick/bypasses over Seq<(nat, u64)> and enum Ev { Arrive, Pick }. Empty proof of bypasses(s, evs) <= 4 - s.streak fails. A 6-line induction with a first_hit_bound helper verifies (4 verified). |
| literal-modulus facts and easy warm-ups | yes | r11_easy.rs: `proof fn incl(x: u64, s: int) requires x % 32 == s ensures x % 8 == s % 8 { }` verifies. same_line with `assert(((a ^ b) < 64) == (a / 64 == b / 64)) by (bit_vector)` verifies. is_hit via shifts failed until a >> 12 == a / 4096 was also linked; a division-based body is the intended easy path. |
| non-power-of-two (6-channel) interleaving (dropped) | yes | p10_six.rs re-run at --rlimit 10: 2 verified, 1 rlimit-exceeded error (the draft reported it verified, probably at another rlimit). Either way it is dropped as arithmetic in disguise: the ch_of(join) direction is assert(true). |

**Open questions for the topic pilot:**

- Mediums total 13 against a target of about 12. Each teaches something different. If the topic runs long, cut store_buffer_forwarding first (single-thread forwarding sits close to Lean 12's TSO material), then mshr_merge.
- secded_72_64: should the encoder be in the frozen spec? A neat path exists: place the data, compute the syndrome s, and flip parity position 2^k for each set bit k of s, so flip_syn gives syn == 0. It probably adds 30-45 min and would push past 2 h. An alternative is a separate medium 'SECDED (72,64) encoder' that reuses the decoder's flip_syn as a given lemma.
- Timing constants are frozen literals (tRCD = 14, tRP = 14, tRAS = 33, tWR = 16, tRRD = 4, tFAW = 16, tCCD = 4, tREFI = 64). The recommendation is to keep literals (linear arithmetic, short specs). Struct-field parameters with stated bounds would only matter for a future general version.
- The tier claims for secded_8_4 and hbm_xor_channel_map rest on probes showing that by (bit_vector) unfolds the frozen spec fns. Both stay medium because of code design (SECDED) and struct unpacking (HBM). If a learner simulation finishes either in under 5 min, move it to easy.
- If the repo ever allows state_machine!/tokenized_state_machine! under a relaxed flag, msi_snooping_bus and directory_msi_invalidations would be natural places for them. For now they use plain structs.
- Confirm that another Verus topic (or M16/M30) owns the #[verifier::type_invariant] lesson. This topic uses well_formed spec fns throughout.
- CLOCK/second-chance, TLB shootdown, victim caches and non-power-of-two interleaving were left out (Dafny 17 covers CLOCK, Verus 12 covers TLBs, and 6-channel div/mod is arithmetic in disguise). A general-W tree-PLRU over a heap-indexed Vec<bool> (exec victim/touch loops with pow2 node arithmetic) could replace the retiered 4-way medium if the topic wants a second replacement-policy medium. It is unprobed.

<details><summary>Reviewer's changes to the draft</summary>

- Corrected a false feature claim: by (bit_vector) DOES unfold open, non-recursive spec fns (r04b.rs, r06_plru_bv.rs). Added the real limitation found by probe: struct field access on a variable is unsupported in bit_vector (r09_hbm_struct.rs), so fields must be unpacked into locals. Rewrote that modeling rule and the affected card notes (same_line, PLRU, SECDED8, HBM).
- Retiered tree_plru_protects_two from medium to easy: each property, including the not-LRU witness, is a single bit_vector assert over the frozen spec fns (probed, 0.4 s). Dropped its 'victim(touch(s,w)) != w' part (implied by (a)) and the exec victim, which added no lesson.
- Reshaped inclusive_l2_back_invalidation: with a direct-mapped 8-set L1 and a 32-set L2, the L2 victim always sits in the L1 slot that x overwrites (x % 32 == v % 32 implies x % 8 == v % 8), so back-invalidation was vacuous. L1 is now 2-way with 4 sets and an LRU bit, so the victim can sit in the other way, and the frame condition says exactly what survives.
- Reshaped frfcfs_bounded_bypass: the draft's learner-maintained ghost head_bypassed made 'streak == head_bypassed <= 4' trivial. Fairness is now a frozen recursive bypasses(s, evs) over arbitrary traces with arrivals, and the exec pick must equal the frozen choice. Probed: empty proof fails, a 6-line induction verifies (r13_frfcfs.rs).
- secded_72_64: froze dec_spec and stated the theorems about it, since proof fns cannot call the exec decode. decode only has to match dec_spec.
- dram_bank_timing and the rank controller: resolved the open question by freezing 'no prior command' as Option<u64> = None (constraint vacuous). Added 'PRE only while a row is open'. Added the same convention to the modeling rules.
- directory_msi_invalidations: froze the missing data-path choices (GetS blocked while a GetM is pending, owner downgrade atomic with write-back, M write-back on Inv and evict atomic, grant data from memory). Adjusted the milestone clauses to match.
- hbm_xor_channel_map: time 15-20 -> 10-15 min, because encode(decode(a)) is a one-liner. The struct-unpacking step is named as the second construct.
- secded_8_4: time 15-20 -> 10-15 min. The note says the proofs are one-liners and the work is designing a distance-4 code.
- tag_index_offset_round_trip: added the probed exec traps (low_bits_mask is spec-only, so compute (1 << n) - 1; call lemma_u64_pow2_no_overflow before lemma_u64_shl_is_mul; lemma_u64_shr_is_div takes a u64 shift).
- refresh_deadline: time 15-20 -> 10-15 min, after a probe showed both obligations still fail with the invariant given (the medium is honest but short). The state update is now explicit in the statement.
- two_way_write_back_cache: the statement now says how the LRU bit is updated. bitfield_address_mapper_general: encode uses + to avoid a bit-disjointness lemma.
- Re-verified the draft's probes at --rlimit 10. Confirmed: state_machine! is rejected under --no-cheating, Seq::contains under compute_only runs past 60 s, and p02/p05/p08/p11 verify. p10_six hits rlimit at 10, but it was dropped anyway. Removed the draft's p07 double-flip evidence: that probe's double_flip fails because its outer requires lacks the codeword facts. It is replaced by r04b.
- Duplicate check against verus/INDEX.md: no overlaps. tfaw_activation_ring's ring indexing resembles H04, but its lesson is window legality (noted on the card). fifo_belady_anomaly reuses E35's compute construct for a new domain fact (noted). Mediums are now 13, easies 4, hards 7.

</details>
