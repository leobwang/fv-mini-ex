# Verus 19 · GPU kernels (modeled)

Catalog section for `verus/medium|hard/19_gpu_kernels/` (warm-ups in `verus/easy/`). Part of `plan/BUILD_SPEC.md`; index and change log in [`../verus.md`](../verus.md). Source: catalog run, reviewed.

## Topic conventions

**Topic conventions (verus 19, fixed by the pilot E136, E137, E138, E139, M229. Learner on M229: solved in 2 verifier runs with no hints, in about 10-15 min, which matches the card. Run 2 tested 3 of the SKELETON's checkpoints, and all 3 matched.)**

- **Frozen vocabulary. Later problems copy these verbatim and do not redefine them.**
  - **Launch (M229):** `pub open spec fn gid(b: int, t: int, bd: int) -> int { b * bd + t }` and `pub open spec fn cdiv(n: int, bd: int) -> int { (n + bd - 1) / bd }`. The block comes first, the thread second, and the product is written `b * bd`.
  - **Warp ids (E137):** `warp = tid >> 5`, `lane = tid & 31`, with `tid: u32`. A pair is returned as `(warp, lane)`.
  - **Masked load (E136):** `r == if offs < n { x[offs as int] } else { other }` with `requires n <= x.len()`. The mask is always `offs < n` and never `offs < x.len()`.
  - **mma accumulator layout (E138):** `crow(lane, i) = lane / 4 + 8 * (i / 2)`, `ccol(lane, i) = 2 * (lane % 4) + i % 2`. Pairs are ordered `(lane, register)`. M238 reuses these.
  - **Coalescing (E139):** `sector(x) = x / 32`, and `touches(base, e, s) = exists|x| base <= x < base + 32 * e && #[trigger] sector(x) == s`. Lane `l` reads `e` bytes at `base + l * e`.
- **State machine, channel, crash and leakage models.** The pilot used none of them: all five problems are pure fns or proof fns over `int`.
  - The first exec launch, M230, fixes the `mod gmem` `Buf` exactly as the Modeling rules give it: `data()`/`writes()` are closed, `wf` is open, and `store` increments `writes[i]`. Later launches copy M230.
  - Ownership (M229 `lemma_unique`) and write-once (`writes[k] == 1`) are separate facts. Cards cite M229 for the first and M230 for the second.
  - The catalog's write-counter rule replaces §13's GPUVerify reduction lemma. If a problem does state that lemma, its proof goes after END SPEC, already verified.
  - H133 freezes only `init`, `next` and `safe`.
  - There is no crash model, no leakage model, no `state_machine!`, and there are no real threads.
- **Layout:**
  - The header is `// ID | Title | time | constructs`, and the time equals the catalog's Time column.
  - The GOAL opens with `Model: <named source subset>` and states the fixed instance (warp = 32, sector = 32 bytes, and so on).
  - An optional `// BANNED:` line comes next, mirrored in `specs.json` `banned`.
  - Then the GUIDE block: "Entries R1–Rn and worked combinations W1–Wk".
  - `use vstd::prelude::*;` comes first. Then one `use vstd::arithmetic::{div_mod,mul}::{…}` line per module, listing exactly the lemmas used, all outside `verus!`. The guide repeats the same `use` lines.
  - Shared spec fns sit in their own `// BEGIN SPEC`/`// END SPEC` block at the top.
  - Each fn gets `/* SKELETON · <fn> */`, then BEGIN SPEC, a `// MODELS: <source>: <code line>` comment directly above each frozen spec fn or kernel fn, the signature, and END SPEC. The body is an empty `{ }` (proof) or a failing stub such as `0 // TODO` or `(0, 0) // TODO`.
  - HINTS H1–H3 go after the macro, and H3 is the full answer. The solution adds only the bodies and optional `// WHY:` lines.
- **Naming:**
  - Easy problems use plain `spec fn`. Mediums and hards use `pub open spec fn`.
  - Proof fns are `lemma_<fact>` (`lemma_gid_bound`, `lemma_covered`, `lemma_unique`, `lemma_sector_touched`).
  - Parameter names are fixed: `b t bd g n i` for launches, `lane i` for fragments, `base e s x` for bytes and sectors, `offs n other` for masked loads.
  - Every value is `int` in specs. Exec code uses u32/usize/i32 with overflow checks on, and every size bound is a frozen `requires`.
- **SKELETONs:**
  - Write numbered steps with entry tags (R/W) right-aligned. Where a goal has an opaque product, open with a short "why it holds" line (`(b + 1) * bd <= g * bd`).
  - End with `Checkpoints.`, giving the exact Verus string and the clause it points at, plus "Try a checkpoint on a copy: `tools/check-file <copy>`".
  - **Run every checkpoint you state.** The learner tested only 3 of the 6 checkpoints M229 states. None of these were tested: `lemma_gid_bound` with only the distributive call, `lemma_covered` without step 2, and `lemma_covered` without step 3.
- **Guide placeholders.** The guide never uses the exercise's own objects.
  - E136: a `Vec<u8>` table whose first `k` entries are filled, and a `u32` with a soft and a hard cap.
  - E137: groups of 8 threads (`x >> 3`, `x & 7`), and a 16x16 block (`t >> 4`, `t & 15`).
  - E138: the B operand of mma.m16n8k8 (`brow`, `bcol`).
  - E139: blocks of 128 threads, `block_of(t) = t / 128`.
  - M229: memory pages, `page_start(p, s) = p * s`.
  - Later guides pick sibling objects: pages, framebuffer rows, other mma operands or shapes, other bank or sector widths. They never use `gid`, `sector`, 32-lane warps or the exercise's own layout.
- **Measured facts, arithmetic:**
  - `/` and `%` by a literal are automatic, including reading a digit back (`(4q + t) / 4 == q` given `0 <= t < 4`). E138 needs no proof lines at all.
  - With a variable `bd`, Verus knows only `0 <= a % d < d`. Every other fact is a vstd lemma.
  - After `lemma_fundamental_div_mod(i, bd)` (which gives `bd * (i / bd)`), Verus does not match that with `(i / bd) * bd`, so call `lemma_mul_is_commutative(bd, i / bd)`.
  - `lemma_fundamental_div_mod_converse(x, d, q, r)` needs `x == q * d + r`, which is already in `gid`'s order.
  - `lemma_mul_inequality(x, y, z)` gives `x * z <= y * z`.
  - `lemma_mul_is_distributive_add_other_way(x, y, z)` gives `(y + z) * x == y * x + z * x`.
  - `x + d <= y` gives `x / d < y / d` via `lemma_div_plus_one(x, d)` followed by `lemma_div_is_ordered(d + x, y, d)`.
  - One `nonlinear_arith` call closes each M229 lemma, so ban `nonlinear_arith, nonlinear` wherever the named lemmas are the lesson.
- **Measured facts, bit_vector:** one bridge per operation is enough (`assert(tid >> 5 == tid / 32) by (bit_vector);`, then the same for `&`). After that the rest is linear. The bit-vector solver sees only the assert's own `requires`.
- **Measured facts, exists:**
  - Verus never invents a witness. The witness assert must mention the body's `#[trigger]` term (`gid(i / bd, i % bd, bd)`, `sector(base)`).
  - A trigger term that already appears in a frozen `requires` counts as a candidate. That is why E139's `requires` spells out `base / 32` rather than `sector(base)`. Keep that discipline, or the witness step goes away.
  - For a missing witness Verus reports "postcondition not satisfied" on the exists. A wrong witness shows up as "assertion failed" on its own assert.
- **Measured facts, error reporting:**
  - Verus can stop early ("not all errors may have been reported") and mark a false clause ✔ (E138 W1). Never list a checkpoint clause you have not seen fail.
  - The ✔/✘ tree writes every parameter as `old(x)`, even by-value ones.
- **Learner feedback on M229:** nothing was misleading or missing. But the SKELETON and cheatsheet named almost every call with its arguments, so the exercise became "careful argument substitution". The only real thinking step was turning `i < n` into `bd + i <= n + bd - 1`.
  - In later mediums the SKELETON names the lemma and the fact it yields. It should leave out the argument tuple at least where choosing the arguments is the lesson.
  - The cheatsheet's W rows show the pattern on guide objects, never the exact exercise instantiation.


**Scope:** Verus topic 19 teaches how to verify GPU kernels written as index functions and small spec-level machines. It covers grid and thread coverage (each element exactly once), masked loads, int8/int32 accumulator overflow, split-K partitions, warp-request sectors, shared-memory bank conflicts and swizzles, MMA fragment layouts, warp-shuffle reductions and scans, stream-compaction scatter, and one cp.async pipeline safety model. Boundary with topic 17 (memory hierarchy): global and shared memory appear only as kernel-visible byte-to-sector and word-to-bank maps, with no caches, DRAM timing or LRU. Boundary with topic 08 (concurrency): threads are never real Verus threads. A launch is a sequential simulation whose write-disjointness is proved through frozen write counters, warp intrinsics are lockstep pure functions on Seq, and liveness is out of scope.

**Libraries and features:** vstd::prelude::*. From vstd::arithmetic::div_mod: lemma_fundamental_div_mod, lemma_fundamental_div_mod_converse, lemma_div_pos_is_pos, lemma_mod_bound, lemma_mod_mod, lemma_add_mod_noop, lemma_mul_mod_noop_right, lemma_mod_multiples_basic, lemma_mod_multiples_vanish, lemma_mod_add_multiples_vanish, lemma_div_multiples_vanish, lemma_div_multiples_vanish_fancy, lemma_div_is_ordered, lemma_div_plus_one, lemma_div_by_multiple. From vstd::arithmetic::mul: lemma_mul_inequality, lemma_mul_strict_inequality, lemma_mul_is_distributive_add, lemma_mul_is_commutative. Language features: by (bit_vector) with requires (&, >>, ^, % on u32, plus casts from int); by (nonlinear_arith) requires; Ghost<Seq<nat>> and let ghost; Seq::new/update/subrange/drop_last/push; reveal(Seq::filter); #![trigger] multi-triggers; a module-private struct with closed spec accessors and an OPEN wf; spec enums and structs with struct-update syntax; recursive spec fns with decreases; Vec<i8>/Vec<u32>/Vec<i32>/Vec<Vec<i32>> exec code with overflow checks; split spec regions that freeze a kernel body around editable invariant and proof slots (DESIGN section 5). Not needed: tokenized state machines, atomics, PCell/PPtr, threads, type_invariant. `global size_of usize` is unusable here (rejected under --no-cheating).

**Modeling rules** (every problem in this topic states these):

- Every spec fn or frozen kernel body that models kernel code carries a comment `// MODELS: <source>: <line>` naming the CUDA sample, NVIDIA blog kernel, Triton tutorial line, CUTLASS/CuTe functor or PTX ISA table it re-expresses. Never write the two spec-marker words inside such comments.
- Index functions are `int` spec fns. Exec code uses u32/usize/u64/i32 with Verus overflow checks on. Every size bound is a frozen `requires` (a.len() == m*k, K <= 133144, m + 16 <= usize::MAX, ...). usize width is NOT assumed: `global size_of usize == 8` is rejected under --no-cheating, so usize headroom must come from requires or from Vec lengths. Division and modulus by a literal are linear and automatic. By a variable they need the vstd div_mod lemmas.
- Fixed instances unless the statement says otherwise: warp = 32 lanes, 1D block = 128 threads, 2D block = 16x16, BLOCK_K = 32, Triton tile 4x4, mma shape m16n8k16, cp.async STAGES = 3. General parameters (blockDim bd, stride, GROUP_SIZE_M, M, N, K, split count S) appear only where an entry names them.
- A kernel launch is a sequential simulation: nested loops over (block, thread) in row-major program order. Running threads in sequence equals any parallel schedule only because per-element writes are disjoint, and problems that claim it PROVE disjointness. Every global store goes through the frozen `mod gmem { pub struct Buf { data: Vec<i32>, writes: Ghost<Seq<nat>> } }`. Its fields are private, `data()` and `writes()` are `pub closed spec fn`, `wf()` is `pub open spec fn wf(&self) -> bool { self.data().len() == self.writes().len() }`, and `store(&mut self, i, x)` updates data[i] and increments writes[i]. 'Exactly once' means writes[k] == 1 for every k in range. The whole module, bodies included, sits in a spec region.
- Where the launch structure is the lesson (vectorAdd, 2D ragged tiling, the fragment store, the K-loop), the kernel BODY is frozen: its loops, index arithmetic, mask test and store call sit in split spec regions (DESIGN section 5), and editable slots are left for `invariant` lines and `proof { }` blocks. Without this, a flat row-major loop satisfies the same ensures and turns the problem into an easier one. Elsewhere, per-step helpers carry frozen contracts, or the kernel is given as frozen spec index functions and the learner proves theorems about them.
- Warp intrinsics (__shfl_down_sync, __shfl_up_sync, __shfl_xor_sync; full mask 0xffffffff, width 32) are pure spec fns Seq<int> -> Seq<int> of length 32 with lockstep semantics: every lane reads the pre-round values. For shfl_down and shfl_up, a source lane outside [0, 32) returns the caller's own value. Lane values are unbounded int.
- Shared memory, a named subset of the CUDA Programming Guide for compute capability 5.x and later: 32 banks of 4-byte words, bank(w) = w % 32 for a word address w. A warp request is conflict-free iff any two lanes that hit the same bank access the same word (broadcast). There is no 64-bit bank mode and no multi-phase 128-bit request.
- Global-memory coalescing, a named subset of the CUDA Best Practices Guide: a warp request is served in 32-byte sectors, sector(x) = x / 32 for a byte address x, and the cost is the number of distinct sectors touched. There is no L1/L2 caching and no 128-byte segment rule.
- Integers only. int8 operands are i8 and accumulators are i32, as in `mma.sync ... .s32.s8.s8.s32` and `tl.dot(..., out_dtype=tl.int32)`. Where an fp16 MMA layout appears, it is used for its layout only, with int element values. No floats anywhere.
- Async copy, a named subset of the PTX ISA: only cp.async (one group per tile), cp.async.commit_group and cp.async.wait_group N. Groups complete whole and in commit order (FIFO), and empty groups are allowed. Completion is an environment step that may interleave anywhere. Time is the integer program counter. The property is safety over all finite traces (`forall i. next(tr[i], tr[i+1])` implies `forall i. safe(tr[i])`). Per BUILD_SPEC section 3.7 (hard protocol problems), only init, next and safe are frozen, and inv is a learner hole.

| ID | Title | Tier | Time | Was |
|---|---|---|---|---|
| E136 | Masked load with a fill value | easy | 1-2 min |  |
| E137 | Lane and warp id by bit operations | easy | 2-3 min |  |
| E138 | Who owns accumulator element (r, c) | easy | 2-3 min |  |
| E139 | A misaligned warp request touches a fifth sector | easy | 2-3 min |  |
| M229 | Each element owned by exactly one thread | medium | 10-15 min |  |
| M230 | vectorAdd launch writes each output once | medium | 10-15 min |  |
| M231 | Grid-stride loop visits its residue class | medium | 15-20 min |  |
| M232 | Masked 2D tile load stays in bounds | medium | 10-15 min |  |
| M233 | int8 dot product never overflows int32 | medium | 15-20 min |  |
| M234 | Split-K partials add up to the full dot | medium | 15-20 min |  |
| M235 | Bank-conflict checker with broadcast | medium | 15-20 min |  |
| M236 | Odd strides are conflict-free | medium | 15-20 min |  |
| M237 | XOR-swizzled shared-memory tile | medium | 15-20 min |  |
| M238 | Store the mma accumulator fragment | medium | 15-20 min |  |
| M239 | Warp shuffle-down reduction | medium | 15-20 min |  |
| H127 | 2D ragged tiling covers the matrix once | hard | 1-2 h |  |
| H128 | Grouped program ordering is a bijection | hard | 1-2 h |  |
| H129 | Masked int8 K-loop for a 4x4 output tile | hard | 1-1.5 h |  |
| H130 | Warp inclusive scan by shuffle-up | hard | 45-90 min |  |
| H131 | XOR butterfly all-reduce | hard | 1-2 h |  |
| H132 | Stream compaction scatter is race-free | hard | 1-1.5 h |  |
| H133 | Three-stage cp.async pipeline is safe | hard | 1-2 h |  |

#### E136 · Masked load with a fill value

`triton_masked_load` · easy · 1-2 min

- **Spec:** Model one lane of Triton `tl.load(x_ptr + offs, mask=offs < n, other=other)`. Implement `fn masked_load(x: &Vec<i32>, offs: usize, n: usize, other: i32) -> (r: i32)` with `requires n <= x.len()` and `ensures r == if offs < n { x[offs as int] } else { other }`. offs may exceed x.len().
- **Constructs:** bounds-guarded indexing, if-expression in ensures
- **Notes:** Domain warm-up: the mask is the bounds proof. The stub `0 // TODO` fails. MODELS: Triton tutorial 01-vector-add `x = tl.load(x_ptr + offsets, mask=mask)`.

#### E137 · Lane and warp id by bit operations

`lane_and_warp_id` · easy · 2-3 min

- **Spec:** Implement `fn lane_warp(tid: u32) -> (r: (u32, u32))` with `ensures r.0 == tid >> 5, r.1 == tid & 31, r.1 < 32, tid as int == r.0 as int * 32 + r.1 as int`. It models `warp = threadIdx.x >> 5; lane = threadIdx.x & 31`.
- **Constructs:** by (bit_vector)
- **Notes:** Probed (p08, re-run): the arithmetic ensures fail without bit_vector, so one bit_vector assert is the lesson. Close to tour E29 (bit tricks as arithmetic), but here the facts are the lane/warp decomposition reused later in the topic; keep the card pointing at E29.

#### E138 · Who owns accumulator element (r, c)

`mma_accumulator_owner` · easy · 2-3 min

- **Spec:** Frozen spec fns give the PTX ISA m16n8k16 accumulator (C/D) fragment layout: `crow(lane, i) = lane / 4 + 8 * (i / 2)` and `ccol(lane, i) = 2 * (lane % 4) + i % 2` for lane < 32 and register i < 4. Implement `fn owner(r: u32, c: u32) -> (o: (u32, u32))` with `requires r < 16, c < 8` and `ensures o.0 < 32, o.1 < 4, crow(o.0 as int, o.1 as int) == r, ccol(o.0 as int, o.1 as int) == c`.
- **Constructs:** tuple return, inverting an index map (literal / and % are automatic)
- **Notes:** Reviewer probe r02: the inverse ((r % 8) * 4 + c / 2, (r / 8) * 2 + c % 2) verifies with no proof, and (0, 0) fails. It is easy because the thinking is the inversion. MODELS: PTX ISA 'Matrix Fragments for mma.m16n8k16', accumulator `groupID = laneid >> 2; row = groupID (+8 for c2, c3); col = threadID_in_group * 2 + (i & 1)`. The fragment-store medium reuses it.

#### E139 · A misaligned warp request touches a fifth sector

`warp_request_sectors` · easy · 2-3 min

- **Spec:** Frozen model: a warp whose 32 consecutive lanes each read e bytes touches the byte interval [base, base + 32e), and sector(x) = x / 32. Prove `lemma_sector_touched(base, e, s)`: with base >= 0, 1 <= e <= 16 and base/32 <= s <= (base + 32e - 1)/32, there exists x in [base, base + 32e) with sector(x) == s. Then prove `lemma_misaligned_fifth(base)`: for e = 4 and base % 128 == 4, sector base/32 + 4 is touched.
- **Constructs:** exists with an explicit witness (x = max(base, 32*s))
- **Notes:** Demoted from the draft's coalesced-sector medium. Reviewer probe r03: the backward direction, the 4/5/8-sector corollaries and an exec fn returning the ensures formula all verify with EMPTY bodies, so only the existential direction is frozen here. The second lemma is the CUDA Best Practices Guide example in which a one-word misalignment costs an extra sector. MODELS: CUDA C++ Best Practices Guide, 'Coalesced Access to Global Memory' (32-byte sectors).

#### M229 · Each element owned by exactly one thread

`launch_covers_each_index_once` · medium · 10-15 min

- **Spec:** Spec `gid(b, t, bd) = b * bd + t` and `cdiv(n, bd) = (n + bd - 1) / bd` over int, for a general blockDim bd > 0 and n >= 0. Prove three lemmas. (1) lemma_gid_bound: 0 <= b < G and 0 <= t < bd imply gid < G * bd. (2) lemma_covered: for 0 <= i < n there exist 0 <= b < cdiv(n, bd) and 0 <= t < bd with gid(b, t, bd) == i. (3) lemma_unique: gid(b1, t1, bd) == gid(b2, t2, bd) with t1, t2 in [0, bd) and b1, b2 >= 0 implies b1 == b2 and t1 == t2.
- **Constructs:** exists with witnesses i / bd and i % bd, vstd div_mod lemmas, nonlinear_arith, #[trigger] on the gid term
- **Notes:** Probed (p02, re-run): uniqueness with a variable bd fails empty, and the witness needs lemma_fundamental_div_mod plus b < cdiv. This is the general-blockDim theory behind the fixed BLOCK = 128 exec launch that follows.

#### M230 · vectorAdd launch writes each output once

`vector_add_launch_exactly_once` · medium · 10-15 min

- **Spec:** Frozen `mod gmem` Buf and a FROZEN kernel body: `for blk in 0..grid { for t in 0..128 { let i = blk * 128 + t; if i < n { c.store(i, a[i] + b[i]); } } }`, written as while loops with editable invariant slots. The fn is `fn vector_add_launch(a: &Vec<i32>, b: &Vec<i32>, c: &mut Buf, grid: usize)`. It requires a.len() == b.len() == n <= u32::MAX, old(c).wf(), old(c).data().len() == n with all writes 0, grid == (n + 127) / 128, and every a[k] + b[k] in i32 (as two separately triggered conjuncts). It ensures, for all k < n, final(c).data()[k] == a[k] + b[k] and final(c).writes()[k] == 1.
- **Constructs:** frozen write-counting buffer, two-level loop invariants with #![trigger] multi-triggers, masked tail, overflow of blk*128 + t
- **Notes:** Reviewer probe r05: the exact combination verifies (5 verified) with the invariant 'k < blk*128 + t implies stored correctly with writes 1; k >= blk*128 + t implies writes 0' and `#![trigger c.data()[k]] #![trigger c.writes()[k]]`. wf must be open (with a closed wf the invariant fails). The body is frozen because a flat `for i in 0..n` loop meets the same ensures and skips the mask and the launch-overflow lesson. MODELS: cuda-samples vectorAdd.cu `int i = blockDim.x * blockIdx.x + threadIdx.x; if (i < numElements) C[i] = A[i] + B[i];`.

#### M231 · Grid-stride loop visits its residue class

`grid_stride_loop` · medium · 15-20 min

- **Spec:** Implement `fn grid_stride_indices(g: u32, stride: u32, n: u32) -> (out: Vec<u32>)`: the indices that global thread g visits in `for (i = g; i < n; i += stride)`. Requires 0 < stride and g < stride. Ensures (1) every out[k] < n with out[k] % stride == g; (2) out is strictly increasing; (3) every i < n with i % stride == g is in out@. No bound on n is given, so the increment must not overflow u32.
- **Constructs:** loop with a variable step, % by a variable (vstd div_mod lemmas), completeness invariant with Seq::contains, overflow-safe stepping
- **Notes:** Trap: `i += stride` overflows near u32::MAX, a real grid-stride bug. Fix it by breaking when n - i <= stride, or by stepping in u64. Strictly increasing plus completeness gives exactly-once. The step needs 'no j strictly between i and i + stride has residue g' (lemma_fundamental_div_mod). MODELS: NVIDIA blog 'CUDA Pro Tip: Write Flexible Kernels with Grid-Stride Loops', `for (int i = blockIdx.x * blockDim.x + threadIdx.x; i < n; i += blockDim.x * gridDim.x)`.

#### M232 · Masked 2D tile load stays in bounds

`triton_masked_tile_load` · medium · 10-15 min

- **Spec:** Implement `fn load_tile(a: &Vec<i32>, m: usize, k: usize, row0: usize, col0: usize) -> (t: Vec<i32>)` for a row-major m x k matrix. It requires a.len() == m * k, row0 + 4 <= usize::MAX and col0 + 4 <= usize::MAX, and loads a BLOCK_M x BLOCK_K = 4 x 4 tile. It ensures t.len() == 16 and, for all i, j < 4, `t[i*4 + j] == if row0 + i < m && col0 + j < k { a[(row0 + i) * k + col0 + j] } else { 0 }`.
- **Constructs:** 2D row-major flattening with a variable row stride, nonlinear in-bounds proof (r*k + c < m*k), mask conjunction, nested loops
- **Notes:** The lesson is the bounds proof for every masked-on lane: r < m and c < k imply r*k + c < m*k (nonlinear_arith). The exec index must not overflow usize, so compute it only under the mask. Index the ensures by `#[trigger] t[i*4 + j]` to avoid a two-variable trigger failure. MODELS: Triton tutorial 03-matrix-multiplication `a = tl.load(a_ptrs, mask=(offs_am[:, None] < M) & (offs_k[None, :] < K), other=0.0)`.

#### M233 · int8 dot product never overflows int32

`int8_dot_int32_accumulator` · medium · 15-20 min

- **Spec:** Spec `dot(a: Seq<i8>, b: Seq<i8>) -> int` is recursive on drop_last, and `sym(s)` means every element is >= -127 (symmetric quantization to [-127, 127]). Implement `fn dot_i8(a: &Vec<i8>, b: &Vec<i8>) -> (r: i32)` with `requires a.len() == b.len(), a.len() <= 133144, sym(a@), sym(b@)` and `ensures r == dot(a@, b@)`, accumulating in i32 only. Prove `lemma_bound_is_tight`: `ensures exists|a: Seq<i8>| a.len() == 133145 && sym(a) && #[trigger] dot(a, a) > i32::MAX`.
- **Constructs:** i8 -> i32 casts, nonlinear product bound before the multiply, accumulator invariant |acc| <= i*16129, induction on a constant Seq::new for the witness
- **Notes:** The brief's K <= 133143 is safe but not tight. 16129 * 133144 = 2147479576 <= 2^31 - 1 < 16129 * 133145, so the catalog freezes 133144 and states tightness at 133145. Probed (p06, re-run): the product bound must be asserted BEFORE `let p = x * y;`. MODELS: PTX `mma.sync.aligned.m16n8k32.row.col.s32.s8.s8.s32` accumulate semantics / Triton `tl.dot(a, b, out_dtype=tl.int32)`.

#### M234 · Split-K partials add up to the full dot

`split_k_partials_sum` · medium · 15-20 min

- **Spec:** Spec `dot(a, b, lo, hi)` over Seq<int> sums a[j]*b[j] for j in [lo, hi) (recursive on lo). For S >= 1 splits, chunk = (K + S - 1) / S, and slice s covers [min(s*chunk, K), min((s+1)*chunk, K)). `partial(s)` is dot over that slice, and `total(j)` sums partial(0..j) (recursive on j). Prove `split_k`: a.len() == b.len() == K >= 0 and S >= 1 imply total(S) == dot(a, b, 0, K). Also prove `lemma_tail_empty`: s*chunk >= K implies partial(s) == 0.
- **Constructs:** range-split induction (dot(lo, hi) == dot(lo, mid) + dot(mid, hi)), min clamping, ceil-div cover lemma via lemma_fundamental_div_mod + nonlinear_arith, induction on the slice count
- **Notes:** New in review. Reviewer probe r07: the spec type-checks, the main lemma fails empty, and `S * chunk >= K` is two lines. The domain point is the ragged last slice and the trailing empty slices: with K = 10 and S = 4, chunk = 3 and slice 3 is [9, 10); with K = 9 and S = 4 it is empty. Generalized helper: total(j) == dot(0, min(j*chunk, K)). MODELS: CUTLASS split-K serial/parallel reduction (`GemmSplitKParallel`: each split computes a K-slice partial, then a reduction kernel sums partials) / Triton split-K matmul with `pid_k` slices.

#### M235 · Bank-conflict checker with broadcast

`bank_conflict_checker` · medium · 15-20 min

- **Spec:** Spec `conflict_free(w: Seq<u32>) = forall|l1, l2| 0 <= l1 < 32 && 0 <= l2 < 32 && w[l1] % 32 == w[l2] % 32 ==> w[l1] == w[l2]`: lanes in the same bank must hit the same word, since broadcast is free. Implement `fn is_conflict_free(words: &Vec<u32>) -> (r: bool)` with `requires words.len() == 32` and `ensures r <==> conflict_free(words@)`.
- **Constructs:** <==> result spec, per-bank table (Vec<bool> used + Vec<u32> first word) with an exists-based invariant, early return with a witness pair
- **Notes:** The domain lesson is the broadcast rule: the spec is not 'all banks distinct'. Adversarial check: implementations that test 'all banks distinct' or 'all words distinct' must fail. The SKELETON suggests the bank table (used[b] <==> some earlier lane is in bank b; then first[b] is the word of every earlier lane in bank b). A pairwise O(32^2) loop is also accepted. MODELS: CUDA C++ Programming Guide, Shared Memory (cc 5.x+): no bank conflict between threads that access the same 32-bit word.

#### M236 · Odd strides are conflict-free

`odd_stride_conflict_free` · medium · 15-20 min

- **Spec:** With bank(w) = w % 32 over int, lane l of a warp accesses word base + l*s (base >= 0, s >= 0). Prove `lemma_odd`: s % 2 == 1 implies bank(base + l1*s) != bank(base + l2*s) for all l1 != l2 in [0, 32). Prove `lemma_even`: s % 2 == 0 and s > 0 imply that lanes 0 and 16 hit the same bank at different words (a real conflict, not a broadcast).
- **Constructs:** vstd lemma_add_mod_noop / lemma_mul_mod_noop_right to reduce mod 32, int -> u32 bridge for by (bit_vector), even witness via lemma_mod_multiples_basic
- **Notes:** The brief's 'padding 33 gives 32 distinct banks' is proved by SMT with an EMPTY body (p02, re-run), so it appears only in the guide as an instance (stride 33 odd, stride 32 even). The general odd stride over unbounded int fails empty. Solution path probed (p16, re-run). MODELS: NVIDIA blog 'An Efficient Matrix Transpose in CUDA C/C++', `__shared__ float tile[TILE_DIM][TILE_DIM+1];`.

#### M237 · XOR-swizzled shared-memory tile

`xor_swizzled_smem_offsets` · medium · 15-20 min

- **Spec:** Spec `swz_off(r, c, w) = r*128 + (c ^ (r % 8))*16 + w` (u32 args, int result) for a tile of R <= 64 rows of 128 bytes, chunk c < 8 (16 B each) and byte w < 16. Prove (1) 0 <= swz_off < R*128; (2) injectivity in (r, c, w); (3) for one chunk c and rows r1 != r2 with r1 / 8 == r2 / 8, the 16-byte bank groups (swz_off / 16) % 8 differ. Implement `fn swizzle(r: u32, c: u32, w: u32) -> (o: u32)` using `c ^ (r & 7)` with `ensures o as int == swz_off(r, c, w)`.
- **Constructs:** by (bit_vector) for the XOR facts, bridging % 8 and & 7, combining bit facts with linear int arithmetic
- **Notes:** Reviewer probe r04: (1), (3) and the exec fn all fail empty (overflow without bounds), and p03 shows injectivity fails empty. Part (3) is why swizzling exists: a column of 8 rows hits 8 different 4-bank groups, so an ldmatrix phase is conflict-free. A general CuTe Swizzle<B,M,S> involution is a bit_vector one-liner (p10), so it appears only in the guide. Related to but distinct from the Verus-17 HBM channel XOR (DRAM address bits). MODELS: CUTLASS/CuTe `Swizzle<3,4,3>` for 128-byte rows of half; Triton shared layout vec=8, perPhase=1, maxPhase=8.

#### M238 · Store the mma accumulator fragment

`store_mma_accumulator_fragment` · medium · 15-20 min

- **Spec:** Frozen crow/ccol (m16n8k16 accumulator layout, as in the owner warm-up), frozen `mod gmem` Buf, and a FROZEN body: `for l in 0..32 { for i in 0..4 { out.store(crow(l,i)*8 + ccol(l,i) computed in u32/usize, frag[l][i]) } }`, with editable invariant and proof slots. The fn is `fn store_c_fragment(frag: &Vec<Vec<i32>>, out: &mut Buf)`. It requires frag.len() == 32, every frag[l].len() == 4, old(out).wf(), and old(out).data().len() == 128 with all writes 0. It ensures final(out).data()[crow(l,i)*8 + ccol(l,i)] == frag[l][i] for all l < 32, i < 4, and final(out).writes()[k] == 1 for all k < 128.
- **Constructs:** lane-major loop invariant stated through the inverse layout, frozen write counter, Vec<Vec<i32>> indexing (probed r08)
- **Notes:** Layout facts alone are SMT-automatic (p02, p11), so the fragment bijection is not a medium by itself. Here 'exactly once' forces it through a loop invariant: writes[k] == (if (owner_lane(k), owner_reg(k)) precedes (l, i) lexicographically {1} else {0}). The learner reuses the inverse from the owner warm-up. The body is frozen because a row-major loop over k using owner() satisfies the same ensures with a trivial prefix invariant. MODELS: PTX ISA m16n8k16 C/D fragment figure; CUTLASS direct epilogue store (each lane writes its 4 accumulator registers).

#### M239 · Warp shuffle-down reduction

`warp_shfl_down_reduction` · medium · 15-20 min

- **Spec:** Frozen spec: shfl_down(v, o)[l] = if l + o < 32 { v[l + o] } else { v[l] }; round(v, o) = Seq::new(32, |l| v[l] + shfl_down(v, o)[l]); reduce(v, o: nat) = if o == 0 { v } else { reduce(round(v, o), o / 2) }; sum is recursive on drop_last. Prove `lemma_round_halves`: v.len() == 32 and 1 <= o <= 16 imply sum(round(v, o).subrange(0, o)) == sum(v.subrange(0, 2*o)). Prove `warp_reduce`: v.len() == 32 implies reduce(v, 16)[0] == sum(v).
- **Constructs:** =~= on subranges, induction over powers of two (o in {1,2,4,8,16} as a disjunction), recursion on o / 2
- **Notes:** To keep the medium budget, lemma_sum_concat and lemma_sum_add (sum of a pointwise sum) ship PROVED outside the spec. Key insight for the SKELETON: only the prefix [0, 2o) matters, and after the round its sum sits in [0, o). The generalized helper is reduce(w, o)[0] == sum(w.subrange(0, 2o)) for any length-32 w. Both frozen lemmas fail empty (p17). MODELS: NVIDIA blog 'Faster Parallel Reductions on Kepler', warpReduceSum `for (int offset = warpSize/2; offset > 0; offset /= 2) val += __shfl_down_sync(0xffffffff, val, offset);`.

#### H127 · 2D ragged tiling covers the matrix once

`ragged_2d_tiling_exactly_once` · hard · 1-2 h

- **Spec:** Frozen `mod gmem` Buf and a FROZEN 2D launch body for `fn relu_2d_launch(inp: &Vec<i32>, out: &mut Buf, m: usize, n: usize)`. It has four nested while loops (by < (m+15)/16, bx < (n+15)/16, ty < 16, tx < 16), sets r = by*16 + ty and c = bx*16 + tx, and calls `out.store(r*n + c, max(inp[r*n + c], 0))` if r < m && c < n. There are editable invariant slots at each loop and a proof slot after the store. It requires inp.len() == m*n, m + 16 <= usize::MAX, n + 16 <= usize::MAX, old(out).wf(), and old(out).data().len() == m*n with zero writes. It ensures, for all k < m*n, final(out).data()[k] == max(inp[k], 0) and final(out).writes()[k] == 1.
- **Constructs:** row-major flattening with a variable width n, k / n and k % n via vstd lemmas, four-level loop invariants over a non-prefix written set, frozen write counters, ragged edges in both dimensions
- **Milestones:**
  1. lemma_flatten: r < m and c < n imply r*n + c < m*n, and (r1, c1) != (r2, c2) imply r1*n + c1 != r2*n + c2
  2. lemma_unflatten: for k < m*n, r = k / n and c = k % n satisfy r < m, c < n and k == r*n + c
  3. spec fn done(k, by, bx, ty, tx): k's thread (r/16, c/16, r%16, c%16) precedes (by, bx, ty, tx) lexicographically; plus a lemma that advancing tx adds exactly element r*n + c when unmasked and nothing when masked, and that the carries (tx = 16 to ty + 1, ...) preserve done
  4. loop invariant shape: writes[k] == if done(k, ...) {1} else {0}, and done ==> data[k] == relu(inp[k])
- **Notes:** The body is frozen (reshape): with a free body, a plain row-major double loop meets the ensures with a prefix invariant, and the problem collapses to a medium. With the tile launch order the written set is not a prefix, and that is the hard part. Solution path: flatten/unflatten via lemma_fundamental_div_mod, define done() on k's coordinates, carry it through the four loops with #![trigger] on data()/writes() (as in r05); about 70-110 min. Pilot fallback if it runs past 2 h: freeze done() in the spec. MODELS: CUDA `dim3 block(16,16); dim3 grid((N+15)/16,(M+15)/16); int c = blockIdx.x*blockDim.x + threadIdx.x; int r = blockIdx.y*blockDim.y + threadIdx.y; if (r < M && c < N)`.

#### H128 · Grouped program ordering is a bijection

`grouped_program_ordering` · hard · 1-2 h

- **Spec:** Frozen spec of Triton's L2-friendly ordering for num_m, num_n, G >= 1 (div/mod over int): npig = G*num_n, gid = pid / npig, first = gid*G, gsz = min(num_m - first, G), pid_m = first + (pid % npig) % gsz, and pid_n = (pid % npig) / gsz. Prove (a) for 0 <= pid < num_m*num_n, 0 <= pid_m < num_m and 0 <= pid_n < num_n; (b) injectivity on [0, num_m*num_n); (c) surjectivity: every tile (pm, pn) with pm < num_m and pn < num_n has a pid in range that maps to it.
- **Constructs:** div/mod by variable divisors (lemma_fundamental_div_mod, lemma_fundamental_div_mod_converse, lemma_div_multiples_vanish, lemma_mod_multiples_vanish), min, explicit inverse function, nonlinear_arith, full-group vs ragged-last-group case split
- **Milestones:**
  1. lemma_first_in_range: pid < num_m*num_n implies first < num_m, so gsz >= 1, and q = pid % npig < gsz * num_n (the ragged last group)
  2. spec fn tile_to_pid(pm, pn) = (pm / G)*npig + pn*gsz(pm / G) + pm % G, with lemma_in_range: tile_to_pid(pm, pn) < num_m*num_n
  3. lemma_left_inverse: tile_to_pid(pid_m(pid), pid_n(pid)) == pid (gives injectivity)
  4. lemma_right_inverse: pid_m(tile_to_pid(pm, pn)) == pm and pid_n(tile_to_pid(pm, pn)) == pn (gives surjectivity)
- **Notes:** The real content: the last group has gsz < G, and the bound num_m*num_n on pid keeps pid_n < num_n there. Solution path: write pid = gid*npig + q and q = pid_n*gsz + (pid_m - first), and prove both inverses with fundamental_div_mod and its converse; about 60-110 min. An optional first milestone may fix G = 8. MODELS: Triton tutorial 03-matrix-multiplication `group_id = pid // num_pid_in_group; first_pid_m = group_id * GROUP_SIZE_M; group_size_m = min(num_pid_m - first_pid_m, GROUP_SIZE_M); pid_m = first_pid_m + ((pid % num_pid_in_group) % group_size_m); pid_n = (pid % num_pid_in_group) // group_size_m`.

#### H129 · Masked int8 K-loop for a 4x4 output tile

`masked_int8_k_loop` · hard · 1-1.5 h

- **Spec:** A (M x K) and B (K x N) are row-major Vec<i8> with full range [-128, 127], and spec `dotp(m, n, k)` sums ma(m, j) * mb(j, n) for j < k, where ma and mb are 0 when out of range (row/col beyond M/N, or j >= K). `mac_tile(acc: &mut Vec<i32>, a, b, M, N, K, m0, n0, k0)` has a frozen contract: from acc[i*4+jn] == dotp(m0+i, n0+jn, k0) for all i, jn < 4 it yields dotp(..., k0 + 32), reading only masked elements (`if row in range && k0 + j < K { a[...] as i32 } else { 0 }`). `k_loop(...) -> Vec<i32>` has a FROZEN body: `acc = 16 zeros; k0 = 0; while k0 < K { mac_tile(&mut acc, ..., k0); k0 += 32; }`, with an editable invariant slot. Its ensures is out[i*4+jn] == dotp(m0+i, n0+jn, K). Requires a.len() == M*K, b.len() == K*N, K <= 131071, and all arithmetic in i32.
- **Constructs:** frozen per-step contract plus frozen outer loop that pin the tiled structure, masked zero-fill, nested loops (i, jn, j), asymmetric int8 product bounds (-16256 <= p <= 16384), prefix-bound invariant, nonlinear_arith
- **Milestones:**
  1. lemma_dotp_step: dotp(m, n, k+1) == dotp(m, n, k) + ma(m, k) * mb(k, n), and the added product is 0 when k >= K
  2. lemma_dotp_bound: -16256 * k <= dotp(m, n, k) <= 16384 * k, so every i32 partial sum is in range when k <= 131071 + 31 and K <= 131071 (padded lanes add 0)
  3. lemma_dotp_pad: k >= K implies dotp(m, n, k) == dotp(m, n, K) (the last tile's padding lanes add nothing)
- **Notes:** Reshaped: the draft's separate load_a_tile/load_b_tile duplicated the masked-tile medium, so masked reads are inline in mac_tile. The k_loop body is frozen, because otherwise the learner can skip mac_tile and compute dots directly. Product bounds are asymmetric: max 16384 = (-128)^2, min -16256 = -128*127, so the binding limit is 2^31 - 1 >= 16384*K, i.e. K <= 131071. Out-of-range rows/cols give dotp = 0, so they need no case split. Solution path: step lemma by unfolding, bound by induction, mac_tile inner invariant (entries before (i, jn) advanced by 32 lanes, the current one by j), then the k_loop invariant acc == dotp(..., k0) plus lemma_dotp_pad at exit; about 60-90 min. MODELS: Triton tutorial 03 `for k in range(0, tl.cdiv(K, BLOCK_SIZE_K)): a = tl.load(a_ptrs, mask=offs_k[None, :] < K - k * BLOCK_SIZE_K, other=0.0) ... accumulator = tl.dot(a, b, accumulator)` with int8 inputs and an int32 accumulator.

#### H130 · Warp inclusive scan by shuffle-up

`warp_shfl_up_inclusive_scan` · hard · 45-90 min

- **Spec:** Frozen spec: shfl_up(v, d)[l] = if l >= d { v[l - d] } else { v[l] }; round(v, d)[l] = if l >= d { v[l] + shfl_up(v, d)[l] } else { v[l] } (Seq::new of length 32). scan_from(v, d) applies rounds d, 2d, ... while d < 32 (decreases 32 - d), and scan(v) = scan_from(v, 1). wsum(v, lo, hi) sums v[lo..hi). Prove `warp_scan`: v.len() == 32 implies scan(v)[l] == wsum(v, 0, l + 1) for every l < 32.
- **Constructs:** window-sum invariant with max(0, l - 2d + 1), induction on doubling d, window concatenation lemma, Seq::new closures, case split l >= d
- **Milestones:**
  1. lemma_wsum_concat: lo <= mid <= hi implies wsum(v, lo, hi) == wsum(v, lo, mid) + wsum(v, mid, hi)
  2. lemma_round_window: if w[l] == wsum(v, max(0, l - d + 1), l + 1) for all l < 32, then round(w, d)[l] == wsum(v, max(0, l - 2d + 1), l + 1) for all l < 32
  3. lemma_scan_from: for d in {1, 2, 4, 8, 16}, if w has window width d then scan_from(w, d)[l] == wsum(v, 0, l + 1) (width 32 covers the whole prefix)
- **Notes:** Distinct from the shfl_down medium (halving prefix sums) and the butterfly hard (residue classes): here the invariant is a sliding window that doubles each round. Solution path: concat by induction on hi; round_window by the case split l >= d (two adjacent windows) vs l < d (the window is already the whole prefix); then the doubling recursion; about 45-80 min. MODELS: CUDA warp inclusive scan `for (int d = 1; d < 32; d <<= 1) { int y = __shfl_up_sync(0xffffffff, x, d); if (lane >= d) x += y; }` (CUDA Programming Guide warp shuffle example / CUB WarpScanShfl).

#### H131 · XOR butterfly all-reduce

`warp_xor_butterfly_allreduce` · hard · 1-2 h

- **Spec:** Frozen spec: round_xor(v, o)[l] = v[l] + v[((l as u32) ^ (o as u32)) as int] (Seq::new of length 32), and allreduce(v) applies rounds o = 16, 8, 4, 2, 1 (recursive on o / 2). Prove `warp_allreduce`: v.len() == 32 implies allreduce(v)[l] == sum(v) for EVERY lane l < 32, not just lane 0.
- **Constructs:** by (bit_vector) lane facts for l ^ o, strided residue-class sums, induction with index r + k*o, recursion on o / 2 over powers of two, u32 <-> int lane casts
- **Milestones:**
  1. lemma_xor_lane: for l < 32 and o in {1,2,4,8,16}: (l ^ o) < 32, (l ^ o) % o == l % o, and l ^ o == l + o when (l & o) == 0, else l - o (one bit_vector assert, probed p12)
  2. spec fn strided(v, r, o, m) = sum over k < m of v[r + k*o]; lemma_strided_split: strided(v, r, o, 2m) == strided(v, r, 2o, m) + strided(v, r + o, 2o, m)
  3. lemma_round_inv: if w[l] == strided(v, l % (2o), 2o, 32 / (2o)) for all l, then round_xor(w, o)[l] == strided(v, l % o, o, 32 / o) (the initial w = v satisfies it at 2o = 32)
  4. lemma_strided_total: strided(v, 0, 1, 32) == sum(v)
- **Notes:** The bit-level facts are trivial with bit_vector (p12). The hard part is the residue-class invariant: after the rounds down to o, lane l holds the sum over j ≡ l (mod o). The split lemma is an induction on m whose index identity r + 2k*o == r + k*(2o) needs nonlinear_arith. Use u32 casts for l % (2*o), which is otherwise int. About 70-110 min. MODELS: CUDA `for (int mask = 16; mask > 0; mask >>= 1) val += __shfl_xor_sync(0xffffffff, val, mask);` (CUDA Programming Guide butterfly reduction).

#### H132 · Stream compaction scatter is race-free

`stream_compaction_scatter` · hard · 1-1.5 h

- **Spec:** Spec keep(x) = x > 0 and cnt(s) = number of kept elements (recursive on drop_last). Frozen `mod gmem` Buf. Implement `fn compact_scatter(x: &Vec<i32>, pos: &Vec<u32>, out: &mut Buf)`, where pos is the output of a previous exclusive-scan kernel: it requires pos.len() == x.len() <= u32::MAX, forall i. pos[i] == cnt(x@.subrange(0, i)), old(out).wf(), and old(out) of length cnt(x@) with zero writes. Each thread i calls `out.store(pos[i], x[i])` iff keep(x[i]). Ensures final(out).data() == x@.filter(|v: i32| keep(v)) and final(out).writes()[k] == 1 for every k < cnt(x@).
- **Constructs:** Seq::filter with reveal, count/scan spec, injectivity of the scatter map, surjectivity onto [0, cnt), frozen write counters, existential loop invariant
- **Milestones:**
  1. lemma_cnt_mono: i <= j implies cnt(x[0..i]) <= cnt(x[0..j]); for kept i < j, pos[i] < pos[j] (no two threads write one slot)
  2. lemma_pos_in_range: keep(x[i]) implies pos[i] < cnt(x)
  3. lemma_filter_at: keep(x[i]) implies x.filter(keep)[pos[i]] == x[i]
  4. lemma_slot_owner: every k < cnt(x) equals pos[i] for some kept i (gives writes[k] == 1)
- **Notes:** Reshaped: the scan is an input (from a prior kernel, as in CUB) instead of phase 1, so the problem does not repeat existing M15 prefix sums. Race freedom is a theorem about an index map (pos injective on kept elements), made observable by the write counters. Probed: `reveal(Seq::filter)` plus `s.push(x).drop_last() =~= s` handles filter on push (p13). Solution path: the four lemmas by prefix induction (cnt and filter both peel the last element), then the loop invariant writes[k] == (if pos-of-some-kept-i' < i equals k {1} else {0}) and data[k] == filter[k] for those k; about 60-90 min. MODELS: CUB `DeviceSelect::If` / Thrust `copy_if` (flag, exclusive scan, scatter `if (flag[i]) out[pos[i]] = x[i];`).

#### H133 · Three-stage cp.async pipeline is safe

`cp_async_multistage_pipeline` · hard · 1-2 h

- **Spec:** Frozen spec state machine with T >= 1 tiles. The state is St { pc, committed, completed, consumed, slots: Seq<Slot> } with Slot = Empty | InFlight(t) | Ready(t) and stages() = 3. The program is Commit(0), Commit(1), then for k < T: Wait(1), Consume(k), Commit(k+2). Commit(t) adds one group and, only when t < T, sets slots[t % 3] = InFlight(t). Wait(1) may step only when committed - completed <= 1. Consume(k) increments consumed. The environment step Complete (when completed < committed) turns the oldest pending group's slot Ready. next is a program step or Complete. safe(s) says a pending Consume(k) finds slots[k % 3] == Ready(k), and a pending Commit(t) with 3 <= t < T finds t - 3 < consumed. Prove `pipeline_safe(T, tr)`: init(tr[0]) and next between consecutive states imply safe(tr[i]) for all i. Prove `wait2_unsafe`: with Wait(2) in place of Wait(1), a concrete trace for T = 3 reaches an unsafe state.
- **Constructs:** spec enum/struct state machine with struct-update syntax, trace induction over Seq<St> (drop_last recursion), learner-found inductive invariant, existential counterexample trace
- **Milestones:**
  1. spec fn inv(s): pc phase in terms of committed and consumed (pc = 2 + 3k + phase), completed <= committed, and for each slot j: Empty or it holds the newest committed tile t < T with t ≡ j (mod 3), Ready(t) iff t < completed
  2. lemma_init_inv and lemma_next_inv (cases: Commit, Wait, Consume, Complete)
  3. lemma_inv_safe: inv(s) implies safe(s)
  4. the wait2_unsafe witness: four explicit states init, Commit(0), Commit(1), Wait(2), ending at a pending Consume(0) with slots[0] == InFlight(0)
- **Notes:** Per BUILD_SPEC section 3.7, inv is a learner hole and init, next and safe are frozen. Precision fixes in review: empty groups (t >= T) do not touch slots, Commit safety applies only to real tiles, T is a parameter, and Wait is a blocking guard. This entry is outside the BUILD_SPEC Verus-19 scope line (the async-copy pipeline is listed for Dafny 19). It is kept as the topic's only state-machine and inductive-invariant problem and uses only plain spec fns (p14 re-run: 2 verified; use `spec fn stages()`, not `spec const`). The counterexample teaches the wait_group off-by-one: wait_group(STAGES - 2) is the correct count. About 70-110 min. MODELS: CUTLASS `MmaMultistage` (sm80) mainloop `cp_async_wait<Stages - 2>(); __syncthreads();` / Triton num_stages=3; PTX ISA cp.async.commit_group / cp.async.wait_group.

**Features checked at the pin:**

| Feature | OK | Evidence |
|---|---|---|
| bit_vector on u32 with &, >>, % and a requires clause (lane = tid & 31, warp = tid >> 5) | yes | Reviewer re-ran p01_bv.rs: 6 verified. Re-ran p08_easy.rs: the ensures without bit_vector fails with 'postcondition not satisfied' on `r.1 < 32` and `tid == r.0*32 + r.1` (4 verified, 1 error). The lane/warp easy is honest. |
| bit_vector XOR swizzle facts and the butterfly lane facts (l ^ o for o in {1,2,4,8,16}) | yes | Reviewer re-ran p01_bv.rs (6 verified) and p12_misc.rs (6 verified). Gotcha kept: `l % (2 * o)` is a type error because 2*o is int, so use `l & o` or cast through u32. |
| spec arithmetic type gotcha: u32 * u32 in spec is int, and int has no `&` | **no** | p09_odd.rs: `(t1 * s) & 31` gives `error[E0599]: no method named spec_bitand found for struct vstd::prelude::int`. Fix: `((t1 * s) as u32) & 31`. |
| `global size_of usize == 8;` to assume 64-bit usize | **no** | Reviewer probe r05_launch_gmem.rs (first run): `error: external_body/assume_specification not allowed with --no-cheating` at the `global` line. r01_usize.rs: `fn f(x: usize) -> usize requires x <= 0xFFFF_FFFF { x + 1 }` fails with 'possible arithmetic underflow/overflow'. usize headroom must therefore come from requires or Vec lengths. |
| frozen gmem Buf combined with a nested-loop vectorAdd launch (the topic's central convention) | yes | Reviewer probe r05_launch_gmem.rs: 5 verified, 0 errors. Setup: `mod gmem` with private `data: Vec<i32>, writes: Ghost<Seq<nat>>`, closed `data()`/`writes()`, `store` incrementing writes[i]; a launch with grid == (n + 127) / 128, n <= u32::MAX, nested while loops over blk and t < 128, `let i = blk * 128 + t; if i < n { c.store(i, a[i] + b[i]); }`; invariants carry `#![trigger c.data()[k]] #![trigger c.writes()[k]]`. With a CLOSED `wf` the inner invariant fails ('invariant not satisfied at end of loop body') because writes().len() is hidden. Making it `pub open spec fn wf(&self) -> bool { self.data().len() == self.writes().len() }` fixes it. The draft's p07b used a learner-owned ghost counter, not the frozen Buf. |
| private fields block forging the write counters | yes | Reviewer re-ran p15b.rs: `b.writes = Ghost(Seq::empty());` outside the module gives `error[E0616]: field writes of struct gmem::Buf is private`. |
| vstd::arithmetic::div_mod and mul imports | yes | Reviewer re-ran p16_names.rs (3 verified), which imports `{lemma_add_mod_noop, lemma_div_is_ordered, lemma_div_plus_one, lemma_mod_add_multiples_vanish, lemma_div_by_multiple, lemma_fundamental_div_mod_converse, lemma_mod_mod}` and `vstd::arithmetic::mul::{lemma_mul_is_distributive_add, lemma_mul_is_commutative}`. r07_splitk.rs uses `use vstd::arithmetic::div_mod::lemma_fundamental_div_mod;`. The p04/p12 imports are as the draft lists them. |
| tier honesty: m16n8 accumulator owner inverse is automatic once written (easy, not medium) | yes | Reviewer probe r02_owner.rs: `((r % 8) * 4 + c / 2, (r / 8) * 2 + c % 2)` against ensures crow(o.0, o.1) == r && ccol(o.0, o.1) == c verifies, and the stub (0, 0) fails 2 postconditions (1 verified, 1 error). |
| tier honesty: the coalesced-sector medium was mostly automatic | yes | Reviewer probe r03_sector.rs with EMPTY bodies: the backward direction (x in [base, base+32e) implies base/32 <= x/32 <= (base+32e-1)/32), the corollary (base % 128 == 4 gives 5 sectors) and the exec `sectors` fn returning the ensures formula all verify (3 verified). Only the forward existential fails. The entry was demoted to an easy warm-up. |
| tier honesty: strided (s >= 32 bytes) sector distinctness | yes | Reviewer probe r06_stride.rs: the empty body fails, and one line `assert(base + l2*s >= base + l1*s + 32) by (nonlinear_arith) requires s >= 32, l1 < l2;` proves it. That is easy-sized, so it was not added as a medium. |
| tier honesty: XOR swizzle parts (1) and (3) need work | yes | Reviewer probe r04_swz.rs: with empty bodies, the range bound and the 'rows in one 8-row group hit different 16-byte bank groups' lemma both fail, and the exec `r*128 + (c ^ (r & 7))*16 + w` reports overflow without bounds. The medium is honest. |
| tier honesty: SMT proves padding-33 distinctness and m16n8 fragment facts with an EMPTY body | yes | Reviewer re-ran p02_auto.rs: 4 verified, 2 errors. The padding-33 bank inequality, stride-32 bank == c, fragment in-range and fragment injectivity verify empty. Variable-bd 1D uniqueness and fragment surjectivity fail. Re-ran p11_mma.rs: 2 verified (A-fragment inverse is automatic). |
| odd stride conflict-free over unbounded int (solution path) | yes | Reviewer re-ran p16_names.rs: 3 verified (mod-32 reduction with lemma_add_mod_noop + lemma_mul_mod_noop_right, nonlinear_arith bound, then a cast to u32 and bit_vector). |
| int8 dot with i32 accumulator and tightness witness | yes | Reviewer re-ran p06_dot.rs: 6 verified. Arithmetic re-checked by hand: 16129*133144 = 2147479576 <= 2147483647 < 16129*133145 = 2147495705. For the full range: 16384*131071 = 2147467264 <= 2^31-1 < 16384*131072, and -16256*131071 >= -2^31. |
| split-K partition spec (recursive dot on [lo, hi), min, cdiv, total over slices) | yes | Reviewer probe r07_splitk.rs: the spec type-checks, the main `total(a,b,k,s,s) == dot(a,b,0,k)` fails with an empty body, and the cover lemma `s * chunk(k, s) >= k` verifies via lemma_fundamental_div_mod + nonlinear_arith (4 verified, 1 error). |
| Vec<Vec<i32>> exec indexing for MMA fragments | yes | Reviewer probe r08_vecvec.rs: `frag[l][i]` with `requires frag.len() == 32, forall\|j\| 0 <= j < 32 ==> (#[trigger] frag[j]).len() == 4` and `ensures r == frag[l as int][i as int]`: 1 verified. |
| Seq::filter with reveal (stream compaction) | yes | Reviewer re-ran p13_filter.rs: 2 verified (`reveal(Seq::filter); assert(s.push(x).drop_last() =~= s);`). |
| spec state machine: enum Slot in Seq, struct-update syntax, trace induction over Seq<St> | yes | Reviewer re-ran p14_pipe.rs: 2 verified. Its `spec const STAGES: nat = 3;` warns non_snake_case, so use `spec fn stages() -> nat { 3 }`. |
| no dependency on tokenized state machines, atomics, threads, PCell or type_invariant | yes | Not used by any entry. The topic deliberately uses plain spec-fn state machines and sequential simulation, so it does not depend on the topic-08 feature gate. |

**Open questions for the topic pilot:**

- BUILD_SPEC section 13 says GPU problems model a kernel as barrier phases of per-thread read/write sets and ship the GPUVerify-style 'race-free phase is order-independent' lemma. This catalog instead proves write-disjointness with frozen write counters and has no barrier (__syncthreads) problem. Either accept the deviation for Verus 19, whose BUILD_SPEC scope does not list barriers, or add a barrier-phase medium (e.g. shared-memory transpose: without __syncthreads, thread (0,0) reads tile[0][8], which thread tx=8 writes). Caveat: with literal 32/33 indices those facts are likely SMT-automatic, so it would need an exec race checker to reach medium.
- Frozen kernel bodies: four entries (vectorAdd, fragment store, 2D ragged tiling, K-loop) freeze the loop structure through split spec regions with editable invariant/proof slots (DESIGN section 5 convention). Confirm that tools/check.py and guide_sync handle many regions inside one fn body, and that a learner who only adds lines in the slots is the accepted model. Otherwise the 2D tiling hard collapses to a row-major medium.
- Confirm the int8 bounds: symmetric [-127, 127] allows K <= 133144 (16129*133144 = 2147479576), with tightness at 133145. The full range [-128, 127] allows K <= 131071 (16384*131071 = 2147467264). The brief's 133143 is safe but one short of tight.
- The frozen gmem Buf must expose `wf` as an OPEN spec fn over the closed accessors. With a closed wf, launch invariants fail (reviewer probe r05). Confirm that this convention is shared with other topics that reuse a write-counting buffer, so one canonical module text is frozen everywhere.
- The cp.async pipeline hard overlaps Dafny 19's async-copy pipeline and lies outside Verus 19's listed scope. Keep it, or replace it with a scope-internal hard? No fragment-layout hard is included because the layout facts are SMT-automatic; an ldmatrix.x4 + Swizzle<3,4,3> composition is the only candidate seen, and it is unprobed.
- Several entries mirror Dafny 19 probes (ragged 2D, grouped ordering, compaction, split-K, shuffles). Cross-language overlap is allowed (it is not a within-language duplicate), but decide whether any should become an [Rnn] shared problem.
- The 2D ragged tiling hard may still run past 2 h in learner simulation. The fallback is to freeze done(k, by, bx, ty, tx) in the spec. Decide at the pilot.

<details><summary>Reviewer's changes to the draft</summary>

- Demoted the coalesced-sector medium to an easy warm-up (warp_request_sectors). Reviewer probe r03 showed that the backward direction, all three Best Practices corollaries and the exec formula fn verify with EMPTY bodies; only the existential direction needs a witness.
- Added the medium split_k_partials_sum to keep 12 mediums. It covers the ragged and empty last K-slices of split-K GEMM. Probe r07: the spec type-checks, the main lemma fails empty, and the cover lemma is provable. Strided-access distinctness was considered and rejected as easy-sized (r06: one nonlinear_arith line).
- Froze kernel bodies (split spec regions with invariant/proof slots) in vector_add_launch, store_mma_accumulator_fragment, ragged_2d_tiling_exactly_once and the k_loop of masked_int8_k_loop. With free bodies, a flat row-major loop meets the same ensures. That would collapse the 2D hard into a medium and let the fragment store and the K-loop skip their structure. Added this as a modeling rule.
- Corrected the gmem convention: wf must be `pub open spec fn` over the closed accessors. Probe r05 combined the frozen Buf with the vectorAdd launch (the draft never probed this combination; p07b used a learner-owned ghost counter). It fails with a closed wf and verifies with an open one (5 verified).
- Added the feature finding that `global size_of usize == 8` is rejected under --no-cheating and that usize is not assumed 64-bit (r01: x + 1 with x <= u32::MAX overflows). Usize headroom now comes from requires (e.g. m + 16 <= usize::MAX in the 2D hard).
- masked_int8_k_loop: removed the separate load_a_tile/load_b_tile fns, which duplicated the masked-tile medium. Masked reads are inline in mac_tile, out-of-range rows/cols fold into dotp as zeros, and the padding milestone became lemma_dotp_pad (k >= K).
- stream_compaction_scatter: the exclusive scan pos is now a frozen input from a previous kernel instead of a phase the learner writes, so it does not repeat existing M15 prefix sums. The fn became compact_scatter(x, pos, out).
- cp_async_multistage_pipeline: tightened the frozen semantics. T is a parameter; empty groups (t >= T) do not touch slots; Commit safety applies only to 3 <= t < T; Wait is a blocking guard; Complete requires completed < committed. The counterexample is the explicit 4-state trace. Noted the BUILD_SPEC section 3.7 rule (inv is a learner hole).
- warp_shfl_down_reduction: lemma_sum_add now ships proved alongside lemma_sum_concat, so the medium fits 15-20 min; the generalized helper is named.
- Moved stride-33 and stride-32 instances to guide material in odd_stride_conflict_free (they are automatic) and dropped the corollary line from the frozen statement, so no spec lemma passes empty.
- Kept existing_id empty for all entries (nothing absorbed). Checked against verus/INDEX.md: there are no GPU problems; lane_and_warp_id is near tour E29 but domain-specific, and the card points at E29. Checked against Verus 16's literal ceil16 and Verus 17's HBM XOR interleave; both are distinct.
- Re-verified the draft probes p01, p02, p06, p08, p11, p12, p13, p14, p15b, p16 (all as claimed) and added reviewer probes r01-r08 (usize, owner inverse, sectors, swizzle, gmem launch, stride, split-K, Vec<Vec>) under the verus_19 scratch folder.

</details>
