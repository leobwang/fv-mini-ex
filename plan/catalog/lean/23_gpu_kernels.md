# Lean 23 · GPU kernels (CUDA and Triton)

Catalog section for `lean/medium|hard/23_gpu_kernels/` (warm-ups in `lean/easy/`). Part of `plan/BUILD_SPEC.md`; index and change log in [`../lean.md`](../lean.md). Source: catalog run, reviewed.

## Topic conventions

**Topic conventions** (set by the pilot: E174–E177 and M335; the learner solved M335 with 1 verifier run, no hints, in about 10–15 min)

- **Kernel shape:** every kernel has two levels. The first is a **thread** function, `kernel … (block indices) (thread indices) : ℤ`. It is the value one thread computes, and its body is the CUDA inner loop as a `∑`. The second is a **launch**, a `Matrix.of fun i j => kernel …`, which is the matrix whose entry (i, j) the owning thread stores. The reference is always Mathlib's `A * B`, `Matrix.mul_apply`, `Real.exp`, and so on, never a re-implementation. Reuse these names verbatim: `kernel` (one thread), `tileA A bm t` and `tileB B t bn` (shared-memory tiles, as `Matrix.of` sub-matrices), `tiledGemm`/`naive` (launches), `gid b t bd := t + bd * b`, `warpOf`, `laneOf`. Use these index names: `bm bn` (CTA), `ti tj` (thread in CTA), `t` (K-tile), `kk` (offset in a tile), `l` (lane), `w` (warp). Sizes are `gm gn gk BM BN BK : ℕ`, declared with `variable {…}`.
- **Index encoding:** the encoding is always "offset + width * block". `finProdFinEquiv (block, offset)` has value `offset + B * block`, so the **first** component is the block. Decode with `finProdFinEquiv.symm i` and its `.1`/`.2`. Hand-written ℕ formulas use the same order (`t + bd * b`) so that `Nat.add_mul_div_left` and `Nat.add_mul_mod_self_left` match without `mul_comm`. M336's strided slice follows the same rule: it is `fpf (kk, s)`, with value `s + S * kk`.
- **Other models (no channel or crash model in this topic):** use the Modeling rules above verbatim. Masked lanes are `⊥ : WithBot ℝ` with `expm`. Shared memory is `ℕ → ℤ`, and a barrier phase is `(ℕ → ℤ) → (ℕ → ℤ)`. Atomic arrival is a `List (Fin S)` that is a `List.Perm` of `List.finRange S`. The race model uses the frozen `Interleave`. PTX uses the view semantics with `sync` as a Bool. GF(2) layouts are `Matrix (Fin n) (Fin n) (ZMod 2)` acting by `*ᵥ`, where row i lists the input bits XORed into output bit i.
- **Spec comments:** every spec `def` carries a `--` comment above it quoting the CUDA, Triton or CuTe line it models, e.g. `` -- `As[ti][kk] = A[(bm*BM + ti)*K + t*BK + kk]`: … ``. Theorems that model a kernel line say so too (E175: `tl.math.exp2 … (base e, not 2)`). Matrices are row-major in the comments, with `A[r*K + c]` meaning entry (r, c).
- **Layout and imports:** use `import Mathlib`, except when only core `Nat` is needed: E176 has no import at all. Add `open Matrix` only when `*ᵥ`, `⬝ᵥ` or `!![…]` appear. Use `namespace <ID>`, and `namespace <ID>Guide` in guide.lean. The header line is `/- ID | Title | time | tags…, mathlib`. After the header come GOAL, then the GUIDE block ("Entries R1–Rn …"), then one SKELETON per theorem, then the HINTS H1–H3 after `end <ID>`, with H3 giving the full tactic lines. Solutions put a `-- WHY:` line before any non-obvious tactic. Cheatsheets link `../../TACTIC_STATES.md` from easy and `../../../TACTIC_STATES.md` from medium/hard. Each cheatsheet has these sections: "Assumed / New here", "How to read an entry", a "Reading the goals" table, one section per Part, Traps, and a final `## Cheatsheet` table. Use `lean-goal` blocks for W chains.
- **SKELETONs:** use `/- SKELETON · <theorem name>`, then numbered steps that each state what the step does in words, with the entry refs right-aligned (`R1 → R3`, `R4, R5`). If a step is a plain tactic, name it (`ext i j`, `rw [kernel_eq_mul_entry]`). If `simp` does a step by itself, write "(automatic)". When `rw` closes the goal, say "the rewrite closes the goal". Medium problems with two parts state Part 1 at a thread entry, `kernel … = (A * B) (fpf (bm, ti)) (fpf (bn, tj))`, and Part 2 at the launch, using Part 1. Hard problems name their 2–5 milestones as lemmas inside SPEC regions and list them in the SKELETON.
- **Guide placeholders:** guides never use the problem's objects. They use `P : α → Prop` ("the rest of your goal") plus `h` to finish the example, a toy `sq`/`d` for unfolding, generic `M N : Matrix l m ℤ` and `e : ι ≃ κ`, and small stand-in kernels: `dbl`, `sqThread`, `addThread`/`addK` (an elementwise add), `tiledDot` (a tiled vector sum or dot product), a 2-bit swizzle `T := !![1,1;0,1]`, and "two rescalings in a row". New problems should add stand-ins in this style (a tiled vector op for the GEMM variants, a 1-D toy for reductions), never a copy of the spec.
- **Measured facts (re-check if the toolchain moves):**
  - E174: `rfl` closes it, and so does `simp [naive, kernel, Matrix.mul_apply]` after `ext i j`.
  - E175: `simp [← Real.exp_add]` closes the one-term identity, while `grind`, `aesop` and `exact?` do not.
  - E176: `omega` fails on `bd * b` with a variable `bd` and works with a literal 32. `simp [gid]` proves the remainder but not the quotient, because it needs `0 < bd`.
  - E177: `decide` works on concrete `ZMod 2` matrices only. `simp [S]` stops at `vecHead`; add `dotProduct, Fin.sum_univ_three`. `simp` does not know `1 + 1 = 0`, so use `CharTwo.add_cancel_right`.
  - M335: `simp`, `grind`, `aesop` and the full `simp [...]` set all fail at the tile reindexing. Only `rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]` does it. `Fintype.sum_prod_type` puts the block outside, which is the loop order; `_right` does not.
- **Recurring traps to carry forward:**
  - `rw` cannot rewrite under `∑` when the term mentions the bound variable. Use `simp only [...]` or `Finset.sum_congr rfl` plus `intro i hi`.
  - The `Matrix.of_apply` step must come before `rw [kernel]` or before the Part 1 lemma.
  - Reverse a decode with `Prod.mk.eta` and then `Equiv.apply_symm_apply`.
  - The "not type-correct under `instances` transparency" note on a failing `rw` is harmless; read the first error line instead.
  - `rw` already closes `x = x`, so a trailing `rfl` fails with "No goals".
- **What the learner flagged:** after the right-hand product is expanded, the goal has two sums, and a learner may not know which one `rw [← Equiv.sum_comp finProdFinEquiv]` rewrites. It lands on the `Fin (gk * BK)` sum, because only that one fits `Fin (?m * ?n)`. Every later problem that rewrites one of several sums, or one of several `finProdFinEquiv` occurrences (M336, H198, H200), must say in the SKELETON step or the cheatsheet entry which occurrence `rw` hits and why. When the shapes are ambiguous, use an explicit `(f := …)` or `Equiv.sum_comp (e := …)`, or `conv_rhs`. M335's R5/W3 should also get this note; I did not edit it.


**Scope:** Topic 23 covers what GPU kernel optimizations preserve: tiled and split-K GEMM (divisible, then ragged), shared-memory tree reductions, bank conflicts with padding and XOR swizzles, multistage cp.async buffer reuse, online softmax and its merge laws, FlashAttention, Welford/Chan statistics, −∞ lane masking and causal block skipping, CuTe (shape, stride) layouts, Triton GF(2) linear layouts, GPUVerify's barrier-interval race-freedom reduction, and one PTX release/acquire litmus test. Every kernel is a pure index function or a small state machine over ℕ/ℤ/ℚ/ℝ, never Float. Boundaries: rounding-error bounds stay in 07 (M103/M104/H069), and here floats appear only in the order-dependence trap. Stable softmax, LayerNorm invariances and causal attention as a model belong to 17 (M253, M264, M261); here the object is always the kernel's reorganised computation. TSO/PSO litmus tests and DRF-SC belong to 12; here only PTX scoped release/acquire is covered. Tiled-matmul traffic and roofline belong to 21; here only correctness is covered.

**Libraries and features:** Mathlib only (no physlib). Matrix: Matrix.mul_apply, Matrix.sum_apply, mulVec / `*ᵥ` (needs `open Matrix`), Matrix.mulVec_mulVec, Matrix.mulVec_add, Matrix.nonsing_inv_mul, Matrix.mul_nonsing_inv, Matrix.ext_of_mulVec_single, Matrix.mulVec_injective_iff_isUnit (gives IsUnit A, not det), Matrix.isUnit_iff_isUnit_det, top-level dotProduct. Reindexing: finProdFinEquiv (+ finProdFinEquiv_apply_val), finFunctionFinEquiv (+ finFunctionFinEquiv_symm_apply_val), Equiv.sum_comp, Fintype.sum_prod_type. Sums: Finset.sum_range_add, sum_range_succ, Fin.sum_univ_eq_sum_range, Fin.sum_univ_def, Finset.sum_mul, sum_congr, sum_eq_zero. Lists: List.foldl_append, List.range_succ, List.range_add, List.Perm.sum_eq, List.Perm.swap, List.sum_flatten, List.sum_map_add. Real.exp_add / exp_sub / exp_pos, sub_add_sub_cancel, max_assoc. WithBot ℝ with Finset.sup / sup' / Finset.coe_sup'. ZMod 2 (Field through the global Nat.fact_prime_two). Nat: add_mul_div_left, add_mul_mod_self_left, mul_add_mod, mul_mod_mul_left, mul_div_mul_left, lt_mul_div_succ, sub_mod_eq_zero_of_mod_eq, le_of_dvd, ModEq.add_left_cancel', ModEq.cancel_right_of_coprime, coprime_two_left, testBit_xor, testBit_eq_decide_div_mod_eq, xor_lt_two_pow, xor_right_injective, xor_left_injective. Function.update / update_comm / update_apply. Relation.ReflTransGen (+ head_induction_on). Int.log and round on ℚ: round_eq, Int.zpow_le_iff_le_log, Int.lt_zpow_iff_log_lt.

**Modeling rules** (every problem in this topic states these):

- Numbers: GEMM, reductions, layouts, banks and pipelines use ℕ or ℤ. Softmax, attention and Welford use ℝ. Floating point appears only in the float-trap problem, as the frozen rational model `fl p x` (p significand bits; round to nearest with Mathlib `round`, i.e. ties toward +∞; no overflow, subnormals or infinities). The GOAL says this is not IEEE ties-to-even. No Lean `Float` anywhere.
- A kernel is a pure index function. A program instance (CTA index bm/bn, thread index ti/tj, lane l) maps to the output element it writes. Grid and tile sizes are ℕ parameters fixed before any data. Every spec def carries a comment naming the CUDA/Triton/CUTLASS line it models (e.g. `if (tid < s) sdata[tid] += sdata[tid + s]`).
- Divisible sizes come first, with `Fin (g * B)` and `finProdFinEquiv : Fin g × Fin B ≃ Fin (g * B)` (value `b + B * g`). Ragged sizes are hard problems with ℕ indices and masked loads.
- Masked loads state their `other` value explicitly: 0 for GEMM operands and ⊥ (−∞) for softmax lanes. Masked stores are guarded by `i < M ∧ j < N`.
- −∞ is ⊥ in `WithBot ℝ`, and the frozen masked exponential is `expm ⊥ m = 0`, `expm ↑a m = Real.exp (a - m)`. No EReal or ENNReal. FlashAttention starts from an arbitrary real m0 instead of −∞, and its theorem holds for every m0.
- Hardware constants: warp = 32 lanes; shared memory = 32 banks of 4-byte words with bank(a) = a % 32 on word addresses. The swizzle problem is stated for 2^k banks and a 2^k × 2^k tile, with the 32-bank case (k = 5) as a corollary. Linear-layout lane ids are < 2^n. No 64-bit bank mode and no broadcast rule.
- Shared memory is `ℕ → ℤ`. A barrier phase (between two `__syncthreads`) is a function from memory to memory with simultaneous-update semantics. The tree-reduction medium proves that this equals in-place sequential execution for its phase, and the GPUVerify hard proves the general two-thread statement.
- Atomics: the arrival order of atomicAdds is a `List (Fin S)` that is a `List.Perm` of `List.finRange S`. Addition is exact over ℤ, except in the float trap.
- Pipelines: time is the ℕ iteration counter t. A stage buffer is `ℕ → ℕ` (stage ↦ id of the tile it holds). cp.async loads complete when issued (wait_group latency is out of scope). The modelled hazard is a later prefetch overwriting a stage before it is consumed (write-after-read).
- CuTe layouts are (shape, stride) index functions in CuTe's colexicographic coordinate order. Rank 2 is `L2 s0 d0 d1 x = (x % s0) * d0 + (x / s0) * d1`, and mode 0 is innermost: (s0,s1):(1,s0) is CuTe's LayoutLeft (column-major), (s0,s1):(s1,1) is LayoutRight (row-major). Rank-n layouts are lists of modes listed OUTERMOST first so that recursion is on the head, and the spec says this reverses CuTe's printed order.
- Triton linear layouts are `Matrix (Fin n) (Fin n) (ZMod 2)` acting on bit vectors. Hardware ids map to bit vectors through the frozen `bits n := finFunctionFinEquiv.symm : Fin (2^n) ≃ (Fin n → ZMod 2)` (bit i = h / 2^i % 2).
- Race model (2 threads, GPUVerify-style): an instruction writes one address `wr` with a value `f m` that depends only on its declared read set `rd`. That dependency is a proof field of the structure. The two threads' instruction lists are merged by a frozen inductive `Interleave` (nil/left/right). Thread-local registers are not modelled.
- Memory-model subset (frozen, named in the GOAL): the PTX ISA memory consistency model restricted to 2 threads, 2 locations (data, flag), st.relaxed/st.release and ld.relaxed/ld.acquire, and one scope s ∈ {.cta, .gpu} shared by both annotated ops, plus a sameCTA flag. It is a view-based operational semantics: timestamps are positions in one global message list, release writes carry the writer's view, and an acquire read joins the message view only if `sync := rel && acq && (s == gpu || sameCTA)` (a Bool, approximating 'morally strong'). The plain data accesses are weak, and PTX data-race rules are not modelled. No fences, RMWs, .sys scope, proxies or more threads. As in BUILD_SPEC §3.7, the hard version freezes only Init, Step and Safety; Inv is the learner's.
- Every problem lives in `namespace <ID>`, and no ID appears inside a spec region. Avoid Mathlib name clashes. `Rep` is Mathlib's representation type (checked), so the softmax-merge and Welford predicates are named `SRep` / `WRep`.

| ID | Title | Tier | Time | Was |
|---|---|---|---|---|
| E174 | The naive GEMM kernel is matrix multiplication | easy | 2 min |  |
| E175 | Rescaling a running exponential | easy | 2-3 min |  |
| E176 | Global thread id decodes to block and thread | easy | 2-3 min |  |
| E177 | An XOR swizzle is an involution over GF(2) | easy | 2-3 min |  |
| M335 | Tiled GEMM on a CTA grid (divisible sizes) | medium | 10-15 min |  |
| M336 | Split-K with atomics in any arrival order | medium | 15-20 min |  |
| M337 | Trap: float addition is not associative, so atomics are order-dependent | medium | 10-15 min |  |
| M338 | Shared-memory tree reduction with __syncthreads | medium | 15-20 min |  |
| M339 | Bank conflicts: odd strides and the +1 padding trick | medium | 15-20 min |  |
| M340 | XOR-swizzled shared memory: conflict-free rows and columns | medium | 10-15 min |  |
| M341 | Multistage cp.async pipeline: when is buffer reuse safe? | medium | 15-20 min |  |
| M342 | Online softmax: running max and rescaled sum | medium | 15-20 min |  |
| M343 | Merging softmax partial states (warp and CTA tree reductions) | medium | 15-20 min |  |
| M344 | Row softmax on a 32-lane warp with −∞ padding | medium | 20 min |  |
| M345 | Causal mask: skip, mask or pass each KV block | medium | 15-20 min |  |
| M346 | CuTe rank-2 layouts: non-overlapping strides are injective | medium | 15-20 min |  |
| M347 | CuTe composition with a strided layout | medium | 10 min |  |
| H198 | Tiled GEMM with ragged edges: masked loads and guarded stores | hard | 1-1.5 h |  |
| H199 | Welford and Chan: one-pass and parallel variance equal the two-pass formula | hard | 1-1.5 h |  |
| H200 | FlashAttention forward pass equals standard attention | hard | 1-1.5 h |  |
| H201 | CuTe rank-n layouts: injectivity and compact bijections | hard | 1-1.5 h |  |
| H202 | Triton linear layouts: GF(2) matrices on lane ids | hard | 1-1.5 h |  |
| H203 | Race freedom in a barrier interval implies schedule independence | hard | 45-75 min |  |
| H204 | PTX message passing: release/acquire at GPU scope | hard | 1.5-2 h |  |

#### E174 · The naive GEMM kernel is matrix multiplication

`naive_gemm_is_matrix_mul` · easy · 2 min

- **Spec:** Define `naive (A : Matrix (Fin m) (Fin k) ℤ) (B : Matrix (Fin k) (Fin n) ℤ) : Matrix (Fin m) (Fin n) ℤ := fun i j => ∑ p : Fin k, A i p * B p j`: one thread per output element, each running a full K loop. Prove `naive A B = A * B`, where `*` is Mathlib's matrix product, the reference spec for every GEMM problem in the topic.
- **Constructs:** Matrix as a function Fin m → Fin n → ℤ, Matrix.mul_apply, Matrix.ext / ext i j, ∑ over Fin k
- **Notes:** This warm-up introduces the Matrix API. The intended proof is `ext i j; simp [naive, Matrix.mul_apply]`. `rfl` also closes it (checked), which is acceptable for easy; the cheatsheet can say why (Matrix.mul is defined as a dotProduct).

#### E175 · Rescaling a running exponential

`rescaling_a_running_exponential` · easy · 2-3 min

- **Spec:** For reals x, m, m', prove `Real.exp (x - m) * Real.exp (m - m') = Real.exp (x - m')`, and the sum form `(∑ i ∈ s, Real.exp (x i - m)) * Real.exp (m - m') = ∑ i ∈ s, Real.exp (x i - m')`. The factor exp(m_old − m_new) is the correction that online softmax, the merge problem and FlashAttention multiply into their running sums.
- **Constructs:** Real.exp_add, sub_add_sub_cancel, Finset.sum_mul
- **Notes:** Corrected: `simp [← Real.exp_add]` closes the first statement outright (checked), and grind does not. The draft's trap ('rw leaves x - m + (m - m')') applies only to `rw`. The cheatsheet should show both, plus `rw [Finset.sum_mul]` followed by sum_congr for the second statement.

#### E176 · Global thread id decodes to block and thread

`thread_and_lane_index_decode` · easy · 2-3 min

- **Spec:** With `gid b t bd := t + bd * b` (threadIdx + blockDim·blockIdx), prove for `t < bd` that `gid b t bd / bd = b` and `gid b t bd % bd = t`. Then, as the warp instance, prove that `tid / 32 = w` and `tid % 32 = l` for `tid = l + 32 * w` with `l < 32`.
- **Constructs:** Nat.add_mul_div_left, Nat.add_mul_mod_self_left, Nat.div_eq_of_lt, Nat.mod_eq_of_lt
- **Notes:** Introduces the div/mod decode that the tiling, swizzle, CuTe and causal problems use. The sum is written as `t + bd * b` so that the lemma shapes match directly. The variable-bd part is not omega-closable (nonlinear); the literal-32 instance is, which is fine for easy.

#### E177 · An XOR swizzle is an involution over GF(2)

`xor_swizzle_over_gf2` · easy · 2-3 min

- **Spec:** Let `S : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![1,0,1; 0,1,0; 0,0,1]` (bit 0 ^= bit 2, the 3-bit form of `col ^ row`). Prove `S * S = 1` and that `S *ᵥ v = ![v 0 + v 2, v 1, v 2]` for every `v : Fin 3 → ZMod 2`.
- **Constructs:** ZMod 2 arithmetic (1 + 1 = 0), !![..] literals over ZMod 2, `*ᵥ` (open Matrix), decide, funext + fin_cases
- **Notes:** Introduces ZMod 2 matrices for the GF(2) hard. `decide` closes S * S = 1 (draft-checked). The second statement needs `funext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]`. Use the top-level `dotProduct`, not Matrix.dotProduct. The Nat-xor view of the same swizzle is the shared-memory swizzle medium.

#### M335 · Tiled GEMM on a CTA grid (divisible sizes)

`tiled_gemm_divisible_grid` · medium · 10-15 min

- **Spec:** Let M = gm·BM, N = gn·BN, K = gk·BK, and write fpf for finProdFinEquiv. CTA (bm, bn) with thread (ti, tj) computes `kernel bm bn ti tj = ∑ t : Fin gk, ∑ kk : Fin BK, A (fpf (bm,ti)) (fpf (t,kk)) * B (fpf (t,kk)) (fpf (bn,tj))`, which is the K loop over shared-memory tiles. The output is `Cout i j := kernel (fpf.symm i).1 (fpf.symm j).1 (fpf.symm i).2 (fpf.symm j).2`. Prove `Cout A B = A * B` over ℤ.
- **Constructs:** finProdFinEquiv, Equiv.apply_symm_apply, Equiv.sum_comp, Fintype.sum_prod_type, Matrix.mul_apply
- **Notes:** A 4-line proof exists and bare simp does not close it (draft probe). The card explains finProdFinEquiv's value formula `↑x.2 + n * ↑x.1` (tile t, offset kk ↦ kk + BK·t). Trap: Fintype.sum_prod_type splits in the order (t, kk), which matches the loop order. The ragged version is the hard problem.

#### M336 · Split-K with atomics in any arrival order

`split_k_atomic_order` · medium · 15-20 min

- **Spec:** With K = kc·S, CTA s handles the strided slice k = s + S·kk: `part s i j := ∑ kk : Fin kc, A i (fpf (kk, s)) * B (fpf (kk, s)) j`. The accumulator `accum (order : List (Fin S)) := order.foldl (fun C s => C + part s) 0` models atomicAdd in arrival order. Prove that if `order.Perm (List.finRange S)` then `accum order = A * B` over ℤ.
- **Constructs:** List.foldl with a generalized accumulator, List.Perm.sum_eq, Fin.sum_univ_def, finProdFinEquiv reindexing, Matrix.sum_apply
- **Notes:** Lesson: over ℤ the arrival order of atomics is irrelevant, provided every CTA arrives exactly once (the Perm hypothesis). The next problem shows that order matters for floats. The learner needs the helper `l.foldl (fun C s => C + f s) C0 = C0 + (l.map f).sum`, proved by list induction generalizing C0.

#### M337 · Trap: float addition is not associative, so atomics are order-dependent

`float_atomics_not_associative` · medium · 10-15 min

- **Spec:** In the frozen toy format over ℚ, `fl p x := if x = 0 then 0 else round (x / 2^(Int.log 2 |x| - p + 1)) * 2^(Int.log 2 |x| - p + 1)`, with the frozen, already-proved spec lemma `fl_of_binade` (if 2^e ≤ |x| < 2^(e+1) then fl p x = round (x / 2^(e-p+1)) * 2^(e-p+1)). Prove `¬ ∀ a b c : ℚ, fl 3 (fl 3 (a + b) + c) = fl 3 (a + fl 3 (b + c))`. Then prove that the float atomic accumulator `facc l := l.foldl (fun s x => fl 3 (s + x)) 0` is order-dependent: `∃ xs ys : List ℚ, xs.Perm ys ∧ facc xs ≠ facc ys`.
- **Constructs:** counterexample witnesses for ¬∀ and ∃, applying a binade lemma with norm_num side conditions, round_eq + norm_num floor evaluation, List.Perm.swap / List.Perm via decide-free construction
- **Notes:** Trap problem: the GOAL states that the goal is a negation. Witness: a = 1, b = c = 1/8 gives 3/2 vs 5/4. Re-verified: fl 3 (9/8) = 5/4 (a tie, rounded up) and fl 3 (11/8) = 3/2, each by `rw [fl_of_binade 3 0 _ (by norm_num [abs_of_pos]) (by norm_num [abs_of_pos]), round_eq]; norm_num`. The counterexample survives under IEEE ties-to-even as well (1 vs 5/4), and the card can say so. fl_of_binade sits proved inside the spec region (E077 precedent: a frozen proof needs no hole or skeleton). Its proof uses Int.lt_zpow_iff_log_lt and Int.zpow_le_iff_le_log. `decide` and `norm_num [fl]` fail because Int.log has no evaluator. Lists for part 2: [1, 1/8, 1/8] vs [1/8, 1/8, 1]. Rounding-error bounds stay in M103/M104/H069.

#### M338 · Shared-memory tree reduction with __syncthreads

`shared_memory_tree_reduction` · medium · 15-20 min

- **Spec:** One barrier phase with stride s is `phase s sh t := if t < s then sh t + sh (t + s) else sh t` on `sh : ℕ → ℤ`, modelling `if (tid < s) sdata[tid] += sdata[tid + s]; __syncthreads();`. `reduce 0 sh := sh` and `reduce (k+1) sh := reduce k (phase (2^k) sh)` run the strides 2^k, …, 2, 1. Prove (1) `reduce k sh 0 = ∑ t ∈ Finset.range (2^k), sh t`; (2) the simultaneous phase equals in-place sequential execution in thread order: `seqPhase s sh = phase s sh`, where `seqPhase s sh := (List.range s).foldl (fun m t => Function.update m t (m t + m (t + s))) sh`.
- **Constructs:** induction generalizing the memory, Finset.sum_range_add, pow_succ / mul_two, Finset.sum_add_distrib, foldl over List.range via List.range_succ + List.foldl_append, Function.update_apply with split_ifs
- **Notes:** Reshaped: the draft's race side condition (t ≠ t' and t ≠ t' + s) closes by omega, so it was replaced by the seqPhase equality, which is the concrete instance of why the phase is race-free. Probes: `grind [reduce, phase, Finset.sum_range_add]` fails on the inductive step. Part 2 works through the helper 'for n ≤ s the foldl over range n = fun a => if a < n then sh a + sh (a + s) else sh a' (about 10 lines, checked). Trap: part 1's induction must generalize sh, and applying the largest stride first is what makes ih match. The general schedule-independence theorem is the GPUVerify hard.

#### M339 · Bank conflicts: odd strides and the +1 padding trick

`bank_conflicts_and_padding` · medium · 15-20 min

- **Spec:** With 32 banks, `bank a := a % 32` on 4-byte word addresses. A warp access with stride s from base is conflict-free iff `Function.Injective (fun l : Fin 32 => bank (base + l.val * s))`. Prove that this holds iff `s % 2 = 1`. Corollaries for a column read of a row-major tile with row pitch P (lane l reads l·P + c): pitch 33 is conflict-free, and with pitch 32 every lane hits bank c % 32 (a 32-way conflict).
- **Constructs:** Nat.ModEq, Nat.ModEq.add_left_cancel', Nat.ModEq.cancel_right_of_coprime, Nat.coprime_two_left / Nat.Coprime.pow_right (32 = 2^5), a collision witness (lanes 0 and 16) for even s, Fin.ext
- **Notes:** `grind` fails on the iff (re-checked). Solution path: (←) congruent mod 32, cancel base, cancel s (coprime to 32), then two congruent values below 32 are equal. (→) if s is even, lanes 0 and 16 collide since 16·s ≡ 0. Named subset: 32 banks × 4 bytes, no 64-bit mode, no broadcast rule. The swizzle medium covers the other standard fix.

#### M340 · XOR-swizzled shared memory: conflict-free rows and columns

`xor_swizzled_shared_memory` · medium · 10-15 min

- **Spec:** A 2^k × 2^k tile of 4-byte words sits in shared memory with 2^k banks, `bank k a := a % 2^k`. The XOR-swizzled store puts element (r, c) at `swz k r c := r * 2^k + (c ^^^ r)`, modelling CUTLASS/Triton `col ^ row` swizzling. Prove (1) the store map `fun p : Fin (2^k) × Fin (2^k) => swz k p.1 p.2` is injective, so no two elements share a word; (2) column access (fixed c, lane r touches element (r, c)) is conflict-free, `Injective (fun r : Fin (2^k) => bank k (swz k r c))`; (3) row access (fixed r, lane c) is conflict-free; and (4) for the unswizzled layout r * 2^k + c, every lane of a column access hits bank c (a 2^k-way conflict). State the 32-bank instance (k = 5) as a corollary of (2).
- **Constructs:** Nat.mul_add_mod, Nat.mod_eq_of_lt, Nat.xor_lt_two_pow, Nat.xor_right_injective / Nat.xor_left_injective, div/mod decode (Nat.add_mul_div_left), Prod.ext / Fin.ext
- **Notes:** New entry. The bank conflict problem teaches padding through number theory; this one teaches the XOR swizzle that replaces padding (no wasted words), and it uses Nat xor rather than the GF(2) matrix view of the warm-up. Probes: `grind` fails on (2) and on (1). (2) was proved in 5 lines (Nat.mul_add_mod, Nat.mod_eq_of_lt with Nat.xor_lt_two_pow, Nat.xor_right_injective). (1) needs the row decoded by div (c ^^^ r < 2^k) and then xor cancellation (Nat.xor_left_injective). Do not state it only at k = 5 with literals, because the fixed instance with `∀ c : Fin 32` is a decide target.

#### M341 · Multistage cp.async pipeline: when is buffer reuse safe?

`multistage_pipeline_buffer_reuse` · medium · 15-20 min

- **Spec:** There are S > 0 shared-memory stages and a prefetch distance D. Stage contents are `buf : ℕ → ℕ` (stage ↦ tile id), and `load S buf j := Function.update buf (j % S) j` is the cp.async of tile j into stage j % S (complete at issue). The prologue issues tiles 0..D−1, and iteration t issues tile t + D and then computes on stage t % S. So when iteration t computes, the buffers are `bufAt S D t init := (List.range (t + D + 1)).foldl (load S) init`. Prove (1) if D < S then `∀ t init, bufAt S D t init (t % S) = t`, i.e. every iteration reads its own tile and no prefetch has overwritten it; (2) for every S > 0, with D = S iteration 0 reads tile S: `bufAt S S 0 init 0 = S`. Hence D = S − 1 is the largest safe prefetch distance.
- **Constructs:** List.foldl state machine over List.range, List.range_add + List.range_succ + List.foldl_append, a 'loads that miss stage b leave it unchanged' lemma by list induction, Function.update_apply, Nat.sub_mod_eq_zero_of_mod_eq + Nat.le_of_dvd for the variable modulus
- **Notes:** Reshaped: the draft's statement `Safe S D := ∀ t j, j % S = t % S → j ≤ t + D → j ≤ t ↔ D < S` was pure modular arithmetic with no machine in it. It is now a buffer state machine, with the iteration counter as time. Probes: `simp [bufAt]` and `grind [bufAt, load]` fail. The full author proof was checked: a keep lemma, then range (t+D+1) = range (t+1) ++ map, then (t+1+k) % S ≠ t % S for k < D < S by Nat.sub_mod_eq_zero_of_mod_eq and Nat.le_of_dvd (about 20 lines). Part 2 is range_succ plus simp [load]. The WAR hazard is the only one modelled; wait_group latency is out of scope.

#### M342 · Online softmax: running max and rescaled sum

`online_softmax_one_pass` · medium · 15-20 min

- **Spec:** Define `step (m, l) x := (max m x, l * exp (m - max m x) + exp (x - max m x))` on ℝ × ℝ. Prove for every list xs and start state (m, l) that `xs.foldl step (m, l) = (M, l * exp (m - M) + (xs.map fun y => exp (y - M)).sum)` with `M = xs.foldl max m`. Corollary: starting from (x, 1) on x :: xs, the one-pass result is the pair (max, ∑ exp(y − max)), whose second component is the softmax denominator, and the normalized values exp(y − M)/l over x :: xs sum to 1.
- **Constructs:** List.foldl induction generalizing the accumulator, Real.exp_add rescaling, max, List.sum_map / Finset-free list sums, field_simp with exp_pos
- **Notes:** The generalized statement was proved by induction with the exp identity in about 6 lines (draft probe). The trap is inducting without generalizing (m, l). Starting at (x, 1) avoids WithBot; masking is a separate problem. Topic 17's M253 covers max-subtracted softmax; this is the streaming kernel form.

#### M343 · Merging softmax partial states (warp and CTA tree reductions)

`online_softmax_merge` · medium · 15-20 min

- **Spec:** Define `comb (m₁, l₁) (m₂, l₂) := (M, l₁ * exp (m₁ - M) + l₂ * exp (m₂ - M))` with `M = max m₁ m₂`, and `SRep (m, l) xs :⇔ l = (xs.map fun x => exp (x - m)).sum`. Prove `SRep (x, 1) [x]`; `SRep a xs → SRep b ys → SRep (comb a b) (xs ++ ys)`; `comb a b = comb b a`; and `comb (comb a b) c = comb a (comb b c)`. Together these mean that any shuffle or tree order of partial results yields the same (max, denominator) pair.
- **Constructs:** a representation predicate, max_comm / max_assoc, Real.exp_add rescaling, List.map_append / List.sum_append, Prod.ext
- **Notes:** This teaches the algebraic laws behind a parallel reduction, where the previous problem teaches the sequential fold. Tier probe: bare `simp [comb]`, `grind [comb]` and `aesop` fail on assoc. `simp [comb, max_assoc, add_mul, mul_assoc, ← Real.exp_add, add_assoc]` closes it, so the work is finding the rescaling lemmas plus the SRep/append part; do not ban anything. The predicate is named SRep because `Rep` clashes with Mathlib. Insight for the cheatsheet: SRep holds for any reference point m, and the max only keeps the exponents ≤ 0.

#### M344 · Row softmax on a 32-lane warp with −∞ padding

`masked_row_softmax_warp32` · medium · 20 min

- **Spec:** A row x : Fin N → ℝ with 0 < N ≤ 32 is loaded into a warp as `lanes x l := if h : l.val < N then ↑(x ⟨l.val, h⟩) else ⊥` in `WithBot ℝ` (tl.load with mask and other = -inf). The frozen masked exponential is `expm ⊥ m = 0`, `expm ↑a m = exp (a - m)`. Prove (1) the warp max equals the row max, `Finset.univ.sup (lanes x) = ↑(Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ x)`; (2) for every m, the warp sum equals the row sum, `∑ l : Fin 32, expm (lanes x l) m = ∑ i, exp (x i - m)`; (3) padding with other = 0 is wrong: for N = 1 and x = ![-1], the zero-padded lane max is 0, not −1.
- **Constructs:** WithBot ℝ, Finset.sup vs Finset.sup', Finset.coe_sup', le_antisymm with Finset.sup_le / Finset.le_sup, splitting a Fin 32 sum into valid and masked lanes (Fin.sum_univ_eq_sum_range + Finset.sum_range_add after 32 = N + (32 − N), or Finset.sum_filter), dite on lane validity
- **Notes:** Trimmed. The draft's third part (masked softmax = exp(x i)/∑ exp(x j)) re-proves topic 17's M253(d) and pushed the problem past 20 min, so it was dropped. The zero-padding counterexample now targets the max, which is where zero padding actually breaks. Probes: `grind [lanes]` fails on (1), `simp [lanes, expm]` fails on (2), and the definitions elaborate. Trap: the Fin N element needs the ascription `(⟨l.val, h⟩ : Fin N)`. EReal is avoided because its exp lands in ℝ≥0∞.

#### M345 · Causal mask: skip, mask or pass each KV block

`causal_block_skipping` · medium · 15-20 min

- **Spec:** Block size B > 0, query row i < nb·B, and per-key contribution g : ℕ → ℝ (e.g. exp(s_ij − m)·v_j). The masked contribution of KV block bj is `masked B i g bj := ∑ c ∈ range B, if bj*B + c ≤ i then g (bj*B + c) else 0`. Prove `∑ bj ∈ range nb, masked B i g bj = ∑ bj ∈ range (i / B), ∑ c ∈ range B, g (bj*B + c) + masked B i g (i / B)`: blocks below the diagonal need no mask, blocks above it are skipped, and only the diagonal block i / B is masked (the FlashAttention-2 causal loop). Also prove the diagonal block cannot drop its mask: there exist B, i and g for which `masked B i g (i / B) ≠ ∑ c ∈ range B, g ((i / B)*B + c)`.
- **Constructs:** Finset.sum_range_add after writing nb = (i/B + 1) + r (Nat.lt_mul_div_succ / Nat.div_lt_iff_lt_mul), Finset.sum_range_succ, Finset.sum_eq_zero with if_neg, Finset.sum_congr with if_pos, Nat.div_mul_le_self, nonlinear ℕ bounds (Nat.mul_le_mul, nlinarith)
- **Notes:** Reshaped from 'skip fully masked blocks' to the full three-way split. This models the real kernel structure (unmasked off-diagonal loop, masked diagonal block), and 'below-diagonal blocks need no mask' was the missing half. Probes: grind and simp [masked] fail. Key facts: bj < i/B → bj·B + c < (i/B)·B ≤ i; bj ≥ i/B + 1 → bj·B + c ≥ (i/B + 1)·B > i. Counterexample: B = 2, i = 0, g = 1 (1 vs 2). Keep g abstract so the problem is about the block structure. Topic 17's M261 covers causal attention as a model.

#### M346 · CuTe rank-2 layouts: non-overlapping strides are injective

`cute_rank2_layout_injective` · medium · 15-20 min

- **Spec:** The layout (s0, s1):(d0, d1) sends a coordinate (c0, c1) ∈ Fin s0 × Fin s1 to c0·d0 + c1·d1, where mode 0 is CuTe's innermost mode. Prove that if 0 < d0 and (s0 − 1)·d0 < d1 the map is injective. Derive that CuTe's LayoutLeft (s0, s1):(1, s0) (column-major) and LayoutRight (s0, s1):(s1, 1) (row-major) are injective; the second needs the main theorem applied through Prod.swap. Prove that the overlapping layout (2, 2):(1, 1) is not injective.
- **Constructs:** Function.Injective on a product of Fin types, Prod.ext / Fin.ext, the cancellation lemma c·d + r = c'·d + r' with r, r' < d → c = c' (Nat.add_mul_div_left / Nat.div_eq_of_lt), Prod.swap composition, explicit collision witnesses
- **Notes:** Fixed: the draft called (1, s0) row-major and (s1, 1) column-major, which is backwards in CuTe's colex convention. It also did not say that LayoutRight does not satisfy the hypothesis directly, since (s0 − 1)·s1 < 1 fails. Probe: `intro x y hxy; grind` fails on the main injectivity (draft). Trap: the bound c0·d0 ≤ (s0 − 1)·d0 < d1 needs Nat.le_pred_of_lt and Nat.mul_le_mul_right; 0 < d0 is needed because d0 = 0 also satisfies the stride inequality. The rank-n generalization is the hard problem.

#### M347 · CuTe composition with a strided layout

`cute_layout_composition` · medium · 10 min

- **Spec:** A rank-2 layout read at a linear index is `L2 s0 d0 d1 x := (x % s0) * d0 + (x / s0) * d1`. Prove CuTe's composition rule for B = (n):(r) when the stride divides the inner shape (s0 = r·q, 0 < r): `∀ x, L2 (r*q) d0 d1 (r*x) = L2 q (r*d0) d1 x`, so A ∘ B is the layout (q, s1):(r·d0, d1). Prove that the divisibility condition matters: for A = (4, 2):(1, 10) and B = (3):(3), `¬ ∃ d, ∀ i < 3, L2 4 1 10 (3*i) = i*d`, since the offsets 0, 3, 12 form no single-mode layout.
- **Constructs:** Nat.mul_mod_mul_left, Nat.mul_div_mul_left, ring, refuting an existential by specializing to i = 1 and i = 2, then omega
- **Notes:** Re-checked: `simp [L2]` and `grind [L2]` fail on the rule; `simp [L2, Nat.mul_mod_mul_left, Nat.mul_div_mul_left _ _ hr]; ring` closes it. The counterexample closes by `rintro ⟨d, hd⟩; have h1 := hd 1 …; have h2 := hd 2 …; simp [L2] at h1 h2; omega`. Low end of medium, and the first candidate to merge into the rank-2 problem if the topic must shrink. Do not use compact column-major A in the rule (it is the identity).

#### H198 · Tiled GEMM with ragged edges: masked loads and guarded stores

`tiled_gemm_ragged_masked` · hard · 1-1.5 h

- **Spec:** Take any M, N, K and tile sizes 0 < BM, BN, BK. The grid is `cdiv M BM × cdiv N BN` CTAs with `cdiv a b := (a + b - 1) / b`. Masked loads are `ldA i k := if h : i < M ∧ k < K then A ⟨i,_⟩ ⟨k,_⟩ else 0` (likewise ldB), and `acc bm bn ti tj := ∑ t ∈ range (cdiv K BK), ∑ kk ∈ range BK, ldA (bm*BM+ti) (t*BK+kk) * ldB (t*BK+kk) (bn*BN+tj)` over ℤ. Prove that every output (i, j) with i < M, j < N is stored by exactly one program instance (∃! (bm, bn, ti, tj) with bm < cdiv M BM, bn < cdiv N BN, ti < BM, tj < BN, bm·BM + ti = i and bn·BN + tj = j), and that `acc (i/BM) (j/BN) (i%BM) (j%BN) = (A * B) ⟨i,_⟩ ⟨j,_⟩`.
- **Constructs:** ceil-division bounds, Finset.sum_range_add with induction on the number of tiles, zero padding via Finset.sum_eq_zero, Fin.sum_univ_eq_sum_range, div/mod uniqueness (Nat.div_add_mod, Nat.add_mul_div_left), ExistsUnique, dite for masked loads
- **Milestones:**
  1. cdiv_bound: 0 < b → a ≤ cdiv a b * b, and i < M → i / BM < cdiv M BM
  2. tile_sum: ∑ t ∈ range g, ∑ kk ∈ range B, f (t*B + kk) = ∑ k ∈ range (g*B), f k
  3. pad_sum: K ≤ L → (∀ k, K ≤ k → f k = 0) → ∑ k ∈ range L, f k = ∑ k ∈ range K, f k
  4. masked_dot: for i < M, j < N, ∑ k ∈ range K, ldA i k * ldB k j = (A * B) ⟨i,_⟩ ⟨j,_⟩ (via Fin.sum_univ_eq_sum_range)
- **Notes:** Solution path (one line): tile_sum by induction on g with sum_range_add, pad_sum by splitting range L = range (K + (L − K)), then masked_dot, then store uniqueness from the div/mod uniqueness of i = bm·BM + ti with ti < BM. This generalizes the divisible medium (ℕ indices instead of finProdFinEquiv). The output spec stays an index-function statement, not a mutable C.

#### H199 · Welford and Chan: one-pass and parallel variance equal the two-pass formula

`welford_chan_variance` · hard · 1-1.5 h

- **Spec:** The state is `W := {n : ℕ, mean : ℝ, m2 : ℝ}`. The frozen Welford push is `push s x := ⟨s.n+1, mean', s.m2 + (x - s.mean) * (x - mean')⟩` with `mean' := s.mean + (x - s.mean)/(s.n+1)`, and `welford xs := xs.foldl push ⟨0,0,0⟩`. The frozen Chan merge is `chan a b := if a.n + b.n = 0 then ⟨0,0,0⟩ else ⟨a.n+b.n, a.mean + δ*b.n/n, a.m2 + b.m2 + δ^2*a.n*b.n/n⟩` with δ = b.mean − a.mean and n = a.n + b.n as a real. With `mu xs := xs.sum / xs.length`, prove (1) `(welford xs).n = xs.length ∧ (welford xs).mean = mu xs ∧ (welford xs).m2 = (xs.map fun x => (x - mu xs)^2).sum` (the two-pass formula, so m2/n is the population variance); (2) `chan (welford xs) (welford ys) = welford (xs ++ ys)`. Hence any warp or CTA merge tree of per-thread Welford states (LayerNorm statistics kernels) yields the two-pass mean and variance.
- **Constructs:** foldl induction with an invariant in sufficient statistics (n, Σx, Σx²), generalizing the start state together with a prefix, push_cast, field_simp + ring with case splits on empty lists, a two-pass expansion lemma by list induction, structure equality via the field invariant
- **Milestones:**
  1. two_pass: (xs.map fun x => (x - c)^2).sum = (xs.map (·^2)).sum - 2*c*xs.sum + xs.length * c^2
  2. WRep s xs := s.n = xs.length ∧ s.mean = xs.sum / xs.length ∧ s.m2 = (xs.map (·^2)).sum - xs.sum^2 / xs.length; push_rep: WRep s xs → WRep (push s x) (xs ++ [x])
  3. welford_rep: WRep (welford xs) xs (generalize: WRep s pre → WRep (xs.foldl push s) (pre ++ xs))
  4. chan_rep: WRep a xs → WRep b ys → WRep (chan a b) (xs ++ ys), and WRep determines the state, so (2) follows
- **Notes:** Moved from medium: the push invariant, the foldl generalization and the two-pass link are three lemmas with field_simp case splits, so 20 min was not honest. Chan's merge was added, since parallel LayerNorm kernels need it and its algebra (δ² n_a n_b / n) differs from the softmax rescaling. Probes: the chan step preserving WRep goes through with case splits on xs = [] / ys = [] followed by field_simp; ring (m2 field checked, mean field needs a small div_mul_cancel fix), and `grind [WRep, chan]` fails. WRep must use the division form: the multiplied-out form leaves m2 unconstrained at n = 0 (found in the probe). Name it WRep, not Rep (Mathlib clash). Solution path: two_pass by list induction and ring, then push_rep via field_simp, welford_rep by induction generalizing the state and prefix, chan_rep, then W equality by cases on the structure.

#### H200 · FlashAttention forward pass equals standard attention

`flash_attention_forward` · hard · 1-1.5 h

- **Spec:** For one query row, keys and values are pairs (score s_j, value v_j : Fin d → ℝ), split into blocks `blocks : List (List (ℝ × (Fin d → ℝ)))`. Standard attention is `attn kv := (1 / Σ exp s_j) • Σ exp s_j • v_j`, which is 0 for kv = []. The frozen `blockStep` updates the state (m, l, o) with the block's running max m' = foldl max m (block scores): l' = l·exp(m − m') + Σ_blk exp(s − m') and o' = exp(m − m')•o + Σ_blk exp(s − m')•v. Then `flash m0 blocks := let s := blocks.foldl blockStep ⟨m0, 0, 0⟩; (1 / s.l) • s.o`. Prove `flash m0 blocks = attn blocks.flatten` for every real m0, and that every exponent the kernel evaluates is ≤ 0: every score in a block is ≤ the block's new running max, and the old max is ≤ the new one.
- **Constructs:** a state invariant over nested lists, List.foldl_append / List.flatten_cons / List.sum_flatten, smul algebra on Fin d → ℝ (smul_smul, List smul_sum), Real.exp_add rescaling, cancelling the common factor exp(−m) in the final division
- **Milestones:**
  1. block_inv: if s.l = Σ_{seen} exp(p.1 − s.m) and s.o = Σ_{seen} exp(p.1 − s.m)•p.2, the same holds for blockStep s blk with seen ++ blk
  2. fold_inv: the invariant holds after blocks.foldl blockStep ⟨m0,0,0⟩ with seen = blocks.flatten
  3. normalize: for any m, (1/Σ exp(s − m)) • Σ exp(s − m)•v = attn kv (both sides are 0 for kv = [])
  4. step_max: m ≤ (blockStep s blk).m and ∀ p ∈ blk, p.1 ≤ (blockStep s blk).m
- **Notes:** Draft probe: the definitions elaborate. Solution path: block_inv from the rescaling identity plus vector smul, fold_inv by list induction generalizing the state, then normalize by pulling exp(−m) out of both sums. Over the online-softmax medium it adds the output accumulator and the block structure. The last milestone was restated per step, which is what 'every exponent ≤ 0' means for the kernel. The causal variant is left out because the causal medium covers the mask.

#### H201 · CuTe rank-n layouts: injectivity and compact bijections

`cute_rank_n_layouts` · hard · 1-1.5 h

- **Spec:** A layout is a list of modes (shape, stride) listed outermost first, with `offset ((s,d)::ms) (c::cs) = c*d + offset ms cs` and 0 on mismatched lengths. `Valid ms c` says the lengths match and c_k < s_k. `maxOff ms := Σ (s − 1)·d`, and `NonOverlap ((s,d)::ms) := maxOff ms < d ∧ NonOverlap ms`. Prove that NonOverlap implies offset is injective on valid coordinates. Then let `Compact ((s,d)::ms) := d = (ms.map Prod.fst).prod ∧ Compact ms`, i.e. each stride is the product of the shapes inside it. Prove that a compact layout is a bijection from valid coordinates onto range (∏ shapes): injective, every image < ∏ s, and every x < ∏ s is hit.
- **Constructs:** recursive Prop definitions over lists, list induction with simultaneous case analysis on coordinates, the cancellation lemma c·d + r = c'·d + r' with r, r' < d, the bound offset ≤ maxOff for valid coordinates, a div/mod construction of preimages
- **Milestones:**
  1. offset_le: Valid ms c → offset ms c ≤ maxOff ms
  2. cancel: r < d → r' < d → c*d + r = c'*d + r' → c = c' ∧ r = r'
  3. offset_injective by induction on ms using offset_le and cancel
  4. compact_surj: Compact ms → x < (ms.map Prod.fst).prod → ∃ c, Valid ms c ∧ offset ms c = x, with head coordinate x / d and the rest from x % d
- **Notes:** Draft probe: the definitions elaborate. The spec says that outermost-first is CuTe's printed order reversed. NonOverlap is only a sufficient condition (CuTe's full criterion sorts modes by stride; out of scope). Solution path: induction on the mode list, where Valid's mismatched-length case is False; compact injectivity follows from offset_injective because Compact implies maxOff ms = ∏ − 1 < d. The rank-2 medium is the fixed small instance.

#### H202 · Triton linear layouts: GF(2) matrices on lane ids

`gf2_linear_layouts_on_lane_ids` · hard · 1-1.5 h

- **Spec:** With `bits n := finFunctionFinEquiv.symm : Fin (2^n) ≃ (Fin n → ZMod 2)` and `apply L h := (bits n).symm (L *ᵥ bits n h)` for `L : Matrix (Fin n) (Fin n) (ZMod 2)`, prove (1) composition is matrix product, `apply (L₂ * L₁) = apply L₂ ∘ apply L₁`; (2) layouts are XOR-linear on hardware ids, `(apply L ⟨h.val ^^^ h'.val, Nat.xor_lt_two_pow h.isLt h'.isLt⟩).val = (apply L h).val ^^^ (apply L h').val`; (3) a layout is a bijection on ids iff it is invertible, `Function.Bijective (apply L) ↔ IsUnit L.det`; (4) layout conversion (Triton convert_layout): if `IsUnit LB.det`, then `(∀ v, LB *ᵥ (C *ᵥ v) = LA *ᵥ v) ↔ C = LB⁻¹ * LA`, and for the warm-up's 3-bit swizzle S, converting from S to the identity layout is S itself.
- **Constructs:** Equiv.symm_apply_apply / apply_symm_apply, Matrix.mulVec_mulVec, Matrix.mulVec_add, finFunctionFinEquiv_symm_apply_val, Nat.testBit_eq_decide_div_mod_eq + Nat.testBit_xor, ZMod.val_injective / ZMod.val_add, Equiv.comp_bijective / Equiv.bijective_comp, Matrix.mulVec_injective_iff_isUnit + Matrix.isUnit_iff_isUnit_det, Finite.injective_iff_surjective, Matrix.ext_of_mulVec_single, Matrix.nonsing_inv_mul / mul_nonsing_inv, decide on ZMod 2 matrices
- **Milestones:**
  1. bits_val: (bits n h i).val = h.val / 2 ^ i.val % 2
  2. bits_xor: bits n ⟨h ^^^ h', _⟩ = bits n h + bits n h' (bitwise XOR is vector addition)
  3. bits_symm_add: ((bits n).symm (u + v)).val = ((bits n).symm u).val ^^^ ((bits n).symm v).val
  4. mulVec_bijective_iff: Function.Bijective L.mulVec ↔ IsUnit L.det
- **Notes:** The conversion medium was folded in as part (4): alone it was about 3 lines (existence is one simp with mul_nonsing_inv, uniqueness is ext_of_mulVec_single plus nonsing_inv_mul, both re-checked), which is too thin for a medium. Re-checked: (1) closes with `funext h; simp [apply, Matrix.mulVec_mulVec]`, which is fine as one part of a hard. (2) and (3) are not closed by simp. The XOR part (2) is the real work: bits_symm_add applied to L *ᵥ (u + v) = L *ᵥ u + L *ᵥ v. Use ZMod.val, not a Fin coercion (draft: the Fin-typed coercion failed). Solution path: milestones 1–3 by testBit case analysis (about 25 lines in the draft probe), then (3) via Equiv.comp_bijective and mulVec_injective_iff_isUnit, then (4) in 5 lines.

#### H203 · Race freedom in a barrier interval implies schedule independence

`gpuverify_two_thread_reduction` · hard · 45-75 min

- **Spec:** An instruction is `Op := {wr : ℕ, rd : Finset ℕ, f : (ℕ → ℤ) → ℤ, dep : ∀ m m', (∀ a ∈ rd, m a = m' a) → f m = f m'}`, executed as `Function.update m wr (f m)`. A thread is a `List Op`, run left to right by `runP`. `Interleave p q z` is the frozen inductive merge (nil / left / right) of two threads' instruction lists. `RaceFree p q := ∀ x ∈ p, ∀ y ∈ q, x.wr ≠ y.wr ∧ x.wr ∉ y.rd ∧ y.wr ∉ x.rd`. Prove that RaceFree p q and Interleave p q z give `runP z m = runP q (runP p m)` for every m: every interleaving within the barrier interval equals the sequential one, as in GPUVerify's two-thread reduction. Then show that racy pairs break this: two writes of different constants to one address have interleavings with different final memories.
- **Constructs:** structures with a proof field, Function.update_comm / update_apply, induction on an inductive relation generalizing the memory, commuting one op past a whole program, a concrete counterexample with two Interleave derivations
- **Milestones:**
  1. op_comm: x.wr ≠ y.wr → x.wr ∉ y.rd → y.wr ∉ x.rd → y.run (x.run m) = x.run (y.run m) (uses dep twice and update_comm)
  2. op_past: (∀ x ∈ p, footprints of x and y disjoint) → runP p (y.run m) = y.run (runP p m)
  3. main theorem by induction on Interleave: the left case is immediate, the right case uses op_past
- **Notes:** Draft probe: the whole positive theorem compiled sorry-free in about 30 lines, so 45-75 min is honest. Solution path: op_comm, then op_past by list induction, then induction on Interleave generalizing m. Frozen: 2 threads only (GPUVerify's pairwise argument), no thread-local registers, values depend only on the declared read set. BUILD_SPEC §13: Dafny/Verus GPU problems take this lemma as a pre-proved spec fact. Here the learner proves it once.

#### H204 · PTX message passing: release/acquire at GPU scope

`ptx_message_passing_litmus` · hard · 1.5-2 h

- **Spec:** This uses the frozen view-based model of the named PTX subset (see the modeling rules). T0 runs `st data 1; st{.release?} flag 1` and T1 runs `ld{.acquire?} r1 flag; ld r2 data`. Config `c` fixes rel, acq, the shared scope ∈ {cta, gpu} and sameCTA, with `c.sync := rel && acq && (scope == gpu || sameCTA)`. Steps are the frozen inductive `Step c` over states (message list, pcs, per-thread views, registers). They start from `init`, whose messages are data = 0 at timestamp 0 and flag = 0 at timestamp 1. Prove (Safety) that if c.sync, every state reachable by ReflTransGen with pc1 = 2 and r1 = 1 has r2 = 1. Prove (allowed) that if c.sync = false, some reachable state has pc0 = pc1 = 2, r1 = 1 and r2 = 0; this covers relaxed, release without acquire, and .cta scope across CTAs.
- **Constructs:** inductive step relations, Relation.ReflTransGen induction with a learner-defined inductive invariant, structure update syntax, List.getElem on the message list, Function.update views, explicit execution witnesses
- **Milestones:**
  1. Inv (declared outside the spec with a hole): message-list shape determined by pc0 (a prefix of [data0, flag0, data1, flag1]) ∧ (c.sync → the flag = 1 message carries view(data) ≥ 2) ∧ (c.sync → pc1 ≥ 1 ∧ r1 = 1 → T1's data view ≥ 2)
  2. inv_init: Inv init
  3. inv_step: Inv s → Step c s s' → Inv s'
  4. inv_safe: Inv s → s.pc1 = 2 → s.r1 = 1 → s.r2 = 1 (any data message at timestamp ≥ 2 has value 1); allowed witness: wData, wFlag, rFlag at timestamp 3, rData at timestamp 0
- **Notes:** Following BUILD_SPEC §3.7 for hard protocol problems, only Init, Step and Safety are frozen. Inv is the learner's (hole), and the milestones are its three obligations; the draft froze too little structure in the milestones. Draft probe: the definitions elaborate and the allowed witness is proved; sync must be a Bool (the Prop version had no Decidable instance in the `if`). Solution path: define Inv, prove inv_step by cases on Step with simp_all on the list indices, then the forbidden outcome by ReflTransGen induction. The card names what is out of scope: fences, RMW, .sys, proxies, more than 2 threads, PTX data-race rules for the weak data accesses. Boundary: topic 12 has MP under TSO/PSO buffers; this one is scoped release/acquire with views.

**Features checked at the pin:**

| Feature | OK | Evidence |
|---|---|---|
| Matrix product entry; naive GEMM is definitionally Matrix.mul | yes | #check Matrix.mul_apply, Matrix.sum_apply ok. Reviewer probe: `(fun i j => ∑ p : Fin 3, A i p * B p j : Matrix (Fin 2) (Fin 4) ℤ) = A * B := rfl` compiles, so the easy warm-up also closes by rfl (fine for easy) |
| Fin product reindexing for tiles | yes | Reviewer #check: finProdFinEquiv_apply_val : ↑(finProdFinEquiv x) = ↑x.2 + n * ↑x.1; Equiv.sum_comp : ∑ i, g (e i) = ∑ i, g i; Fintype.sum_prod_type : ∑ x, f x = ∑ x, ∑ y, f (x, y). Draft probe: divisible CTA-grid GEMM in 4 lines; bare simp fails |
| Range/list sums and folds | yes | Reviewer #check: Finset.sum_range_add : ∑ x ∈ range (n + m), f x = ∑ range n + ∑ x ∈ range m, f (n + x); Fin.sum_univ_eq_sum_range; Fin.sum_univ_def; List.range_add : range (n + m) = range n ++ map (n + ·) (range m); List.range_succ; List.foldl_append; List.Perm.sum_eq; List.Perm.swap; List.sum_flatten; List.sum_map_add |
| Toy float model fl over ℚ with Int.log and round (re-verified) | yes | Reviewer probe: `fl p x := if x = 0 then 0 else round (x / 2 ^ (Int.log 2 \|x\| - p + 1)) * 2 ^ (Int.log 2 \|x\| - p + 1)`; fl_of_binade (2^e ≤ \|x\| < 2^(e+1) → fl p x = round (x / 2^(e-p+1)) * 2^(e-p+1)) proved in 7 lines via Int.lt_zpow_iff_log_lt, Int.zpow_le_iff_le_log, omega, simp [fl]. Then `fl 3 (9/8) = 5/4` and `fl 3 (11/8) = 3/2` by `rw [fl_of_binade 3 0 _ (by norm_num [abs_of_pos]) (by norm_num [abs_of_pos]), round_eq]; norm_num`. Int.log_eq_iff does not exist |
| Shared-memory tree reduction and in-place phase (re-verified) | yes | Reviewer probe: `grind [reduce, phase, Finset.sum_range_add]` fails on the inductive step. seq_aux (foldl over List.range n of `update m t (m t + m (t + s))` = `fun a => if a < n then sh a + sh (a+s) else sh a` for n ≤ s) proved by induction n; rw [List.range_succ, List.foldl_append, ih]; funext; simp only [update_apply]; split_ifs <;> first \| omega \| (subst_vars; simp_all). seqPhase s sh = phase s sh follows |
| Reshaped pipeline buffer model (re-verified) | yes | Reviewer probe: load S buf j := update buf (j % S) j; bufAt S D t init := (List.range (t+D+1)).foldl (load S) init. `simp [bufAt]` and `grind [bufAt, load]` fail. Proved: keep lemma (foldl of loads none ≡ b mod S leaves buf b), D < S → bufAt S D t init (t % S) = t via List.range_add + List.range_succ + Nat.sub_mod_eq_zero_of_mod_eq + Nat.le_of_dvd + omega (~20 lines), and bufAt S S 0 init 0 = S by range_succ; simp [load] |
| XOR swizzle bank lemma (new problem) | yes | Reviewer probe: swz k r c := r * 2^k + (c ^^^ r); bank k a := a % 2^k. `grind` fails on both the column-access injectivity and the store-map injectivity. Column injectivity proved in 5 lines: simp only [bank, swz, Nat.mul_comm _ (2^k), Nat.mul_add_mod]; Nat.mod_eq_of_lt with Nat.xor_lt_two_pow; Fin.ext (Nat.xor_right_injective h). #check Nat.xor_right_injective, Nat.xor_left_injective, Nat.xor_xor_cancel_left, Nat.mul_add_mod ok; Nat.xor_cancel_left does NOT exist |
| Softmax merge laws: tier honesty (re-verified) | yes | Reviewer probe: comb assoc is not closed by `simp [comb]`, `grind [comb]` or `aesop (add norm unfold comb)`. It is closed by `simp [comb, max_assoc, add_mul, mul_assoc, ← Real.exp_add, add_assoc]`, so medium = finding the rescaling lemmas plus the Rep/append part |
| Real.exp rescaling | yes | Real.exp_add, Real.exp_sub : exp (x - y) = exp x / exp y, sub_add_sub_cancel : a - b + (b - c) = a - c. Reviewer probe: `simp [← Real.exp_add]` closes exp (x - m) * exp (m - m') = exp (x - m'); grind fails. Draft probe: online-softmax fold invariant by list induction generalizing m l |
| WithBot ℝ masked lanes (re-verified statement) | yes | Reviewer probe: lanes x l := if h : l.val < N then ((x ⟨l.val, h⟩ : ℝ) : WithBot ℝ) else ⊥ and expm by pattern match on ⊥ / (a : ℝ) elaborate. `grind [lanes]` fails on univ.sup (lanes x) = ↑(univ.sup' ⟨⟨0,hN⟩, mem_univ _⟩ x). `simp [lanes, expm]` fails on the lane-sum statement. Finset.coe_sup' : ↑(s.sup' H f) = s.sup (WithBot.some ∘ f) |
| Causal block split: tier honesty | yes | Reviewer probe: ∑ bj ∈ range nb, masked B i g bj = ∑ bj ∈ range (i / B), ∑ c ∈ range B, g (bj*B + c) + masked B i g (i / B) (with 0 < B, i < nb * B) is not closed by grind or simp [masked]. Nat.lt_mul_div_succ : 0 < b → a < b * (a / b + 1) exists |
| CuTe composition rule (re-verified) | yes | Reviewer probe: `simp [L2]` and `grind [L2]` fail on L2 (r*q) d0 d1 (r*x) = L2 q (r*d0) d1 x. `simp [L2, Nat.mul_mod_mul_left, Nat.mul_div_mul_left _ _ hr]; ring` closes it. Counterexample ¬ ∃ d, ∀ i < 3, L2 4 1 10 (3*i) = i*d closes by specializing i = 1, 2; simp [L2] at h1 h2; omega |
| Rank-2 layout injectivity not closed by grind | yes | Draft probe: Injective (fun c : Fin s0 × Fin s1 => c.1.val * d0 + c.2.val * d1) with (s0 - 1) * d0 < d1: `intro x y hxy; grind` fails |
| Bank-conflict number theory | yes | Reviewer probe: `grind` fails on Injective (fun l : Fin 32 => (base + l.val * s) % 32) ↔ s % 2 = 1. #check Nat.ModEq.cancel_right_of_coprime : m.gcd c = 1 → a * c ≡ b * c [MOD m] → a ≡ b [MOD m]; Nat.ModEq.add_left_cancel'; Nat.coprime_two_left : Coprime 2 n ↔ Odd n |
| GF(2) conversion: existence and uniqueness (re-verified) | yes | Reviewer probe: `aesop` and `grind` fail on uniqueness (∀ v, LB *ᵥ (C *ᵥ v) = LA *ᵥ v) → C = LB⁻¹ * LA. Proved by `have : LB * C = LA := Matrix.ext_of_mulVec_single fun i => by rw [← Matrix.mulVec_mulVec, h]; rw [← this, ← mul_assoc, Matrix.nonsing_inv_mul _ hB, one_mul]`. Existence is `simp [Matrix.mulVec_mulVec, ← mul_assoc, Matrix.mul_nonsing_inv _ hB]`, and the same simp without mul_nonsing_inv fails. Thin for a medium, so it was folded into the GF(2) hard |
| GF(2) lane-id hard statements (re-verified) | yes | Reviewer probe: bits/apply elaborate. The XOR statement `(apply L ⟨h.val ^^^ h'.val, Nat.xor_lt_two_pow h.isLt h'.isLt⟩).val = (apply L h).val ^^^ (apply L h').val` elaborates and `simp [apply, bits]` fails. `Bijective (apply L) ↔ IsUnit L.det` is not closed by simp [apply]. Composition `apply (L₂ * L₁) = apply L₂ ∘ apply L₁` IS closed by `funext h; simp [apply, Matrix.mulVec_mulVec]`, so it stays only as a part of the hard. #synth Fact (Nat.Prime 2) = Nat.fact_prime_two |
| Bits of ids via finFunctionFinEquiv | yes | Reviewer #check: finFunctionFinEquiv_symm_apply_val : ↑(finFunctionFinEquiv.symm a b) = ↑a / m ^ ↑b % m; Nat.testBit_eq_decide_div_mod_eq; Nat.testBit_xor; Nat.xor_lt_two_pow : x < 2^n → y < 2^n → x ^^^ y < 2^n. Draft probe: bits_xor via ZMod.val_injective and testBit case analysis |
| Welford + Chan merge invariant (new hard; re-verified core step) | yes | Reviewer probe: structure W {n : ℕ, mean m2 : ℝ}; chan with if a.n + b.n = 0 then ⟨0,0,0⟩. WRep s xs := s.n = len ∧ s.mean = sum/len ∧ s.m2 = Σx² − sum²/len (division form, so the empty list forces 0; the multiplied-out form fails because it leaves m2 unconstrained at n = 0). The chan step preserves WRep: the m2 field closed by case splits on xs/ys empty and then field_simp; ring; the mean field needs a small div_mul_cancel fix. `grind [WRep, chan]` fails. Name clash: `Rep` is Mathlib's representation type (error 'Rep has already been declared') |
| Welford push step algebra | yes | Draft probe: push preserves (n = len, mean*n = Σx, m2 = Σx² − (Σx)²/len) via simp only [List.sum_append, ...]; push_cast; field_simp; ring, with a case split on len = 0 |
| Function.update commutation (race freedom) | yes | Reviewer #check Function.update_comm : a ≠ b → update (update f a v) b w = update (update f b w) a v. Draft probe: Op structure with a dep field, inductive Interleave, op_comm, op_past and schedule_independent compiled sorry-free (~30 lines) |
| PTX MP operational model | yes | Draft probe (not re-run by reviewer): Msg/St/Cfg structures, inductive Step with List.getElem, Cfg.sync as Bool (a Prop version had no Decidable instance in the `if`); the allowed witness was proved with Relation.ReflTransGen.tail chains. Reviewer #check: Relation.ReflTransGen.head_induction_on exists |
| FlashAttention / CuTe rank-n definitions elaborate | yes | Draft probe: FState/blockStep/flash over List (List (ℝ × (Fin d → ℝ))) and CuTe offset/Valid/maxOff/NonOverlap recursive defs elaborate (not re-run) |
| Names that do not exist (keep off cards) | **no** | Unknown at the pin: Int.log_eq_iff, Nat.testBit_to_div_mod, Matrix.dotProduct (use top-level dotProduct), div_add_div_same, ZMod.natCast_self_eq_zero, Matrix.toLin'_injective (draft), Nat.xor_cancel_left (reviewer). `Rep` exists but is Mathlib's representation type, so do not reuse it |

**Open questions for the topic pilot:**

- Size is now 4 easy, 13 medium and 7 hard, against targets of 3/10/6. Every entry teaches something distinct. If the topic must shrink, cut in this order: cute_layout_composition (merge into cute_rank2_layout_injective as a part), then xor_swizzled_shared_memory, then the thread_and_lane_index_decode warm-up (its decode lemmas would move into the tiling cards).
- IDs: BUILD_SPEC §3.2 settles the numbering question (warm-ups appended from E128 in topic order, mediums and hards appended per topic). Changing the counts (mediums 14 → 13, hards 6 → 7) shifts the planned IDs of topics 24–25 in plan/catalog/lean/23_gpu_kernels.md (draft table E165–E168, M313–M326, H180–H185). Gaps are allowed until the Phase 3 densify pass, so the orchestrator should reassign IDs from this catalog.
- Warp XOR-butterfly all-reduce (__shfl_xor_sync) is still left out. Over ℕ lane ids it needs aligned-block sums for xor with 2^r. A model with lanes as (Fin k → ZMod 2), where xor is vector addition, would make it a feasible 8th hard; decide whether it is wanted.
- PTX: the subset uses one scope shared by both annotated ops and approximates 'morally strong' as (scope = gpu ∨ sameCTA). Confirm this, or give each op its own scope, with sync requiring both scopes to contain both threads (a larger frozen spec).
- Welford moved to hard and gained Chan's merge, which overlaps in spirit with online_softmax_merge (merge laws for partial states). The algebra and the lemma set differ. Confirm that both should stay, or drop Chan's part (2) and keep Welford as a 45-60 min hard.

<details><summary>Reviewer's changes to the draft</summary>

- Welford moved from medium to hard and gained Chan's merge as `welford_chan_variance`. The push invariant, the foldl generalization and the two-pass link with field_simp case splits do not fit 20 min. The chan step was probed, and the probe showed the invariant must use the division form; `Rep` clashes with Mathlib, so the predicate is WRep.
- gf2_layout_conversion was folded into the GF(2) hard as part (4). Re-probed, it is about 3 lines: existence by one simp with mul_nonsing_inv, uniqueness by ext_of_mulVec_single plus nonsing_inv_mul.
- Added the medium `xor_swizzled_shared_memory` (CUTLASS/Triton col^row swizzle, conflict-free rows and columns, stated for 2^k banks so it is not decide-closable). It links the bank model to XOR, which no other entry did. Probed: grind fails, and the column lemma has a 5-line proof.
- Reshaped `multistage_pipeline_buffer_reuse` from a pure modular-arithmetic iff into a buffer state machine (stage contents, a cp.async load = Function.update, iteration counter as time). Proved D < S → each iteration reads its own tile, and D = S breaks at t = 0. The author path was fully probed, and simp and grind fail.
- Reshaped `shared_memory_tree_reduction`. The race side condition (closable by omega) was replaced with the theorem that the simultaneous phase equals in-place sequential execution in thread order (probed).
- Reshaped `causal_block_skipping` into the full FlashAttention-2 three-way split: unmasked below the diagonal, masked diagonal, skipped above. The draft had only the skipping half.
- Trimmed `masked_row_softmax_warp32`. Dropped the softmax-equality part, which duplicated topic 17's M253(d) and overran 20 min. The zero-padding counterexample now targets the max (x = ![-1] gives 0 instead of −1), which is where zero padding actually fails.
- Fixed `cute_rank2_layout_injective`. The CuTe naming was inverted: (1, s0) is LayoutLeft/column-major and (s1, 1) is LayoutRight/row-major. The card now notes that LayoutRight needs the theorem through Prod.swap.
- Corrected easy notes. `rfl` closes the naive GEMM equality, and `simp [← Real.exp_add]` closes the rescaling identity, so the draft's 'rw leaves x − m + (m − m′)' trap applies only to rw. thread_and_lane_index_decode now writes gid as `t + bd * b` so the Nat lemma shapes match.
- GF(2) hard: recorded that part (1) (composition = product) closes by `funext; simp [apply, Matrix.mulVec_mulVec]`. That is acceptable only as one part of the hard.
- PTX hard: milestones restated per BUILD_SPEC §3.7. Inv is the learner's hole, and Init/Step/Safety are frozen. Its boundary with topic 12's TSO/PSO MP litmus tests is stated.
- FlashAttention hard: the last milestone was restated as a per-step bound, which is what 'every exponent evaluated is ≤ 0' means.
- Float trap: re-verified fl_of_binade and the 9/8 → 5/4 and 11/8 → 3/2 evaluations at the pin. The counterexample also survives IEEE ties-to-even. The frozen-proof question is settled by DESIGN §12's E077 precedent.
- Modeling rules: added the pipeline model (loads complete at issue, WAR hazard only), the 'comment names the kernel line' requirement from BUILD_SPEC §13, the 2^k-bank swizzle generalization, the PTX single-scope subset and Inv placement, the namespace / no-ID-in-spec / `Rep` clash note, and the CuTe LayoutLeft/LayoutRight naming.
- Scope now names the boundaries with topics 12 (TSO/PSO), 17 (M253/M264/M261) and 21 (M299 traffic).
- features_checked: re-ran the riskiest probes myself (Int.log/round float model, GF(2) conversion and lane-id statements, CuTe composition, WithBot lanes, bank iff, merge assoc, the pipeline state machine, the swizzle, the tree-reduction phase, the causal split, Chan merge) and added names (List.range_add, Nat.lt_mul_div_succ, Nat.xor_right_injective, Nat.mul_add_mod, Matrix.mul_nonsing_inv). Recorded that Nat.xor_cancel_left does not exist and that `Rep` is taken. PTX, FlashAttention and CuTe rank-n definitions remain draft probes, not re-run.

</details>
