# Lean 17 · ML theory and LLM math

Catalog section for `lean/medium|hard/17_ml_theory_and_llm_math/` (warm-ups in `lean/easy/`). Part of `plan/BUILD_SPEC.md`; index and change log in [`../lean.md`](../lean.md). Source: catalog run, reviewed.

## Topic conventions

**Topic conventions** (from the pilot: E151–E153 and M263. Learner run on M263: solved on the first verifier run, no hints opened, about 15–20 min)

- **Layout.** Easy problems go in `lean/easy/E…_<slug>/`. Medium and hard problems go in `lean/<tier>/17_ml_theory_and_llm_math/<ID>_<slug>/`. Each folder has 4 files: problem, solution, guide, cheatsheet.
  - Header: `/- <ID> | <Title> | <time> | <tags>, mathlib`. Copy `<time>` exactly from the catalog's Time column. E151's header says "3 min" against "2-3 min" in the catalog, so it does not do this.
  - GOAL names every object and says it is over ℝ ("reals, never floats"). The GUIDE block uses the standard 4-line wording.
- **Imports and opens.** `import Mathlib`, then `open`, then `namespace <ID>`. The guide uses the same opens and `namespace <ID>Guide`.
  - Softmax, lse and sums: `open Finset Real`.
  - Matrices: `open Matrix`, which `*ᵥ`, `ᵥ*` and `⬝ᵥ` need in order to parse.
  - Dual numbers: `open DualNumber TrivSqZeroExt`.
  - ⟪·,·⟫_ℝ: `open scoped InnerProductSpace`.
- **Frozen bodies.** Each problem redefines these inside its own `BEGIN SPEC`, word for word. Never import them from another problem.
  - `noncomputable def softmax {n : ℕ} (x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ := fun i => exp (x i) / ∑ j, exp (x j)`
  - `noncomputable def lse {n : ℕ} (x : Fin (n + 1) → ℝ) : ℝ := log (∑ j, exp (x j))`
  - `def relu (t : ℝ) : ℝ := max t 0`
  - `def reluLayer {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) : Fin m → ℝ := fun i => relu ((W *ᵥ x) i)`
  - Other forms:
    - The max is `univ.sup' univ_nonempty x`, which the infoview prints as `univ.sup' ⋯ x`.
    - A shift is `fun i => x i - c`.
    - Dual numbers are `DualNumber ℝ` (printed `ℝ[ε]`) with `inl`, `ε`, `fst`, `snd`.
    - Write `Fin (n + 1)` with spaces.
- **Theorems.** Each spec part (a), (b), (c) is its own snake_case theorem named after its claim: `softmax_sub_const`, `lse_sub_const`, `shifted_exp_bounds`, `lse_between_max`, `reluLayer_smul`, `square_carries_derivative`.
  - Binder order: implicit sizes `{n : ℕ}`, then data `x W c`, then hypotheses `hc h`.
  - A later part may use an earlier one. Its SKELETON then starts "Use the theorems above".
  - Only spec-level bound lemmas live inside `BEGIN SPEC`.
- **Model.** No channel, crash or leakage model applies here.
  - Stability is a real bound: exponents ≤ 0, terms in (0,1], sum in [1, n+1].
  - Randomness is an explicit total-probability sum, or a `bernoulliMeasure` / `Measure.pi`.
  - The KV cache is a given `List (key × value)` state machine, one `step` per token. The learner proves facts about it and does not write it.
- **SKELETONs.** Format: `/- SKELETON · <thm>`, then numbered steps in plain words, with entry refs right-aligned (`R1 → R2`, `R2, R3`).
  - Name generic tactics directly: `funext i`, `refine ⟨h1, ?_, ?_⟩`, `constructor`, `ring`.
  - A fact to prove before splitting is shown indented with its exact type, e.g. `hS : 0 < ∑ j, exp (x j)`.
  - Abbreviations are declared once ("Below, M is …").
  - Every step that closes a goal says how: "`rw` closes `1 = 1`", "then `exact` it", or "finish with `linarith`". If the obvious closer fails, the step says why.
  - Solutions put `-- WHY:` only at non-obvious steps. Hints go H1 → H3, and H3 is near-complete.
- **Guide placeholders.** Never the exercise's names. Every cheatsheet says which guide object plays which role.
  - `nrm f i = f i / ∑ j, f j` over `{ι : Type} [Fintype ι]` stands in for softmax and lse.
  - `double` / `doubleAll` stand in for relu / reluLayer.
  - `M v b` stand in for `W x c`. `{R : Type} [Semiring R]` and `(inl a + ε) * (inl b + ε)` stand in for the dual square.
  - `Fin (m + 1)` with `y f g` replaces `n x`.
  - Worked examples change one thing: shift by 2 instead of c, bound 2 instead of 1, `inf'`/min instead of max, `a - log S`.
  - Entries use the `P : ℝ → Prop` "rest of goal" pattern, or `G` with `g : … → G` for steps that add a hypothesis.
- **Measured facts.**
  - Opening definitions and signs:
    - `unfold softmax` works; `rw [softmax]` fails ("equation theorems").
    - `positivity` closes `0 < ∑ j, exp …` only over `Fin (n + 1)`; over `Fin n` it proves only `0 ≤`. It does not unfold definitions.
    - `unfold softmax; gcongr` closes monotonicity, where `grind` and `simp_all` fail.
  - Sums and nonzero side conditions:
    - `rw [exp_sub]` cannot rewrite under `∑`; use `simp only [exp_sub]`. Then `rw [← sum_div]`, which fails without the `←`.
    - `div_self`, `log_div` and `div_div_div_cancel_right₀` take `.ne'` facts. `log_le_log` takes `(by positivity)`.
    - `single_le_sum (fun j _ => (exp_pos _).le)` fails; write the full `exp_pos` term out.
    - `sum_le_sum` needs `(fun j (_ : j ∈ univ) => h j)`.
    - `simp at h` turns `∑ 1` into `↑m + 1`, and `exact` then works. A sum of a constant c becomes `(↑m + 1) * c`, which needs `linarith`.
  - `unfold` and `linarith`:
    - `unfold` leaves `(fun i => …) j` coming from the argument, and `simp only` reduces it.
    - `linarith` handles that redex (guide R22 shows it) but never unfolds definitions: `unfold lse` first.
  - ReLU layer:
    - `simp`, `simp_all`, `aesop`, `grind` and `exact?` all fail on `reluLayer_smul`.
    - Use `funext` before `simp [reluLayer]`, otherwise it makes no progress.
    - Use `rw [Pi.smul_apply]` once per scaled vector, and `mul_max_of_nonneg _ _ hc`.
  - Dual numbers:
    - Write `DualNumber.snd_mul` in full; the bare name is ambiguous.
    - `ext <;> simp <;> ring` trips the `unnecessarySeqFocus` linter; use one `·` block per goal.
    - Plain `simp` closes powers through `snd_pow`, so teach the product rule by name.
- **Avoid (learner notes).**
  - Write every tactic in cheatsheet tables fully inside backticks (`` `rw [hk] at h ⊢` ``). M263's R14 row still leaves `⊢` outside.
  - The "Assumed" line names the actual source problems (`positivity` is E037, `linarith` is E035), not a vague "up to E0xx".
  - Any "X sees through Y" claim needs a guide example that shows it.


**Scope:** Topic 17 teaches the mathematics that ML and LLM code relies on, proved over ℝ (ℂ for RoPE) against Mathlib. It covers numerically stable softmax, log-sum-exp and cross-entropy; derivatives (forward-mode AD with dual numbers, backprop, the descent lemma, gradient-descent rates); int8 quantization and stochastic rounding; interval-bound certification of ReLU networks; transformer structure (causal masks, permutation equivariance, RoPE, LayerNorm, linear attention as an RNN, KV-cache and sliding-window decoding); autoregressive and speculative-decoding probability; and learning theory (VC dimension, the perceptron bound, PAC for finite classes). It does not cover GPU-kernel equivalences (online softmax, FlashAttention tiling, Welford), which belong to topic 23. It also leaves out generic probability inequalities (topic 06, e.g. M080 union bound), floating-point error models (topic 07: M103, M104, H069), scalar interval arithmetic (M105) and Boltzmann/partition-function facts (topic 09: M150, M160, H091, H092).

**Libraries and features:** Mathlib only (no physlib). Modules: Analysis.SpecialFunctions (Real.exp/log, Complex.exp), Analysis.Calculus.Deriv (HasDerivAt, fun_sum, comp, congr_deriv, monotoneOn_of_deriv_nonneg, antitoneOn_of_deriv_nonpos), Algebra.DualNumber / TrivSqZeroExt, Algebra.Order.Round (round, Int.fract), Data.Matrix (mulVec, dotProduct, vecMul, vecMulVec, Matrix.single, Matrix.map), Data.Fin.Tuple (Fin.consEquiv), Data.List (ofFn, range, range', drop, List.sum_range_succ), Finset.sup'/min'/max', Probability.Distributions.Bernoulli (ProbabilityTheory.bernoulliMeasure, notation Ber(x, y, p)), MeasureTheory.Constructions.Pi (Measure.pi, Measure.pi_pi), measure_biUnion_finset_le, prob_compl_eq_one_sub, ENNReal.ofReal_*, Analysis.InnerProductSpace (inner ℝ, notation ⟪x, y⟫_ℝ under `open scoped InnerProductSpace`, real_inner_*, norm_add_sq_real, norm_sub_sq_real, real_inner_le_norm). In practice `import Mathlib` with `open Finset Real Matrix` (Matrix must be open for *ᵥ, ᵥ*, ⬝ᵥ) and `open scoped InnerProductSpace` for ⟪·,·⟫_ℝ.

**Modeling rules** (every problem in this topic states these):

- All numerics are over ℝ (ℂ for RoPE); never Float. A numerical-stability claim is stated as a real bound (shifted exponents ≤ 0, numerators in (0,1], a denominator in [1, n+1]); it is never an overflow claim about machine floats.
- Vectors are `Fin n → ℝ`, matrices are `Matrix (Fin m) (Fin n) ℝ`, applied with `*ᵥ`, `ᵥ*` and `⬝ᵥ` (requires `open Matrix`). Wherever max/softmax/argmax needs a nonempty index, the type is `Fin (n+1)` and max is `Finset.univ.sup' Finset.univ_nonempty x`.
- Mathlib has no softmax/logSumExp. Each problem defines them in its own namespace with exactly these bodies: `softmax x i = exp (x i) / ∑ j, exp (x j)`, `lse x = log (∑ j, exp (x j))`, `ce z y = lse z - z y`, `relu t = max t 0` (vector relu is coordinatewise).
- Derivatives are `HasDerivAt` along a line `t ↦ θ + t • v` at t = 0 (directional or coordinate partials), never `fderiv`. Every such lambda is written `fun t : ℝ => …` and unit matrices as `Matrix.single i k (1 : ℝ)`, otherwise t elaborates as ℕ (probed). A smooth activation is a pair (σ, σ') with `∀ z, HasDerivAt σ (σ' z) z`. ReLU is never differentiated.
- Whole-sequence attention uses positions `Fin T`. Streaming and incremental computation (linear-attention RNN, KV cache) use ℕ-indexed token streams with `Finset.range (t+1)` or `Finset.Ico`. Causal means key j is visible to query t iff j ≤ t; a window of size W means t + 1 - W ≤ j ≤ t (ℕ subtraction, W ≥ 1).
- The KV cache is a spec-level state machine: state = `List (key × value)`, one `step` per token (append, optionally evict to the last W entries), output emitted per step. The decoder is given, not written by the learner.
- Quantization uses integer codes in ℤ with the named symmetric-int8 subset [-127, 127] (code -128 never produced, no zero-point), a real scale s > 0 and Mathlib's `round` (= ⌊x + 1/2⌋). Stochastic rounding is the measure `bernoulliMeasure ((⌊x⌋ : ℝ) + 1) ⌊x⌋ ⟨Int.fract x, …⟩`; PMF.bernoulli is deprecated at the pin and never used.
- Randomized algorithms on a finite vocabulary `[Fintype V]` use distributions `V → ℝ`, nonnegative with sum 1. Their output law is written as an explicit total-probability sum over the intermediate random choices (e.g. the draft token), never as a bare closed form. iid samples use `Measure.pi (fun _ : Fin m => μ)`.
- Learning-theory hypotheses are functions X → Bool (PAC) or predicates ℝ → Prop (VC). Online learning (perceptron) is an inductive run relation in which the adversary picks any misclassified example at each step.
- Inner products are `⟪x, y⟫_ℝ` with `open scoped InnerProductSpace` on a real inner product space E (`[NormedAddCommGroup E] [InnerProductSpace ℝ E]`); without the open the notation fails to parse (probed).
- Optimization uses a first-order oracle model: the gradient is a function g, and convexity and L-smoothness enter as the two named inequalities (first-order lower bound, quadratic upper bound). The 1D descent-lemma medium derives the upper bound from a Lipschitz derivative.
- Network sizes and widths are explicit parameters (d, h, n, T, W). The deep IBP problem uses one fixed width n for every layer so a network is a `List` of layers applied with foldl, first layer first.

| ID | Title | Tier | Time | Was |
|---|---|---|---|---|
| E151 | Softmax is an order-preserving probability vector | easy | 2-3 min |  |
| E152 | A bias-free ReLU layer is positively homogeneous | easy | 2-3 min |  |
| E153 | Dual numbers carry a derivative | easy | 2-3 min |  |
| M263 | Max-subtracted softmax and log-sum-exp | medium | 15-20 min |  |
| M264 | The cross-entropy gradient is p minus one-hot | medium | 15-20 min |  |
| M265 | Forward-mode AD with dual numbers is correct | medium | 15-20 min |  |
| M266 | The descent lemma from a Lipschitz derivative | medium | 20 min |  |
| M267 | Symmetric int8 quantization error is at most s/2 | medium | 15-20 min |  |
| M268 | Stochastic rounding is unbiased | medium | 10-15 min |  |
| M269 | Interval bound propagation through one ReLU layer is sound | medium | 15-20 min |  |
| M270 | Causal attention sees only the past, and stacking preserves it | medium | 15-20 min |  |
| M271 | Attention without positions is permutation-equivariant | medium | 10-15 min |  |
| M272 | RoPE scores depend only on relative position | medium | 10-15 min |  |
| M273 | LayerNorm: shift and scale invariance, zero mean, unit variance | medium | 15-20 min |  |
| M274 | Causal linear attention is a recurrent network | medium | 15-20 min |  |
| M275 | An autoregressive model defines a distribution over sequences | medium | 15-20 min |  |
| M276 | Intervals on the line have VC dimension 2 | medium | 20 min |  |
| M413 | A BPE merge pass preserves the decoded text | medium | 15-20 min |  |
| H156 | Backpropagation computes the gradient of a 2-layer MLP | hard | 1-1.5 h |  |
| H157 | Interval bounds for a deep ReLU network: sound, monotone, tight per layer | hard | 1-1.5 h |  |
| H158 | Gradient descent on a convex smooth loss: an O(1/k) rate | hard | 1-1.5 h |  |
| H159 | The perceptron makes at most R²/γ² mistakes | hard | 45-75 min |  |
| H160 | PAC learning a finite hypothesis class | hard | 1-1.5 h |  |
| H161 | Speculative decoding samples exactly from the target model | hard | 45-75 min |  |
| H162 | KV-cache and sliding-window decoding equal causal attention | hard | 1-1.5 h |  |

#### E151 · Softmax is an order-preserving probability vector

`softmax_is_an_order_preserving_distribution` · easy · 2-3 min

- **Spec:** Define `softmax {n} (x : Fin (n+1) → ℝ) : Fin (n+1) → ℝ := fun i => exp (x i) / ∑ j, exp (x j)` (frozen). Prove `∑ i, softmax x i = 1` and `∀ i j, x i ≤ x j → softmax x i ≤ softmax x j` (so argmax of the logits is argmax of the probabilities).
- **Constructs:** Finset.sum_div, div_self with Finset.sum_pos + Finset.univ_nonempty, gcongr / div_le_div_of_nonneg_right + Real.exp_le_exp
- **Notes:** Introduces the softmax definition the topic reuses. The sum-to-1 half is the same fact as M150 (Boltzmann distribution, physlib); here it is the plain-Mathlib ML definition and the order-preservation half is new, so the card should cite M150. Probed: grind/simp_all fail on monotonicity, `unfold softmax; gcongr` closes it. Trap: the denominator ≠ 0 goal needs Fin (n+1) nonempty.

#### E152 · A bias-free ReLU layer is positively homogeneous

`relu_layer_positive_homogeneity` · easy · 2-3 min

- **Spec:** Define `relu (t : ℝ) : ℝ := max t 0` and `reluLayer (W : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) : Fin m → ℝ := fun i => relu ((W *ᵥ x) i)` (frozen). Prove `∀ c, 0 ≤ c → reluLayer W (c • x) = c • reluLayer W x`.
- **Constructs:** funext, Matrix.mulVec_smul, Pi.smul_apply, mul_max_of_nonneg; `open Matrix` for *ᵥ
- **Notes:** Introduces relu and the mulVec rewriting API used by the IBP, attention and MLP problems (E074 already shows mulVec on literals). Probed: simp_all/grind/aesop fail; the 2-line manual proof compiles. Trap: without `open Matrix`, `*ᵥ` does not parse.

#### E153 · Dual numbers carry a derivative

`dual_number_arithmetic` · easy · 2-3 min

- **Spec:** In `DualNumber ℝ` (open DualNumber, so ε is the dual unit), prove `(ε * ε : DualNumber ℝ) = 0` and `(TrivSqZeroExt.inl x + ε) ^ 2 = TrivSqZeroExt.inl (x ^ 2) + (2 * x) • ε`: the ε-coefficient of f(x + ε) is f'(x) for f = (·)^2.
- **Constructs:** DualNumber, DualNumber.eps_mul_eps, TrivSqZeroExt.ext, TrivSqZeroExt.fst_mul / snd_mul, pow_two
- **Notes:** Introduces the dual-number API for the forward-mode AD medium. Plain simp closes the square identity, acceptable for a warm-up, but the guide teaches `ext` + fst_mul/snd_mul because the medium needs it inside an induction. Guide must avoid `ext <;> simp <;> ring` (unnecessarySeqFocus linter warning, probed).

#### M263 · Max-subtracted softmax and log-sum-exp

`stable_softmax_and_log_sum_exp` · medium · 15-20 min

- **Spec:** With softmax as in the warm-up, `lse x := log (∑ j, exp (x j))` (frozen) and `M := Finset.univ.sup' Finset.univ_nonempty x` for `x : Fin (n+1) → ℝ`, prove (a) `∀ c, softmax (fun i => x i - c) = softmax x`; (b) `∀ c, lse x = c + lse (fun i => x i - c)`; (c) `(∀ i, exp (x i - M) ≤ 1) ∧ 1 ≤ ∑ j, exp (x j - M) ∧ ∑ j, exp (x j - M) ≤ n + 1`; and (d) `M ≤ lse x ∧ lse x ≤ M + log (n + 1)`. Together: the stable kernel computes the same values with every exponent ≤ 0 and denominator in [1, n+1], and lse is a smooth max within log(n+1).
- **Constructs:** Real.exp_sub, funext, Finset.sum_div, Real.log_mul / Real.log_exp, Finset.le_sup', Finset.exists_mem_eq_sup', Finset.single_le_sum, Finset.sum_le_card_nsmul, Real.log_le_log, ℕ casts of n+1
- **Notes:** Merges the draft's stable_softmax and log_sum_exp_smooth_max (both used the same shift trick). Probed: grind/simp/aesop fail on (a), on M ≤ lse and on the n+1 bound. Trap: (c)'s lower bound needs the index attaining the max (exists_mem_eq_sup'); (d) via (b) with c = M and log monotonicity; match `Fintype.card (Fin (n+1))` with `(n:ℝ)+1`. Online/tiled softmax is topic 23.

#### M264 · The cross-entropy gradient is p minus one-hot

`cross_entropy_logit_gradient` · medium · 15-20 min

- **Spec:** With `ce z y := lse z - z y` for logits `z : Fin (n+1) → ℝ` and label `y`, prove (a) `ce z y = - log (softmax z y)`; (b) for every direction `v`, `HasDerivAt (fun t : ℝ => ce (fun j => z j + t * v j) y) (∑ j, (softmax z j - if j = y then 1 else 0) * v j) 0`; and (c) `∑ j, (softmax z j - if j = y then 1 else 0) = 0`.
- **Constructs:** HasDerivAt.fun_sum, HasDerivAt.exp, HasDerivAt.log, HasDerivAt.sub, HasDerivAt.congr_deriv, Real.log_div, Finset.sum_sub_distrib, Finset.sum_ite_eq
- **Notes:** Draft probe: a 20-line solution of (b) compiles. Trap: `convert … using 1` hits instance mismatches; rewrite the function as a difference and use congr_deriv. M160 (d/dβ log Z) uses the same combinators in 1D; here the derivative is directional in ℝⁿ⁺¹, includes the -z y term, and (c) is the gradient-sums-to-zero fact. Card should cite M160.

#### M265 · Forward-mode AD with dual numbers is correct

`forward_mode_autodiff_dual_numbers` · medium · 15-20 min

- **Spec:** Frozen: `inductive Expr | const (c : ℝ) | var | add (a b : Expr) | mul (a b : Expr) | exp (a : Expr)`, `eval : Expr → ℝ → ℝ` (the obvious semantics) and the given dual evaluator `evalD : Expr → DualNumber ℝ → DualNumber ℝ` (const ↦ inl c, var ↦ input, add/mul ↦ dual + and *, `exp a ↦ inl (Real.exp (evalD a d).fst) + (Real.exp (evalD a d).fst * (evalD a d).snd) • ε`). Prove `∀ e x, (evalD e (inl x + ε)).fst = eval e x ∧ HasDerivAt (eval e) (evalD e (inl x + ε)).snd x`.
- **Constructs:** structural induction on an inductive type, TrivSqZeroExt.fst_mul / snd_mul / fst_add / snd_add / fst_inl / snd_inl, HasDerivAt.add / mul / exp / hasDerivAt_const / hasDerivAt_id, congr_deriv
- **Notes:** Probed: the spec elaborates and `induction e <;> simp_all/aesop/grind` fails. Trap: prove both conjuncts in one induction, since the mul and exp cases need the subterms' fst facts. The theorem pins evalD down, so a fake evaluator cannot pass.

#### M266 · The descent lemma from a Lipschitz derivative

`descent_lemma_one_dimension` · medium · 20 min

- **Spec:** Let `f f' : ℝ → ℝ` with `∀ x, HasDerivAt f (f' x) x` and `∀ x y, |f' x - f' y| ≤ L * |x - y|`, `0 ≤ L`. Prove (a) `∀ x y, f y ≤ f x + f' x * (y - x) + L / 2 * (y - x) ^ 2`; and (b) if `0 < L`, the gradient step `y = x - f' x / L` satisfies `f y ≤ f x - (f' x) ^ 2 / (2 * L)`.
- **Constructs:** auxiliary g t = f x + f' x * (t - x) + L/2 * (t - x)^2 - f t, monotoneOn_of_deriv_nonneg on Ici x, antitoneOn_of_deriv_nonpos on Iic x, interior_Ici / interior_Iic, HasDerivAt.deriv, abs_le, nlinarith
- **Notes:** Probed: simp_all/grind/aesop fail on (a). Upper end of the medium band; the guide must give the auxiliary function. Trap: the derivative sign is checked on the interior; handle y ≥ x and y ≤ x separately (two half-lines meeting at x, g x = 0). Bridges to the GD hard problem, which takes the ℝⁿ version as an oracle hypothesis.

#### M267 · Symmetric int8 quantization error is at most s/2

`int8_absmax_quantization` · medium · 15-20 min

- **Spec:** Frozen: `quantize s x : ℤ := max (-127) (min 127 (round (x / s)))` and `dequantize s q : ℝ := s * q`. Prove (a) `-127 ≤ quantize s x ∧ quantize s x ≤ 127`; (b) `0 < s → |x| ≤ 127 * s → |dequantize s (quantize s x) - x| ≤ s / 2`; and (c) for `v : Fin (n+1) → ℝ` with `M := univ.sup' univ_nonempty (fun i => |v i|)`, `0 < M` and `s := M / 127`, `∀ i, |dequantize s (quantize s (v i)) - v i| ≤ s / 2`.
- **Constructs:** round, round_le_add_half, sub_half_lt_round, abs_sub_round, Int.cast_le / Int.cast_lt, integer bounds by omega after casting, max/min clamp lemmas, Finset.le_sup', mul/div by s
- **Notes:** Named subset: symmetric int8, codes -127…127, no -128, no zero-point. Trap: the clamp is a no-op only in range; show -127 ≤ round(x/s) ≤ 127 from |x/s| ≤ 127 via round_le_add_half (round < 127.5 ⇒ ≤ 127 as an integer). round_mono / round_le_round do not exist. Differs from M103 (relative error on a grid) by clamping and the absmax scale. Draft probe: automation fails on (b).

#### M268 · Stochastic rounding is unbiased

`stochastic_rounding_unbiased` · medium · 10-15 min

- **Spec:** Frozen: `SR x : Measure ℝ := bernoulliMeasure ((⌊x⌋ : ℝ) + 1) (⌊x⌋ : ℝ) ⟨Int.fract x, Int.fract_nonneg x, (Int.fract_lt_one x).le⟩` (round up with probability fract x). Prove (a) `IsProbabilityMeasure (SR x)`; (b) `∫ z, z ∂(SR x) = x`; (c) `∫ z, (z - x) ^ 2 ∂(SR x) = Int.fract x * (1 - Int.fract x)` and `Int.fract x * (1 - Int.fract x) ≤ 1 / 4`; and (d) for a grid scale `0 < s`, `SRs s x := (SR (x / s)).map (fun z => s * z)` satisfies `∫ z, z ∂(SRs s x) = x`.
- **Constructs:** ProbabilityTheory.bernoulliMeasure, integral_bernoulliMeasure, map_bernoulliMeasure (or integral_map with measurability), Int.fract / Int.floor_add_fract, nlinarith
- **Notes:** Probed: (a) is `unfold SR; infer_instance`, (b) is one rw line plus ring; (d) is not closed by automation and is what makes this medium. PMF.bernoulli is deprecated at the pin. Differs from topic 07's deterministic rounding (M103, E108) by being a law, not a bound.

#### M269 · Interval bound propagation through one ReLU layer is sound

`interval_bound_propagation_layer` · medium · 15-20 min

- **Spec:** Frozen: for `W : Matrix (Fin m) (Fin n) ℝ`, `b : Fin m → ℝ` and an input box `l u : Fin n → ℝ`, set μ = (l+u)/2, r = (u-l)/2, c = W *ᵥ μ + b, ρ = W.map abs *ᵥ r and `ibpLayer W b l u := (fun i => relu (c i - ρ i), fun i => relu (c i + ρ i))`. Prove (a) soundness: `(∀ j, l j ≤ x j ∧ x j ≤ u j) → ∀ i, (ibpLayer W b l u).1 i ≤ relu ((W *ᵥ x + b) i) ∧ relu ((W *ᵥ x + b) i) ≤ (ibpLayer W b l u).2 i`; and (b) `(∀ j, l j ≤ u j) → ∀ i, (ibpLayer W b l u).1 i ≤ (ibpLayer W b l u).2 i`.
- **Constructs:** unfolding Matrix.mulVec / dotProduct into sums, Finset.sum_le_sum, abs_le, abs_mul, |x j - μ j| ≤ r j, relu monotonicity (max_le_max), Matrix.map_apply
- **Notes:** Distinct from M105 (scalar interval arithmetic): the matrix center/radius form used by certified-robustness tools. Key step: (W *ᵥ x + b) i - c i = ∑ j, W i j * (x j - μ j), bounded in absolute value by ∑ j, |W i j| * r j. Draft's (b) referred to undefined lo/hi; now stated via .1/.2.

#### M270 · Causal attention sees only the past, and stacking preserves it

`causal_attention_prefix_dependence` · medium · 15-20 min

- **Spec:** Frozen: `X : Fin T → Fin d → ℝ`, `Wq Wk Wv : Matrix (Fin d) (Fin d) ℝ`, `score X t j = (Wq *ᵥ X t) ⬝ᵥ (Wk *ᵥ X j)`, `w X t j = if j ≤ t then exp (score X t j) / ∑ k ∈ univ.filter (· ≤ t), exp (score X t k) else 0`, `attn X t = ∑ j, w X t j • (Wv *ᵥ X j)`, and for any `F : (Fin T → α) → Fin T → β`, `Causal F := ∀ X Y t, (∀ j ≤ t, X j = Y j) → F X t = F Y t`. Prove (a) `∑ j, w X t j = 1`; (b) `Causal attn`; (c) every position-wise map `fun X t => φ (X t)` is causal; and (d) `Causal F → Causal G → Causal (fun X => G (F X))`.
- **Constructs:** Finset.sum_filter, Finset.sum_congr with filter membership, Finset.sum_pos on a filter containing t, funext, composition of predicates
- **Notes:** Trap: in (b) numerator and denominator are both sums; both need sum_congr restricted to the filter. In (a) the filter is nonempty because t ≤ t. (d) is why a stack of masked attention + MLP blocks is causal. Semantic basis for the KV-cache hard.

#### M271 · Attention without positions is permutation-equivariant

`attention_permutation_equivariance` · medium · 10-15 min

- **Spec:** Frozen: unmasked attention with no positional encoding, `attnFull X t = ∑ j, softmax (fun j => score X t j) j • (Wv *ᵥ X j)` with score as in the causal problem and `X : Fin (T+1) → Fin d → ℝ`. Prove (a) `∀ σ : Equiv.Perm (Fin (T+1)), attnFull (X ∘ σ) = attnFull X ∘ σ`; and (b) mean pooling is permutation-invariant: `∑ t, attnFull (X ∘ σ) t = ∑ t, attnFull X t`.
- **Constructs:** Equiv.sum_comp (numerator and softmax denominator), funext, Function.comp_apply
- **Notes:** Probed: simp_all/grind/aesop fail on (a). Teaches why transformers need positional encodings; leads into RoPE. Trap: the softmax denominator is itself a sum over keys and must be reindexed too.

#### M272 · RoPE scores depend only on relative position

`rope_relative_position` · medium · 10-15 min

- **Spec:** Frozen: each of p frequency pairs is one complex coordinate; `rope θ m q i := q i * Complex.exp ((((m : ℝ) * θ i : ℝ) : ℂ) * Complex.I)` for `θ : Fin p → ℝ`, position `m : ℤ`, `q : Fin p → ℂ`, and `rscore q k := (∑ i, q i * starRingEnd ℂ (k i)).re` (the real dot product of the 2p real coordinates). Prove (a) `rscore (rope θ m q) (rope θ n k) = rscore (rope θ (m - n) q) k`; (b) `∀ s, rscore (rope θ (m + s) q) (rope θ (n + s) k) = rscore (rope θ m q) (rope θ n k)`; and (c) `∑ i, ‖rope θ m q i‖ ^ 2 = ∑ i, ‖q i‖ ^ 2`.
- **Constructs:** Complex.exp_add, Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_mul_mul_comm, push_cast, Complex.norm_exp_ofReal_mul_I, Finset.sum_congr
- **Notes:** Draft probe: the pointwise identity is 3 tactic lines and automation fails on (b). Index variable renamed to i (the draft reused k for both index and key). The cheatsheet explains why one complex number models one 2×2 rotation block.

#### M273 · LayerNorm: shift and scale invariance, zero mean, unit variance

`layernorm_invariances` · medium · 15-20 min

- **Spec:** Frozen, for `x : Fin (n+1) → ℝ`: `mean x = (∑ i, x i) / (n+1)`, `var x = (∑ i, (x i - mean x) ^ 2) / (n+1)` and `layerNorm eps x i = (x i - mean x) / √(var x + eps)`. Prove (a) `∀ eps c, layerNorm eps (fun i => x i + c) = layerNorm eps x`; (b) `0 < a → layerNorm 0 (fun i => a * x i) = layerNorm 0 x`; (c) `mean (layerNorm eps x) = 0`; and (d) `var x ≠ 0 → var (layerNorm 0 x) = 1`.
- **Constructs:** Finset.sum_add_distrib, Finset.sum_const, Finset.sum_div, Finset.sum_sub_distrib, Finset.mul_sum, Real.sqrt_mul_self / Real.sqrt_sq / Real.sqrt_mul', field_simp, ring
- **Notes:** Names: `layerNorm` and `eps` (not `ln`/`ε`, which clash with notation). Scale invariance only at eps = 0 (false for eps > 0; the card says so). Probed: (a) is not automatic; (c) is nearly closed by simp + field_simp, acceptable as a sub-part. Trap in (d): needs var x ≥ 0 and the mean-zero fact (c) to rewrite var of the normalized vector.

#### M274 · Causal linear attention is a recurrent network

`linear_attention_is_an_rnn` · medium · 15-20 min

- **Spec:** Frozen: streams of already feature-mapped `q k : ℕ → Fin d → ℝ` and values `v : ℕ → Fin e → ℝ`. Parallel form `num t = ∑ j ∈ range (t+1), (q t ⬝ᵥ k j) • v j`, `den t = ∑ j ∈ range (t+1), q t ⬝ᵥ k j`. Recurrent state `S 0 = 0`, `S (t+1) = S t + vecMulVec (k t) (v t)` (a d×e matrix), `z 0 = 0`, `z (t+1) = z t + k t`. Prove `∀ t, q t ᵥ* S (t+1) = num t ∧ q t ⬝ᵥ z (t+1) = den t`.
- **Constructs:** induction on t, Finset.sum_range_succ, Matrix.vecMul_add, Matrix.vecMul_vecMulVec (u ᵥ* vecMulVec v w = (u ⬝ᵥ v) • w), Matrix.vecMul_sum / dotProduct_sum, dotProduct_add
- **Notes:** Natural helper: `S t = ∑ j ∈ range t, vecMulVec (k j) (v j)` and the same for z; the statement does not induct directly because q t changes with t. Algorithm-level (Katharopoulos et al. 2020), not a GPU kernel, so it stays in 17.

#### M275 · An autoregressive model defines a distribution over sequences

`autoregressive_lm_normalization` · medium · 15-20 min

- **Spec:** Frozen: `[Fintype V]`, `model : List V → V → ℝ` with `∀ ctx v, 0 ≤ model ctx v` and `∀ ctx, ∑ v, model ctx v = 1`; `seqProb ctx [] = 1`, `seqProb ctx (v :: s) = model ctx v * seqProb (ctx ++ [v]) s`. Prove (a) `0 ≤ seqProb ctx s`; (b) `∀ T ctx, ∑ s : Fin T → V, seqProb ctx (List.ofFn s) = 1`; and (c) marginalisation `∀ T ctx s, ∑ s' : Fin T → V, seqProb ctx (s ++ List.ofFn s') = seqProb ctx s`.
- **Constructs:** induction generalizing ctx, Fin.consEquiv + Equiv.sum_comp + Fintype.sum_prod_type, List.ofFn_succ, Finset.mul_sum, helper seqProb ctx (s ++ t) = seqProb ctx s * seqProb (ctx ++ s) t
- **Notes:** Draft probe: (b) compiles in ~8 lines once Fin.consEquiv is known; (c) and its append helper make it medium. Trap: induct before introducing ctx (generalize the context).

#### M276 · Intervals on the line have VC dimension 2

`vc_dimension_of_intervals` · medium · 20 min

- **Spec:** Frozen: `Shatters (C : Set (ℝ → Prop)) (S : Finset ℝ) := ∀ T ⊆ S, ∃ c ∈ C, ∀ x ∈ S, (c x ↔ x ∈ T)` and `intervals := {c | ∃ a b : ℝ, c = fun x => a ≤ x ∧ x ≤ b}`. Prove (a) `Shatters intervals {0, 1}`; and (b) `∀ S, Shatters intervals S → S.card ≤ 2`.
- **Constructs:** Finset.subset_insert-style case split on 0 ∈ T and 1 ∈ T with explicit intervals ([0,1], [0,0], [1,1], [1,0]), Finset.min' / max', Finset.min'_le / le_max', Finset.card_erase_of_mem, by_contra
- **Notes:** Probed: decide fails (no Decidable instance), simp_all/grind/aesop fail on both parts. Mathlib's Finset.vcDim needs a finite ground type, hence the own definition. (b): with card ≥ 3 pick b ∈ (S.erase min').erase max'; T = {min', max'} cannot be cut out, because an interval holding both ends holds b.

#### M413 · A BPE merge pass preserves the decoded text

`bpe_merge_preserves_decode` · medium · 15-20 min

- **Spec:** Frozen: token ids are `Nat`, `vocab : Nat → List UInt8` gives each id its bytes, and `decode vocab ids := ids.flatMap vocab`. One left-to-right, non-overlapping merge pass is `applyMerge a b m (x :: y :: t) := if x = a ∧ y = b then m :: applyMerge a b m t else x :: applyMerge a b m (y :: t)`, `applyMerge a b m [x] := [x]`, `applyMerge a b m [] := []`. `structure Rule` has fields `a b m : Nat`, and `encode rules text := rules.foldl (fun ids r => applyMerge r.a r.b r.m ids) (text.map UInt8.toNat)` runs one pass per rule, in rank order, starting from the raw bytes. Given with its proof in the spec: `decode_bytes : (∀ c : UInt8, vocab c.toNat = [c]) → decode vocab (text.map UInt8.toNat) = text`. Prove (1) `merge_preserves_decode : vocab m = vocab a ++ vocab b → decode vocab (applyMerge a b m ids) = decode vocab ids`; (2) `no_pair_left : m ≠ a → m ≠ b → ¬ [a, b] <:+: applyMerge a b m ids` (a pass with a fresh id leaves no adjacent pair a, b); and (3) `encode_round_trip : (∀ c : UInt8, vocab c.toNat = [c]) → (∀ r ∈ rules, vocab r.m = vocab r.a ++ vocab r.b) → decode vocab (encode rules text) = text`. Holes: the three proofs.
- **Constructs:** `fun_induction` on a two-element pattern, `List.flatMap_cons`, `List.infix_cons_iff` (`<:+:` is 'contiguous sublist'), `List.cons_prefix_cons`, `List.foldl` with a generalized start list, `List.mem_cons_of_mem`
- **Notes:** BANNED: grind, try?. Core Lean only, no import (this topic otherwise uses `import Mathlib`). Shared with Dafny 07/bpe_merge_pass and Verus M196; (1) is the shared clause, and (2) and (3) are Lean extras. (1) alone is too small for a medium: `try?` closes it (it suggests `fun_induction applyMerge` with `grind`), and `fun_induction applyMerge a b m ids <;> simp_all [decode]` is a full proof. (2) and (3) carry the problem. Probed: `simp`, `simp_all`, `grind`, `decide`, `omega`, `exact?` and `try?` fail on both, also given the definitions; so do `fun_induction … <;> grind` and `<;> simp_all` on (2), and on (3) `grind`, `simp_all` and `induction rules <;> grind` even when given (1) and `decode_bytes`. Full proofs compile: about 20 lines for (2) and 10 for (3) with `decode_bytes` given. Trap in (2): in the 'keep x' case the next output symbol is the head of `applyMerge a b m (y :: t)`, which is y or m, so split that call once more; `m ≠ b` is needed exactly there, and `m ≠ a` in the 'merge' case. Both hypotheses are needed (checked by `decide`): with m = a, `applyMerge 1 2 1 [1, 2, 2] = [1, 2]`, and with m = b, `applyMerge 1 2 2 [1, 1, 2] = [1, 2]`. Trap in (3): the statement starts from `text.map UInt8.toNat`; first prove that the fold preserves `decode` from any start list. (With Mathlib, induction from the end of `rules` by `List.reverseRecOn` plus `simp_all` avoids that step, one more reason to import nothing.) Model: one pass per rule in rank order, no regex pre-splitting and no special tokens. If the learner run exceeds 20 min, drop (3) first.

#### H156 · Backpropagation computes the gradient of a 2-layer MLP

`backprop_two_layer_mlp` · hard · 1-1.5 h

- **Spec:** Frozen: `W1 : Matrix (Fin h) (Fin d) ℝ`, `w2 : Fin h → ℝ`, activation σ with `∀ z, HasDerivAt σ (σ' z) z`, input x, target y. Forward: a = W1 *ᵥ x, out = ∑ i, w2 i * σ (a i), `loss W1 w2 x y = (out - y)^2 / 2`. Given backward pass: δ = out - y, `gW2 i = δ * σ (a i)`, δ1 i = w2 i * δ * σ' (a i), `gW1 = vecMulVec δ1 x`. Prove (A) for every direction (V1, v2), `HasDerivAt (fun t : ℝ => loss (W1 + t • V1) (w2 + t • v2) x y) (∑ i, ∑ k, gW1 i k * V1 i k + ∑ i, gW2 i * v2 i) 0`; (B) `HasDerivAt (fun t : ℝ => loss (W1 + t • Matrix.single i k (1 : ℝ)) w2 x y) (gW1 i k) 0`; and (C) `HasDerivAt (fun t : ℝ => loss W1 (w2 + t • Pi.single i (1 : ℝ)) x y) (gW2 i) 0`.
- **Constructs:** HasDerivAt.fun_sum, HasDerivAt.mul, HasDerivAt.comp (chain rule through σ), HasDerivAt.pow / sub_const / div_const, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.single_mulVec, congr_deriv, Finset.mul_sum, Finset.sum_comm, Finset.sum_ite_eq
- **Milestones:**
  1. pre-activation: ∀ i, HasDerivAt (fun t : ℝ => ((W1 + t • V1) *ᵥ x) i) ((V1 *ᵥ x) i) 0
  2. hidden unit: ∀ i, HasDerivAt (fun t : ℝ => σ (((W1 + t • V1) *ᵥ x) i)) (σ' ((W1 *ᵥ x) i) * (V1 *ᵥ x) i) 0
  3. output: HasDerivAt (fun t : ℝ => ∑ i, (w2 i + t * v2 i) * σ (((W1 + t • V1) *ᵥ x) i)) (∑ i, (v2 i * σ ((W1 *ᵥ x) i) + w2 i * σ' ((W1 *ᵥ x) i) * (V1 *ᵥ x) i)) 0
  4. loss chain rule plus the algebra ∑ i, δ * w2 i * σ' (a i) * ∑ k, V1 i k * x k = ∑ i, ∑ k, gW1 i k * V1 i k
- **Notes:** Solution path: each milestone is 1-2 HasDerivAt combinators; (A) by congr_deriv with mul_sum/sum_comm; (B),(C) specialise (A) (V1 = single, v2 = 0 and vice versa) after rewriting the function and collapsing sums with sum_ite_eq. Probed: spec elaborates only with `fun t : ℝ` and `(1 : ℝ)` ascriptions (else t : ℕ, HSMul ℕ … error); automation fails. ReLU excluded (not differentiable at 0). The directional form pins the whole gradient, so a fake backward pass cannot pass.

#### H157 · Interval bounds for a deep ReLU network: sound, monotone, tight per layer

`ibp_deep_relu_network` · hard · 1-1.5 h

- **Spec:** Frozen: width-n layers `Layer := Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ)`, `net L x := L.foldl (fun x Wb => fun i => relu ((Wb.1 *ᵥ x + Wb.2) i)) x`, `ibp L (l, u) := L.foldl (fun box Wb => ibpLayer Wb.1 Wb.2 box.1 box.2) (l, u)` with ibpLayer from the IBP-layer medium, and `InBox l u x := ∀ j, l j ≤ x j ∧ x j ≤ u j`. Prove (A) soundness: `InBox l u x → InBox (ibp L (l, u)).1 (ibp L (l, u)).2 (net L x)` for every L; (B) monotonicity: `(∀ j, l j ≤ l' j ∧ u' j ≤ u j) → ∀ j, (ibp L (l, u)).1 j ≤ (ibp L (l', u')).1 j ∧ (ibp L (l', u')).2 j ≤ (ibp L (l, u)).2 j`; (C) per-neuron tightness of one affine layer: if `∀ j, l j ≤ u j`, then for each i there exist x, x' with `InBox l u x`, `InBox l u x'`, `(W *ᵥ x + b) i = c i + ρ i` and `(W *ᵥ x' + b) i = c i - ρ i`.
- **Constructs:** List induction generalizing the box and x, the layer soundness lemma, Finset.sum_le_sum, abs_le / abs_mul, existential witness x j = if 0 ≤ W i j then u j else l j, split_ifs, abs_of_nonneg / abs_of_neg
- **Milestones:**
  1. layer soundness (the IBP-layer medium's statement, re-proved)
  2. center/radius shift under a sub-box: l ≤ l' and u' ≤ u imply |μ' j - μ j| ≤ r j - r' j, hence c' - ρ' ≥ c - ρ and c' + ρ' ≤ c + ρ coordinatewise; relu is monotone
  3. induction over the layer list, generalizing l u x (and l' u' for B)
  4. tightness witness for the upper bound of neuron i (the lower bound is symmetric)
- **Notes:** Solution path: (A) induction on L with milestone 1; (B) the same with milestone 2 (the draft's 'radius and |W| *ᵥ r grow' was the wrong invariant: the center moves, so the needed fact is |μ' - μ| ≤ r - r'); (C) evaluate the witness coordinatewise using W i j * (u j - μ j) = |W i j| * r j when W i j ≥ 0 and W i j * (l j - μ j) = |W i j| * r j otherwise. Adds over the medium: induction over network structure and an existence proof that IBP loses nothing within one affine layer.

#### H158 · Gradient descent on a convex smooth loss: an O(1/k) rate

`gradient_descent_convex_smooth_rate` · hard · 1-1.5 h

- **Spec:** Frozen first-order oracle model on a real inner product space E (`open scoped InnerProductSpace`): `f : E → ℝ`, `g : E → E`, `0 < L`, convexity `∀ x y, f x + ⟪g x, y - x⟫_ℝ ≤ f y`, L-smoothness `∀ x y, f y ≤ f x + ⟪g x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2`; iterates `gd x0 0 = x0`, `gd x0 (k+1) = gd x0 k - (1 / L) • g (gd x0 k)`. Prove `∀ xstar k, 0 < k → f (gd x0 k) - f xstar ≤ L * ‖x0 - xstar‖ ^ 2 / (2 * k)`.
- **Constructs:** real_inner_smul_left/right, norm_sub_sq_real, real_inner_self_eq_norm_sq, Finset.sum_range_succ, Finset.sum_range_sub (telescoping), induction, monotone sequence ⇒ sum ≥ k * last term, div_le_iff₀ / field_simp
- **Milestones:**
  1. sufficient decrease: f (gd x0 (k+1)) ≤ f (gd x0 k) - ‖g (gd x0 k)‖ ^ 2 / (2 * L)
  2. one step: f (gd x0 (k+1)) - f xstar ≤ L / 2 * (‖gd x0 k - xstar‖ ^ 2 - ‖gd x0 (k+1) - xstar‖ ^ 2)
  3. telescoping: ∑ i ∈ range k, (f (gd x0 (i+1)) - f xstar) ≤ L / 2 * ‖x0 - xstar‖ ^ 2
  4. monotone values: i ≤ k → f (gd x0 k) ≤ f (gd x0 i), so k * (f (gd x0 k) - f xstar) ≤ the telescoped sum
- **Notes:** Probed: spec elaborates, simp_all/grind/aesop fail. Solution path: milestone 1 is smoothness at y = x - g/L; milestone 2 combines convexity at xstar with milestone 1 and expands ‖x - g/L - x*‖²; telescope, then monotonicity. Deriving the oracle hypotheses from HasGradientAt + LipschitzWith needs line integrals (2 h+) and is out of scope; the descent-lemma medium proves the 1D analogue.

#### H159 · The perceptron makes at most R²/γ² mistakes

`perceptron_mistake_bound` · hard · 45-75 min

- **Spec:** Frozen (`open scoped InnerProductSpace`): a real inner product space E, a dataset `D : Set (E × ℝ)` with `∀ p ∈ D, p.2 = 1 ∨ p.2 = -1`, `∀ p ∈ D, ‖p.1‖ ≤ R`, `‖wstar‖ = 1`, `0 < γ`, `∀ p ∈ D, γ ≤ p.2 * ⟪wstar, p.1⟫_ℝ`. Online run: `inductive Run D : E → ℕ → Prop | start : Run D 0 0 | mistake : Run D w k → p ∈ D → p.2 * ⟪w, p.1⟫_ℝ ≤ 0 → Run D (w + p.2 • p.1) (k+1)`. Prove `Run D w k → (k : ℝ) * γ ^ 2 ≤ R ^ 2`.
- **Constructs:** rule induction on an inductive Prop, inner_add_right, real_inner_smul_right, norm_add_sq_real, label² = 1 by cases, real_inner_le_norm (Cauchy–Schwarz), nlinarith on k²γ² ≤ ‖w‖² ≤ kR²
- **Milestones:**
  1. alignment grows: Run D w k → k * γ ≤ ⟪wstar, w⟫_ℝ
  2. norm grows slowly: Run D w k → ‖w‖ ^ 2 ≤ k * R ^ 2
  3. Cauchy–Schwarz with ‖wstar‖ = 1: ⟪wstar, w⟫_ℝ ≤ ‖w‖
- **Notes:** Probed: Run and the theorem elaborate under `open scoped InnerProductSpace` (the notation fails to parse without it); simp_all/grind/aesop/nlinarith fail. Solution path: two rule inductions, square milestone 1 (both sides ≥ 0), chain the bounds, divide by k (k = 0 trivial). The Run relation models adversarial presentation order; the bound depends on neither dimension nor |D|.

#### H160 · PAC learning a finite hypothesis class

`pac_bound_finite_hypothesis_class` · hard · 1-1.5 h

- **Spec:** Frozen: `[MeasurableSpace X]`, `μ` with `IsProbabilityMeasure μ`, target `c : X → Bool`, `H : Finset (X → Bool)` with `∀ h ∈ H, MeasurableSet {x | h x = c x}`, `err h := μ {x | h x ≠ c x}`, `P := Measure.pi (fun _ : Fin m => μ)`, and `Bad ε := {S : Fin m → X | ∃ h ∈ H, ε < err h ∧ ∀ i, h (S i) = c (S i)}` (some ε-bad hypothesis is consistent with the sample). Prove (A) `∀ ε : ℝ≥0∞, P (Bad ε) ≤ H.card * (1 - ε) ^ m`; (B) for real `0 < ε < 1`, `0 < δ` and `(Real.log H.card + Real.log (1 / δ)) / ε ≤ m`, `(H.card : ℝ) * (1 - ε) ^ m ≤ δ`; and (C) under the hypotheses of (B), `P (Bad (ENNReal.ofReal ε)) ≤ ENNReal.ofReal δ`.
- **Constructs:** Measure.pi, Measure.pi_pi, Set.pi univ, prob_compl_eq_one_sub, measure_mono, measure_biUnion_finset_le, Finset.sum_le_card_nsmul, pow_le_pow_left, Real.one_sub_le_exp_neg, Real.exp_log, ENNReal.ofReal_pow / ofReal_sub / ofReal_mul / ofReal_natCast
- **Milestones:**
  1. consistent set of one hypothesis: {S | ∀ i, h (S i) = c (S i)} = Set.univ.pi (fun _ => {x | h x = c x}), so its P-measure is μ {x | h x = c x} ^ m
  2. μ {x | h x = c x} = 1 - err h ≤ 1 - ε when ε < err h
  3. Bad ε ⊆ ⋃ h ∈ H.filter (ε < err ·), consistent set of h; union bound
  4. real arithmetic: (1 - ε) ^ m ≤ exp (-ε m) ≤ δ / H.card (H nonempty)
  5. transfer: ENNReal.ofReal of the real bound in (B) dominates the ENNReal bound in (A)
- **Notes:** Probed: Measure.pi_pi needs only SigmaFinite (no measurability), measure_biUnion_finset_le works on outer measure, the (C) statement elaborates. (C) is new versus the draft: without it (A) and (B) were disconnected and nothing stated a PAC guarantee. Traps: ENNReal subtraction in milestone 2 needs prob_compl_eq_one_sub with the measurable set; H = ∅ makes (B) immediate. Differs from M080 (union bound) and M101 (product of dice) by iid consistency events.

#### H161 · Speculative decoding samples exactly from the target model

`speculative_decoding_exact` · hard · 45-75 min

- **Spec:** Frozen: `[Fintype V] [DecidableEq V]`, target `p` and draft `q : V → ℝ`, both nonnegative with sum 1; `accept x := min 1 (p x / q x)`, `Z := ∑ y, max (p y - q y) 0`, `resid x := max (p x - q x) 0 / Z`. The algorithm draws x' ~ q, keeps it with probability accept x', otherwise outputs a draw from resid; by total probability over x' and the coin its output law is `specLaw x := ∑ x', q x' * (accept x' * (if x' = x then 1 else 0) + (1 - accept x') * resid x)` (frozen). Prove (A) `∀ x, specLaw x = p x`; and (B) the acceptance rate `∑ y, q y * accept y = 1 - (1/2) * ∑ y, |p y - q y|`.
- **Constructs:** min/max case analysis (min_def, max_def, le_total), division by zero (x / 0 = 0), Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_ite_eq', Finset.sum_eq_zero_iff_of_nonneg, min a b + max (a - b) 0 = a, abs via max/min identities, div_mul_cancel₀
- **Milestones:**
  1. q x * accept x = min (p x) (q x), including q x = 0
  2. total probability: specLaw x = min (p x) (q x) + (∑ x', q x' * (1 - accept x')) * resid x
  3. rejection mass: ∑ x', q x' * (1 - accept x') = Z, using ∑ q = 1, ∑ p = 1 and min a b + max (a - b) 0 = a
  4. Z = 0 → ∀ x, max (p x - q x) 0 = 0, and Z ≠ 0 → Z * resid x = max (p x - q x) 0
- **Notes:** Reshaped: the draft froze the law as q x * accept x + ρ * resid x, which pre-performs the total-probability step and leaves pure algebra; now the learner does the marginalisation over the draft token. Probed: simp_all/grind/aesop fail on (A); milestone 1 is not closed by nlinarith. Solution path: milestones 1-4 then a case split on Z = 0. A PMF-monad formulation is avoided (PMF.bernoulli deprecated, ENNReal algebra buries the idea). Sources: Leviathan et al. 2023; Chen et al. 2023.

#### H162 · KV-cache and sliding-window decoding equal causal attention

`kv_cache_decoding_matches_attention` · hard · 1-1.5 h

- **Spec:** Frozen: token stream `x : ℕ → Fin d → ℝ`, `Wq Wk Wv`, q t = Wq *ᵥ x t, kv t = (Wk *ᵥ x t, Wv *ᵥ x t). Windowed causal attention `attnOn (s : Finset ℕ) t := (∑ j ∈ s, exp (q t ⬝ᵥ (kv j).1))⁻¹ • ∑ j ∈ s, exp (q t ⬝ᵥ (kv j).1) • (kv j).2`, `full t := attnOn (range (t+1)) t`, `windowed W t := attnOn (Ico (t+1-W) (t+1)) t`. Decoder state machine with cache `List ((Fin d → ℝ) × (Fin d → ℝ))`: `attendCache qv c := (c.map fun e => exp (qv ⬝ᵥ e.1)).sum⁻¹ • (c.map fun e => exp (qv ⬝ᵥ e.1) • e.2).sum`, `evict W c := c.drop (c.length - W)`, `step W c t := let c' := evict W (c ++ [kv t]); (c', attendCache (q t) c')`, `decode W 0 = ([], [])`, `decode W (T+1) = let (c, outs) := decode W T; let (c', o) := step W c T; (c', outs ++ [o])`. Prove (A) unbounded cache (W ≥ T): `T ≤ W → (decode W T).2 = List.ofFn (fun t : Fin T => full t)`; and (B) `0 < W → (decode W T).2 = List.ofFn (fun t : Fin T => windowed W t) ∧ (decode W T).1.length = min T W`.
- **Constructs:** induction on T, List.range_succ, List.map_append, List.sum_range_succ, List.drop_append, List.drop_drop, List.map_drop, List.drop_range', List.range_eq_range', Finset.sum_Ico_eq_sum_range, List.ofFn_succ_last, omega on ℕ subtraction, Prod destructuring of let
- **Milestones:**
  1. list/Finset bridge: ((List.range n).map F).sum = ∑ j ∈ range n, F j, and its windowed form (((List.range n).map F).drop k).sum = ∑ j ∈ Ico k n, F j
  2. cache invariant: (decode W T).1 = ((List.range T).map kv).drop (T - W)
  3. output at step t: attendCache (q t) (((List.range (t+1)).map kv).drop (t+1-W)) = windowed W t
  4. unbounded case: T ≤ W makes every drop a no-op and Ico (t+1-W) (t+1) = range (t+1)
- **Notes:** Strengthened: the draft's version (no eviction) was list bookkeeping with one bridge lemma, light for a hard. Probed: List.sum_range_succ exists (bridge is a short induction); after rw [List.range_succ, map_append, drop_append, drop_drop] the cache invariant reduces to ℕ index arithmetic on drop (omega). Solution path: milestone 1, milestone 2 by induction on T, milestone 3 by milestone 1, then the main theorem by induction with List.ofFn_succ_last; (A) as a corollary. This is a refinement proof of inference-time state against the attention spec; tiled/online kernels stay in topic 23.

**Features checked at the pin:**

| Feature | OK | Evidence |
|---|---|---|
| No Mathlib softmax/logSumExp (defined per problem) | yes | draft: grep -ril 'softmax\\|logSumExp' in Mathlib returned nothing |
| exp/log API | yes | draft: Real.exp_pos, exp_sub, exp_add, log_exp, log_mul, log_le_log, log_div, exp_log, log_nonneg, add_one_le_exp, one_sub_le_exp_neg compiled; re-checked Real.log_le_log : 0 < x → x ≤ y → log x ≤ log y and Real.one_sub_le_exp_neg x : 1 - x ≤ rexp (-x) |
| Finset sums and max | yes | Finset.sum_le_card_nsmul (s f n) : (∀ x ∈ s, f x ≤ n) → s.sum f ≤ #s • n, Finset.exists_mem_eq_sup', Finset.min'_lt_max' re-checked; draft: le_sup', sup'_le, single_le_sum, sum_filter, sum_comm, sum_range_succ compiled |
| Softmax monotonicity warm-up (tier) | yes | x i ≤ x j → softmax x i ≤ softmax x j: `simp_all [softmax]` and `grind [softmax]` fail; `unfold softmax; gcongr` closes it (fine for an easy) |
| ReLU-layer homogeneity warm-up | yes | reluLayer W (c • x) = c • reluLayer W x: simp_all/grind/aesop fail; `funext i; simp only [reluLayer, relu, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]; rw [mul_max_of_nonneg _ _ hc, mul_zero]` compiles |
| LSE bounds are not automatic | yes | M ≤ lse x: simp_all/grind/aesop/positivity fail (simp leaves x b ≤ lse x); ∑ j, exp (x j - M) ≤ n + 1: simp_all/grind/aesop fail |
| HasDerivAt combinators | yes | HasDerivAt.fun_sum re-checked; draft: .exp, .log, .sum, .mul, .add, .sub, .div, .comp, .const_mul, .congr_deriv, hasDerivAt_id, hasDerivAt_pow compiled |
| monotoneOn/antitoneOn from derivative sign | yes | monotoneOn_of_deriv_nonneg : Convex ℝ D → ContinuousOn f D → DifferentiableOn ℝ f (interior D) → (∀ x ∈ interior D, 0 ≤ deriv f x) → MonotoneOn f D; antitoneOn_of_deriv_nonpos analogous. Descent lemma (a) not closed by simp_all/grind/aesop |
| Cross-entropy directional derivative | yes | draft: full ~20-line proof of HasDerivAt (fun t => ce (fun j => z j + t * v j) y) (∑ j, (softmax z j - if j = y then 1 else 0) * v j) 0 compiled |
| Dual numbers | yes | DualNumber.eps_mul_eps : ε * ε = 0; TrivSqZeroExt.snd_mul : (x₁ * x₂).snd = x₁.fst • x₂.snd + op x₂.fst • x₁.snd. `(inl x + ε)^2 = inl (x^2) + (2*x) • ε` by `ext <;> simp [pow_two, TrivSqZeroExt.snd_mul] <;> ring` compiles but raises the linter.unnecessarySeqFocus warning; guides must use a warning-free form |
| Forward-mode AD spec elaborates and is not automatic | yes | inductive Expr + eval + evalD (exp case inl (exp a.fst) + (exp a.fst * a.snd) • ε) elaborate; `induction e <;> first \| simp_all \| aesop \| grind` leaves goals |
| Backprop spec elaboration | yes | HasDerivAt (fun t : ℝ => loss σ (W1 + t • Matrix.single i k (1 : ℝ)) w2 x y) (gW1 … i k) 0 elaborates; WITHOUT the ascriptions it fails: failed to synthesize HSMul ℕ (Matrix (Fin h) (Fin d) ℕ) … and NontriviallyNormedField ℕ. simp_all/aesop/grind fail on it |
| Backprop pre-activation perturbation identity | yes | draft: ((W + t • Matrix.single i k 1) *ᵥ x) i' = (W *ᵥ x) i' + t * (if i' = i then x k else 0) compiled; Matrix.single_mulVec : single i j c *ᵥ x = Function.update 0 i (c * x j) re-checked |
| Rounding API for int8 | yes | round_le_add_half, sub_half_lt_round re-checked; draft: abs_sub_round, round_le, round_eq, Int.floor_le, Int.lt_floor_add_one, Int.fract_nonneg, Int.fract_lt_one compiled; round_mono / round_le_round do NOT exist |
| Stochastic rounding as bernoulliMeasure | yes | bernoulliMeasure : X → X → unitInterval → Measure X (notation Ber(x, y, p)); integral_bernoulliMeasure : ∫ z, f z ∂Ber(x,y,p) = p • f x + (1 - p) • f y; map_bernoulliMeasure : map f Ber(x,y,p) = Ber(f x, f y, p). `unfold SR; infer_instance` gives IsProbabilityMeasure; `rw [SR, integral_bernoulliMeasure]; simp only [smul_eq_mul]; rw [Int.fract]; ring` proves ∫ z ∂SR x = x; the grid-scaled mean (d) is not closed by simp_all/grind/aesop |
| PMF.bernoulli | **no** | warning: `PMF.bernoulli` has been deprecated: Use `ProbabilityTheory.bernoulliMeasure` instead. Not used anywhere |
| Matrix API | yes | Matrix.mulVec_smul : M *ᵥ b • v = b • M *ᵥ v; Matrix.vecMul_vecMulVec : u ᵥ* vecMulVec v w = (u ⬝ᵥ v) • w; Matrix.vecMulVec, Matrix.single, Pi.single re-checked. Matrix.rank_add_le does NOT exist (not needed) |
| Permutation equivariance is not automatic | yes | attnFull (X ∘ σ) = attnFull X ∘ σ: simp_all [attnFull, softmax, score], grind and aesop all fail |
| RoPE complex-rotation API | yes | Complex.norm_exp_ofReal_mul_I : ‖exp (↑x * I)‖ = 1 re-checked; rope/rscore definitions with ((m : ℝ) * θ i : ℝ) cast elaborate; draft's 3-line pointwise identity via ← Complex.exp_conj, conj_ofReal, conj_I, mul_mul_mul_comm, ← Complex.exp_add |
| Autoregressive normalization | yes | Fin.consEquiv : α 0 × ((i : Fin n) → α i.succ) ≃ ((i : Fin (n+1)) → α i) re-checked; draft: full proof of (b) compiled via Equiv.sum_comp + Fintype.sum_prod_type + List.ofFn_succ |
| List lemmas for the KV cache and sliding window | yes | List.sum_range_succ (f n) : ((range n.succ).map f).sum = ((range n).map f).sum + f n exists (so the list/Finset bridge is a 3-line induction); List.drop_range', List.range_eq_range', List.map_drop, List.drop_append, List.drop_drop, List.length_drop, Finset.sum_Ico_eq_sum_range, Finset.range_eq_Ico exist. Finset.sum_range_eq_sum_list does NOT exist. Probe: the window invariant cacheW W kv T = ((range T).map kv).drop (T - W) reduces after rw [List.range_succ, map_append, drop_append, drop_drop] to pure ℕ index arithmetic on drop |
| VC intervals spec | yes | Shatters / intervals definitions elaborate; `decide` fails (failed to synthesize Decidable), simp_all/grind/aesop fail on both Shatters intervals {0,1} and the card ≤ 2 bound |
| Inner-product notation | **no** | `⟪w, x⟫_ℝ` gives `expected token` without an open; with `open scoped InnerProductSpace` `⟪w, x⟫_ℝ = inner ℝ w x := rfl` compiles (`open RealInnerProductSpace` gives the subscript-free ⟪w, x⟫). Draft omitted this; rule added |
| Perceptron and GD specs | yes | inductive Run (D : Set (E × ℝ)) : E → ℕ → Prop with ⟪w, p.1⟫_ℝ elaborates under open scoped InnerProductSpace; the mistake bound and the GD O(1/k) statement are not closed by simp_all/grind/aesop/nlinarith. norm_sub_sq_real : ‖x - y‖^2 = ‖x‖^2 - 2 * inner ℝ x y + ‖y‖^2 and real_inner_le_norm re-checked |
| Product measures and union bound (PAC) | yes | Measure.pi_pi needs only SigmaFinite (no measurability): Measure.pi μ (Set.univ.pi s) = ∏ i, μ i (s i); measure_biUnion_finset_le works for any OuterMeasureClass; prob_compl_eq_one_sub needs MeasurableSet s; ENNReal.ofReal_pow (0 ≤ p), ENNReal.ofReal_sub exist; the combined (C) statement Measure.pi … {S \| ∃ h ∈ H, ENNReal.ofReal ε < err μ c h ∧ ∀ i, h (S i) = c (S i)} ≤ ENNReal.ofReal δ elaborates |
| Speculative decoding (reshaped law) is not automatic | yes | specLaw as ∑ x', q x' * (accept x' * (if x' = x then 1 else 0) + (1 - accept x') * resid x): simp_all/grind/aesop fail on specLaw = p; milestone q x * accept x = min (p x) (q x) is not closed by simp_all/grind/aesop/nlinarith |
| LayerNorm tier | yes | (a) shift invariance: simp_all/grind/aesop fail. (c) mean (layerNorm eps x) = 0 is NEARLY automatic: simp [mean, layerNorm, ← sum_div, sum_sub_distrib]; field_simp leaves ((∑ x i) * (1 - 1) = 0 ∨ …) — acceptable only as a sub-part |
| Square roots (LayerNorm) | yes | Real.sqrt_mul_self : 0 ≤ x → √(x * x) = x re-checked; draft: Real.sqrt_sq, sqrt_mul', sqrt_le_sqrt compiled |
| Lipschitz API (only for the optional robustness problem) | yes | draft: LipschitzWith 1 for coordinatewise relu proved; LipschitzWith.pi/piMap/add_const do NOT exist |

**Open questions for the topic pilot:**

- Size: 3 easy, 14 medium, 7 hard against targets of 3/10/6. Every entry teaches a distinct construct; if the topic must shrink, the weakest mediums to cut are stochastic_rounding_unbiased (lightest proof) and attention_permutation_equivariance, and the weakest hard is ibp_deep_relu_network (reuses the medium's lemma).
- Easy numbering: append the three warm-ups after E127 (E128-E130), or renumber with tools/lean_renumber.py so they sit with the topic's block?
- Dropped as duplicates: a softmax temperature limit (β → ∞ gives argmax), which is H092's prob_ground_tendsto_one; cross-entropy ≥ entropy / KL ≥ 0 (M098, M158, H090).
- Optional extra medium, probed feasible: a Lipschitz bound for a 2-layer ReLU network via LipschitzWith.comp and ContinuousLinearMap.lipschitz. Left out because IBP already covers certified robustness.
- The GD hard uses oracle hypotheses. A variant deriving them from HasGradientAt + LipschitzWith on EuclideanSpace is likely over 2 h and is not in the spec.
- Topic 17/23 boundary: linear_attention_is_an_rnn and kv_cache_decoding_matches_attention (including sliding-window eviction) are algorithm-level reformulations, not GPU kernels, so they stay here. Topic 23's owner should confirm that sliding-window caches are not also planned there.
- layernorm_invariances part (c) is nearly closed by simp + field_simp; if the authoring tier check flags it, drop (c) as a separate part and use it only as a stated helper for (d).

<details><summary>Reviewer's changes to the draft</summary>

- Merged stable_softmax and log_sum_exp_smooth_max into stable_softmax_and_log_sum_exp. Both used the same shift trick; the merged problem keeps softmax shift invariance, the lse stable form, the denominator in [1, n+1] and the smooth-max bounds.
- Easy softmax warm-up: the draft's version (positivity and sum to 1) is exactly M150's fact (Boltzmann distribution). I replaced the positivity half with order preservation (argmax preserved) and the card cites M150. Probed: grind/simp_all fail, gcongr closes it.
- Dropped the easy affine_layer_preserves_segments. It was thin domain content, and E074 already introduces mulVec. I merged the relu warm-up into relu_layer_positive_homogeneity (reluLayer W (c • x) = c • reluLayer W x), which teaches relu and mulVec_smul together. Probed: automation fails and the manual proof compiles. The easy count is now 3, matching the target.
- speculative_decoding_exact reshaped: the draft's frozen law q x * accept x + ρ * resid x already did the total-probability step. specLaw is now the explicit sum over the draft token x' and the accept/reject coin, and the milestones were updated to match (total probability, rejection mass = Z).
- kv_cache_decoding_matches_attention strengthened: sliding-window eviction (evict W c = c.drop (c.length - W)) is now part of the frozen state machine. Part (B) proves equality with windowed attention over Ico (t+1-W) (t+1); the unbounded cache is part (A) with T ≤ W. The draft's version was list bookkeeping that was light for a hard problem. Probed: the list lemmas exist and the invariant reduces to ℕ arithmetic. Retimed to 1-1.5 h.
- pac_bound_finite_hypothesis_class: added (C), which combines the ENNReal bound (A) with the real sample-complexity bound (B) into an actual PAC guarantee P(Bad) ≤ ofReal δ, plus a transfer milestone. Probed: the statement elaborates.
- ibp_deep_relu_network: corrected the monotonicity milestone. The draft's 'radius and |W| *ᵥ r grow with the box' is the wrong invariant because the center moves; the needed fact is |μ' - μ| ≤ r - r'. Also froze net/ibp as foldl, first layer first, and stated (B) and (C) precisely.
- backprop_two_layer_mlp: made the corollaries explicit as (B) and (C). Every lambda now has `fun t : ℝ` and `Matrix.single i k (1 : ℝ)` ascriptions. Probed: without them the spec fails to elaborate (t : ℕ, HSMul ℕ error). Added a modeling rule for this.
- Inner-product notation: `⟪x, y⟫_ℝ` does not parse without `open scoped InnerProductSpace` (probed: expected token). Added a modeling rule, corrected the libraries field, and noted it in the perceptron and GD statements.
- interval_bound_propagation_layer: part (b) referred to undefined lo/hi and is now stated via .1/.2. causal_attention (d) is stated as fun X => G (F X) over generic α/β.
- rope_relative_position: renamed the coordinate index to i (the draft used k for both the index and the key vector). layernorm_invariances: renamed ln/ε to layerNorm/eps to avoid name and notation clashes, and noted that (c) is nearly automatic (probed).
- Retimed descent_lemma_one_dimension from 20-25 min (outside the medium band) to 20 min with a guide-given auxiliary function. Retimed vc_dimension_of_intervals to 20 min.
- Re-verified at the pin: bernoulliMeasure signature, notation and IsProbabilityMeasure; integral/map lemmas; PMF.bernoulli deprecation; Measure.pi_pi (SigmaFinite only); vecMul_vecMulVec; List.sum_range_succ; drop/range' lemmas; Finset.sum_Ico_eq_sum_range; monotoneOn_of_deriv_nonneg; Fin.consEquiv; Complex.norm_exp_ofReal_mul_I; ENNReal.ofReal_pow/sub. Finset.sum_range_eq_sum_list does NOT exist. Noted that `ext <;> simp <;> ring` in the dual-number warm-up triggers the unnecessarySeqFocus linter.
- Tier probes added for: forward AD, backprop, permutation equivariance, VC (both parts, and decide), speculative decoding (main and milestone 1), perceptron, GD, LayerNorm, LSE bounds, SR grid mean and the descent lemma. None is closed by simp_all/grind/aesop (nlinarith/positivity where relevant). The one exception is LayerNorm (c), which is nearly closed and is flagged.

</details>
