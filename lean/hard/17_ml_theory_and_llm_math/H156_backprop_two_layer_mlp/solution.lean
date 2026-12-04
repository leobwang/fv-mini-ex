/- H156 | Backpropagation computes the gradient of a 2-layer MLP | 1-1.5 h | backpropagation, 2-layer MLP, gradient, chain rule, HasDerivAt, HasDerivAt.comp_of_eq, HasDerivAt.mul, HasDerivAt.fun_sum, HasDerivAt.congr_deriv, Matrix.mulVec, Matrix.vecMulVec, Matrix.single, Finset.sum_congr, mathlib
GOAL
  Over ℝ (never floats): input `x : Fin n → ℝ`, target `y`, weights `W1 : Matrix (Fin m) (Fin n) ℝ` (m hidden units), `w2 : Fin m → ℝ`,
  activation `σ` with derivative `σ'` (`hσ`); `out = ∑ i, w2 i * σ ((W1 *ᵥ x) i)`, `loss = (out - y) ^ 2 / 2`. Backward pass:
  `gW2 i = (out - y) * σ ((W1 *ᵥ x) i)`, `δ1 i = w2 i * (out - y) * σ' ((W1 *ᵥ x) i)` (`delta1`), `gW1 = vecMulVec δ1 x` (`gW1 i k = δ1 i * x k`).
  Prove (HasDerivAt at t = 0) that along every direction `(V1, v2)` (weights `W1 + t • V1`, `w2 + t • v2`) the loss has slope `∑ gW1 * V1 + ∑ gW2 * v2`, and per single weight.

GUIDE
  Entries R1–R25: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

open Finset Real Matrix

namespace H156

-- BEGIN SPEC
/-- The network's output: hidden units `σ ((W1 *ᵥ x) i)`, weighted by `w2` and summed. -/
def out {m n : ℕ} (σ : ℝ → ℝ) (W1 : Matrix (Fin m) (Fin n) ℝ) (w2 : Fin m → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  ∑ i, w2 i * σ ((W1 *ᵥ x) i)

/-- The squared-error loss on one example `(x, y)`. -/
noncomputable def loss {m n : ℕ} (σ : ℝ → ℝ) (W1 : Matrix (Fin m) (Fin n) ℝ) (w2 : Fin m → ℝ)
    (x : Fin n → ℝ) (y : ℝ) : ℝ :=
  (out σ W1 w2 x - y) ^ 2 / 2

/-- Backward pass, output layer: the error `out - y` times each hidden unit. -/
def gW2 {m n : ℕ} (σ : ℝ → ℝ) (W1 : Matrix (Fin m) (Fin n) ℝ) (w2 : Fin m → ℝ)
    (x : Fin n → ℝ) (y : ℝ) : Fin m → ℝ :=
  fun i => (out σ W1 w2 x - y) * σ ((W1 *ᵥ x) i)

/-- Backward pass: the error sent back to hidden unit `i`. -/
def delta1 {m n : ℕ} (σ σ' : ℝ → ℝ) (W1 : Matrix (Fin m) (Fin n) ℝ) (w2 : Fin m → ℝ)
    (x : Fin n → ℝ) (y : ℝ) : Fin m → ℝ :=
  fun i => w2 i * (out σ W1 w2 x - y) * σ' ((W1 *ᵥ x) i)

/-- Backward pass, first layer: the outer product of `delta1` and the input. -/
def gW1 {m n : ℕ} (σ σ' : ℝ → ℝ) (W1 : Matrix (Fin m) (Fin n) ℝ) (w2 : Fin m → ℝ)
    (x : Fin n → ℝ) (y : ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  vecMulVec (delta1 σ σ' W1 w2 x y) x
-- END SPEC

/- SKELETON · preact_hasDerivAt   (milestone 1: used by hidden_hasDerivAt)
  `rw` cannot reach under `fun t`; every rewrite below is a `simp only`.
  1. Split the moving product `(W1 + t • V1) *ᵥ x`:                            R1, R2
       goal left: HasDerivAt (fun t => (W1 *ᵥ x + t • V1 *ᵥ x) i) ((V1 *ᵥ x) i) 0
  2. That is the line `t ↦ a + t * c` with a = (W1 *ᵥ x) i, c = (V1 *ᵥ x) i: entry i
     of a sum is the sum of the entries, and `t • c` is `t * c`, by definition.
     `exact` the line fact; it sees through both (R3, optional, shows it):      R4 → R5
-/
-- MILESTONE (optional: change or delete)
theorem preact_hasDerivAt {m n : ℕ} (W1 V1 : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ)
    (i : Fin m) :
    HasDerivAt (fun t : ℝ => ((W1 + t • V1) *ᵥ x) i) ((V1 *ᵥ x) i) 0 := by
  simp only [add_mulVec, smul_mulVec]
  exact (hasDerivAt_mul_const _).const_add _

/- SKELETON · hidden_hasDerivAt   (milestone 2: used by out_hasDerivAt)
  Prove preact_hasDerivAt first.
  1. Chain rule: `hσ` at the point `(W1 *ᵥ x) i`, after milestone 1. The point must
     equal the inner function at 0, which is left as a goal:                   R6
       goal left: (W1 *ᵥ x) i = ((W1 + 0 • V1) *ᵥ x) i
  2. `0 • V1` → `0`, `W1 + 0` → `W1`; the sides are then equal and it closes:  R7
-/
-- MILESTONE (optional: change or delete)
theorem hidden_hasDerivAt {m n : ℕ} (σ σ' : ℝ → ℝ) (W1 V1 : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → ℝ) (hσ : ∀ z, HasDerivAt σ (σ' z) z) (i : Fin m) :
    HasDerivAt (fun t : ℝ => σ (((W1 + t • V1) *ᵥ x) i))
      (σ' ((W1 *ᵥ x) i) * (V1 *ᵥ x) i) 0 := by
  -- WHY: `.comp` would use `hσ` at `((W1 + 0 • V1) *ᵥ x) i`, not at the stated point.
  refine (hσ ((W1 *ᵥ x) i)).comp_of_eq 0 (preact_hasDerivAt W1 V1 x i) ?_
  simp only [zero_smul, add_zero]

/- SKELETON · out_hasDerivAt   (milestone 3: used by backprop_directional)
  Prove hidden_hasDerivAt first.
  1. Each output weight moves on a line. Prove it first, for every i
     (write `fun t : ℝ`, or `t` becomes a natural number):
       hw : ∀ i, HasDerivAt (fun t : ℝ => (w2 + t • v2) i) (v2 i) 0
       proof: intro i, then `exact` the line fact as in milestone 1:          R4 → R5
  2. Product rule on each term `(w2 + t • v2) i * σ (…)` (hw i with milestone 2),
     then the sum rule over i; call the result h:                              R8, R9
  3. h's function is the goal's with `out` unfolded: keep it, change only the
     derivative:                                                               R10
       goal left: h's derivative, which still has `W1 + 0 • V1` and `w2 + 0 • v2`,
       = the stated derivative
  4. Clear the `0 •`; the sides are then equal and it closes:                  R7
-/
-- MILESTONE (optional: change or delete)
theorem out_hasDerivAt {m n : ℕ} (σ σ' : ℝ → ℝ) (W1 V1 : Matrix (Fin m) (Fin n) ℝ)
    (w2 v2 : Fin m → ℝ) (x : Fin n → ℝ) (hσ : ∀ z, HasDerivAt σ (σ' z) z) :
    HasDerivAt (fun t : ℝ => out σ (W1 + t • V1) (w2 + t • v2) x)
      (∑ i, (v2 i * σ ((W1 *ᵥ x) i) + w2 i * (σ' ((W1 *ᵥ x) i) * (V1 *ᵥ x) i))) 0 := by
  have hw : ∀ i, HasDerivAt (fun t : ℝ => (w2 + t • v2) i) (v2 i) 0 := by
    intro i
    exact (hasDerivAt_mul_const _).const_add _
  have h := HasDerivAt.fun_sum
    (fun i (_ : i ∈ univ) => (hw i).mul (hidden_hasDerivAt σ σ' W1 V1 x hσ i))
  refine h.congr_deriv ?_
  simp only [zero_smul, add_zero]

/- SKELETON · grad_formula   (milestone 4: used by backprop_directional)
  Below, e is `out σ W1 w2 x - y` (the error).
  1. Expose the backward pass:                                                 R11
  2. Entries of the outer product; matrix-vector products → sums:              R12, R13
  3. Push every factor into the sums, then split the sum of pairs:             R14, R15
       goal left: ∑∑ (gW1 terms) + ∑ (gW2 terms) = ∑ e * (v2 terms) + ∑∑ e * (V1 terms)
  4. Swap the two sums on the left, then match the sides piece by piece:       R16, R17
  5. Each piece termwise (both indices for the double sum), then `ring`:       R18, ring
-/
-- MILESTONE (optional: change or delete)
theorem grad_formula {m n : ℕ} (σ σ' : ℝ → ℝ) (W1 V1 : Matrix (Fin m) (Fin n) ℝ)
    (w2 v2 : Fin m → ℝ) (x : Fin n → ℝ) (y : ℝ) :
    ∑ i, ∑ k, gW1 σ σ' W1 w2 x y i k * V1 i k + ∑ i, gW2 σ W1 w2 x y i * v2 i =
      (out σ W1 w2 x - y) *
        ∑ i, (v2 i * σ ((W1 *ᵥ x) i) + w2 i * (σ' ((W1 *ᵥ x) i) * (V1 *ᵥ x) i)) := by
  unfold gW1 gW2 delta1
  simp only [vecMulVec_apply, mulVec, dotProduct]
  simp only [mul_sum, mul_add, sum_add_distrib]
  rw [add_comm]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    ring
  · refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
    ring

/- SKELETON · backprop_directional
  Prove out_hasDerivAt and grad_formula first.
  The statement ends in `:=`, so the proof is a term: start it with `by` to write tactics.
  Below, S is the derivative in out_hasDerivAt and e is `out σ W1 w2 x - y`.
  1. From milestone 3: minus the target, squared, halved; call the result h:   R19 → R20 → R21
  2. h's function is the goal's with `loss` unfolded: keep it, change only the
     derivative:                                                               R10
  3. Rewrite the stated gradient with milestone 4:                             rw [grad_formula]
  4. Clear `W1 + 0 • V1` and `w2 + 0 • v2` inside `out`:                       R7
       goal left: ↑2 * e ^ (2 - 1) * S / 2 = e * S
  5. finish with `ring`, which reads `↑2` and `2 - 1` as numbers:              R22
-/
-- BEGIN SPEC
theorem backprop_directional {m n : ℕ} (σ σ' : ℝ → ℝ) (W1 V1 : Matrix (Fin m) (Fin n) ℝ)
    (w2 v2 : Fin m → ℝ) (x : Fin n → ℝ) (y : ℝ) (hσ : ∀ z, HasDerivAt σ (σ' z) z) :
    HasDerivAt (fun t : ℝ => loss σ (W1 + t • V1) (w2 + t • v2) x y)
      (∑ i, ∑ k, gW1 σ σ' W1 w2 x y i k * V1 i k + ∑ i, gW2 σ W1 w2 x y i * v2 i) 0 :=
-- END SPEC
  by
    have h := (((out_hasDerivAt σ σ' W1 V1 w2 v2 x hσ).sub_const y).pow 2).div_const 2
    refine h.congr_deriv ?_
    rw [grad_formula]
    simp only [zero_smul, add_zero]
    ring

/- SKELETON · backprop_W1_entry
  Use the theorem above. The statement ends in `:=`: start the proof with `by`.
  1. Specialise it to the direction `V1 = Matrix.single i k 1`, `v2 = 0`;
     call it h:                                                                have h := …
  2. In h, `t • 0` → `0` and `w2 + 0` → `w2`, so its function is the goal's:   R23
  3. Keep the function, change only the derivative:                            R10
  4. The double sum keeps the single `(i, k)` term and the second sum is 0;
     `simp` with both lemmas closes it (without `ite_and` it stops):           R25
-/
-- BEGIN SPEC
theorem backprop_W1_entry {m n : ℕ} (σ σ' : ℝ → ℝ) (W1 : Matrix (Fin m) (Fin n) ℝ)
    (w2 : Fin m → ℝ) (x : Fin n → ℝ) (y : ℝ) (i : Fin m) (k : Fin n)
    (hσ : ∀ z, HasDerivAt σ (σ' z) z) :
    HasDerivAt (fun t : ℝ => loss σ (W1 + t • Matrix.single i k (1 : ℝ)) w2 x y)
      (gW1 σ σ' W1 w2 x y i k) 0 :=
-- END SPEC
  by
    have h := backprop_directional σ σ' W1 (Matrix.single i k 1) w2 0 x y hσ
    simp only [smul_zero, add_zero] at h
    refine h.congr_deriv ?_
    -- WHY: without `ite_and`, `simp` stops at `if i = a ∧ k = b then … else 0`.
    simp [Matrix.single_apply, ite_and]

/- SKELETON · backprop_w2_entry
  Use backprop_directional. The statement ends in `:=`: start the proof with `by`.
  1. Specialise it to the direction `V1 = 0`, `v2 = Pi.single i 1`; call it h:  have h := …
  2. In h, `t • 0` → `0` and `W1 + 0` → `W1`:                                   R23
  3. Keep the function, change only the derivative:                             R10
  4. The double sum is 0 and the second sum keeps the `i`-th term; `simp`
     closes it:                                                                 R24
-/
-- BEGIN SPEC
theorem backprop_w2_entry {m n : ℕ} (σ σ' : ℝ → ℝ) (W1 : Matrix (Fin m) (Fin n) ℝ)
    (w2 : Fin m → ℝ) (x : Fin n → ℝ) (y : ℝ) (i : Fin m)
    (hσ : ∀ z, HasDerivAt σ (σ' z) z) :
    HasDerivAt (fun t : ℝ => loss σ W1 (w2 + t • Pi.single i (1 : ℝ)) x y)
      (gW2 σ W1 w2 x y i) 0 :=
-- END SPEC
  by
    have h := backprop_directional σ σ' W1 0 w2 (Pi.single i 1) x y hσ
    simp only [smul_zero, add_zero] at h
    refine h.congr_deriv ?_
    simp [Pi.single_apply]

end H156

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Backprop is the chain rule, run from the inside out. Move every weight on a line
    (`W1 + t • V1`, `w2 + t • v2`) and differentiate in `t` at 0: each pre-activation
    `((W1 + t • V1) *ᵥ x) i` is a line with slope `(V1 *ᵥ x) i`; σ turns it into
    `σ' (…) * (V1 *ᵥ x) i`; the product and sum rules give the output's slope S; the loss
    multiplies S by the error `out - y`. The backward-pass formula is the same number,
    rearranged (milestone 4). The single-weight cases are the direction `Matrix.single i k 1`
    or `Pi.single i 1`.
H2. Milestones 1–3: `simp only [add_mulVec, smul_mulVec]`,
    `hasDerivAt_mul_const`, `.const_add`, `HasDerivAt.comp_of_eq`, `.mul`, `HasDerivAt.fun_sum`,
    `refine h.congr_deriv ?_`, `simp only [zero_smul, add_zero]`. Milestone 4: `unfold gW1 gW2 delta1`,
    `simp only [vecMulVec_apply, mulVec, dotProduct]`, `simp only [mul_sum, mul_add, sum_add_distrib]`,
    `rw [add_comm]`, `congr 1`, `Finset.sum_congr`, `ring`. The theorem: `.sub_const y`, `.pow 2`,
    `.div_const 2`, congr_deriv, `simp only [zero_smul, add_zero]` (without it `ring` fails),
    `rw [grad_formula]`, `ring`. Per weight: `simp only … at h`, then
    `simp [Matrix.single_apply, ite_and]` or `simp [Pi.single_apply]`.
H3. Milestone 2: `refine (hσ ((W1 *ᵥ x) i)).comp_of_eq 0 (preact_hasDerivAt W1 V1 x i) ?_`, then
    `simp only [zero_smul, add_zero]`.
    Milestone 3: `have h := HasDerivAt.fun_sum (fun i (_ : i ∈ univ) => (hw i).mul (hidden_hasDerivAt σ σ' W1 V1 x hσ i))`.
    Milestone 4, last step: `congr 1`, then `· refine sum_congr rfl fun i _ => ?_; ring` and
    `· refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_; ring`.
    The theorem: `have h := (((out_hasDerivAt σ σ' W1 V1 w2 v2 x hσ).sub_const y).pow 2).div_const 2`.
    Per weight: `have h := backprop_directional σ σ' W1 (Matrix.single i k 1) w2 0 x y hσ`,
    `simp only [smul_zero, add_zero] at h`, `refine h.congr_deriv ?_`.
-/
