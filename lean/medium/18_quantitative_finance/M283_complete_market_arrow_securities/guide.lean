/- Guide for M283 (Complete markets: unique state prices and Arrow securities).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`
(`P : ℝ → Prop` around a number, `P : (Fin k → ℝ) → Prop` around a vector, and
`P : Matrix (Fin k) (Fin k) ℝ → Prop` around a matrix). A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
The guide's own objects, which are NOT the exercise's:
  `receipt p w`      the bill for buying `w x` units of item `x` at unit price `p x`, for every `x`;
  `output R w m`     how much of good `m` a workshop makes when it runs machine `x` at level `w x`,
                     and machine `x` makes `R x m` units of good `m` per unit of level;
  `B`                any square matrix (often invertible: `hB : IsUnit B.det`).
Part W: worked combinations on these objects.
Assumed: Lean basics (E001–E033), E156 (the one-period market of topic 18) and M277
(`Pi.single` portfolios, building an arbitrage by contradiction).
-/
import Mathlib

namespace M283Guide

open Matrix

/-- The bill for buying `w x` units of each item `x : Fin k` at unit price `p x`. -/
def receipt {k : ℕ} (p w : Fin k → ℝ) : ℝ := ∑ x, w x * p x

/-- How much of good `m` a workshop makes when it runs machine `x` at level `w x`, and machine `x`
makes `R x m` units of good `m` per unit of level. -/
def output {k : ℕ} (R : Fin k → Fin k → ℝ) (w : Fin k → ℝ) (m : Fin k) : ℝ := ∑ x, w x * R x m

/-! # Part R · Reference entries -/

/-! ## Sums as matrix-vector products -/

/-! ### R1. `simp [mulVec, dotProduct]` · goal: entry `j` of `B *ᵥ u` → the sum `∑ x, B j x * u x`
`B *ᵥ u` is the matrix `B` times the column vector `u`: entry `j` is row `j` of `B` dotted with
`u`. `u ⬝ᵥ v` (`dotProduct`) is `∑ x, u x * v x`. -/
example {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) (u : Fin k → ℝ) (j : Fin k) (P : ℝ → Prop)
    (h : P (∑ x, B j x * u x)) : P ((B *ᵥ u) j) := by
  simp [mulVec, dotProduct]
  exact h

/-! ### R2. `mul_comm` inside `simp` · makes `a * b` and `b * a` the same
`simp [mul_comm]` puts every product in one fixed order, so two sums that differ only in the order
of the factors become equal. `rw [mul_comm]` would swap only the first product it finds. -/
example {k : ℕ} (u v : Fin k → ℝ) : ∑ x, u x * v x = ∑ x, v x * u x := by
  simp [mul_comm]

/-! ### R3. `intro x` · goal `∀ x, Q x` → context gains `x`, goal `Q x` -/
example {α : Type} (Q : α → Prop) (h : ∀ y, Q y) : ∀ x, Q x := by
  intro x
  exact h x

/-! ### R4. `ext i` · goal `u = v` between functions → context gains `i`, goal `u i = v i` -/
example {k : ℕ} (u v : Fin k → ℝ) (h : ∀ i, u i = v i) : u = v := by
  ext i
  exact h i

/-! ## Cancelling an invertible matrix -/

/-! ### R5. `rw [l] at h` · context: `h` rewritten with `l`; goal unchanged -/
example (a b c : ℝ) (l : a = b) (h : a = c) : b = c := by
  rw [l] at h
  exact h

/-! ### R6. `Matrix.mulVec_mulVec` · `B *ᵥ (C *ᵥ v) = (B * C) *ᵥ v`
Two matrix-vector products in a row are one product with the matrix product `B * C`. -/
example {k : ℕ} (B C : Matrix (Fin k) (Fin k) ℝ) (v : Fin k → ℝ) (P : (Fin k → ℝ) → Prop)
    (h : P ((B * C) *ᵥ v)) : P (B *ᵥ (C *ᵥ v)) := by
  rw [mulVec_mulVec]
  exact h

/-! ### R7. `Matrix.nonsing_inv_mul B hB` · `B⁻¹ * B = 1`, given `hB : IsUnit B.det`
`B⁻¹` is Mathlib's inverse matrix. It is defined for every square matrix, so the lemma needs the
fact that `B` is invertible: `IsUnit B.det` says the determinant has an inverse (is nonzero). -/
example {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) (hB : IsUnit B.det)
    (P : Matrix (Fin k) (Fin k) ℝ → Prop) (h : P 1) : P (B⁻¹ * B) := by
  rw [nonsing_inv_mul B hB]
  exact h

/-! ### R8. `Matrix.mul_nonsing_inv B hB` · `B * B⁻¹ = 1`, given `hB : IsUnit B.det` -/
example {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) (hB : IsUnit B.det)
    (P : Matrix (Fin k) (Fin k) ℝ → Prop) (h : P 1) : P (B * B⁻¹) := by
  rw [mul_nonsing_inv B hB]
  exact h

/-! ### R9. `Matrix.one_mulVec` · `1 *ᵥ v = v` (the identity matrix changes nothing) -/
example {k : ℕ} (v : Fin k → ℝ) (P : (Fin k → ℝ) → Prop) (h : P v) : P (1 *ᵥ v) := by
  rw [one_mulVec]
  exact h

/-! ## Splitting a conjunction of two `∀`s -/

/-! ### R10. `refine ⟨fun x => ?_, fun y => ?_⟩` · goal `(∀ x, A x) ∧ ∀ y, C y` → two goals
Each `fun … => ?_` puts its variable into the context of its goal. -/
example {α β : Type} (A : α → Prop) (C : β → Prop) (ha : ∀ x, A x) (hc : ∀ y, C y) :
    (∀ x, A x) ∧ ∀ y, C y := by
  refine ⟨fun x => ?_, fun y => ?_⟩
  exacts [ha x, hc y]

/-! ## The cost of a row of the inverse -/

/-! ### R11. `have e : receipt p w = w ⬝ᵥ p := rfl` · a definition restated as a dot product
`receipt p w` and `w ⬝ᵥ p` both unfold to `∑ x, w x * p x`, so `rfl` proves the equation. -/
example {k : ℕ} (p w : Fin k → ℝ) (P : ℝ → Prop) (h : P (w ⬝ᵥ p)) : P (receipt p w) := by
  have e : receipt p w = w ⬝ᵥ p := rfl
  rw [e]
  exact h

/-! ### R12. `Matrix.dotProduct_mulVec` · `v ⬝ᵥ (B *ᵥ w) = (v ᵥ* B) ⬝ᵥ w`; right to left with `←`
`v ᵥ* B` is the row vector `v` times the matrix `B`. The lemma moves `B` from one side of the
dot product to the other. -/
example {k : ℕ} (v w : Fin k → ℝ) (B : Matrix (Fin k) (Fin k) ℝ) (P : ℝ → Prop)
    (h : P (v ⬝ᵥ B *ᵥ w)) : P ((v ᵥ* B) ⬝ᵥ w) := by
  rw [← dotProduct_mulVec]
  exact h

/-! ### R13. `single_dotProduct` · `Pi.single j a ⬝ᵥ v = a * v j` -/
example {k : ℕ} (v : Fin k → ℝ) (a : ℝ) (j : Fin k) (P : ℝ → Prop) (h : P (a * v j)) :
    P (Pi.single j a ⬝ᵥ v) := by
  rw [single_dotProduct]
  exact h

/-! ### R14. `one_mul` · `1 * a = a` -/
example (a : ℝ) (P : ℝ → Prop) (h : P a) : P (1 * a) := by
  rw [one_mul]
  exact h

/-! ## The payoff of a row of the inverse -/

/-! ### R15. `simp only [f, hR]` with `hR : ∀ x m, R x m = B x m` · rewrites inside a sum
`rw [hR]` fails when the term sits under `∑ x, …` (it mentions the bound variable `x`); `simp only`
rewrites there too. -/
example {k : ℕ} (R B : Fin k → Fin k → ℝ) (hR : ∀ x m, R x m = B x m) (w : Fin k → ℝ)
    (m : Fin k) (P : ℝ → Prop) (h : P (∑ x, w x * B x m)) : P (output R w m) := by
  simp only [output, hR]
  exact h

/-! ### R16. `rfl` · closes `∑ x, w x * B x m = (w ᵥ* B) m`, since `vecMul` unfolds to that sum -/
example {k : ℕ} (w : Fin k → ℝ) (B : Matrix (Fin k) (Fin k) ℝ) (m : Fin k) :
    ∑ x, w x * B x m = (w ᵥ* B) m := by
  rfl

/-! ### R17. `Matrix.vecMul_vecMul` · `v ᵥ* B ᵥ* C = v ᵥ* (B * C)` -/
example {k : ℕ} (v : Fin k → ℝ) (B C : Matrix (Fin k) (Fin k) ℝ) (P : (Fin k → ℝ) → Prop)
    (h : P (v ᵥ* (B * C))) : P (v ᵥ* B ᵥ* C) := by
  rw [vecMul_vecMul]
  exact h

/-! ### R18. `Matrix.vecMul_one` · `v ᵥ* 1 = v` -/
example {k : ℕ} (v : Fin k → ℝ) (P : (Fin k → ℝ) → Prop) (h : P v) : P (v ᵥ* 1) := by
  rw [vecMul_one]
  exact h

/-! ### R19. `Pi.single_apply` · goal: `Pi.single j a m` → `if m = j then a else 0` -/
example {k : ℕ} (j m : Fin k) (a : ℝ) (P : ℝ → Prop) (h : P (if m = j then a else 0)) :
    P ((Pi.single j a : Fin k → ℝ) m) := by
  rw [Pi.single_apply]
  exact h

/-! ## Contradiction: building an arbitrage (as in M277) -/

/-! ### R20. `by_contra h` · goal `G` → context gains `h : ¬G`, goal `False` -/
example (G : Prop) (hG : ¬¬G) : G := by
  by_contra h
  exact hG h

/-! ### R21. `rw [not_lt] at h` · context: `h : ¬a < b` → `h : b ≤ a` -/
example (a b : ℝ) (h : ¬a < b) : b ≤ a := by
  rw [not_lt] at h
  exact h

/-! ### R22. `apply hN x` · goal `False` → goal `A x`, when `hN : ∀ x, ¬A x`
This works when `hN`'s type is a `def` that unfolds to `∀ x, ¬A x`, too. -/
example {α : Type} (A : α → Prop) (hN : ∀ x, ¬A x) (x : α) (hx : A x) : False := by
  apply hN x
  exact hx

/-! ### R23. `refine ⟨?_, fun ω => ?_, Or.inr ⟨w, ?_⟩⟩` · goal `A ∧ (∀ ω, D ω) ∧ (C ∨ ∃ ω, E ω)`
→ three goals: `A`, `D ω`, and `E w` (the right side of `∨`, with witness `w`).
`refine` sees through a `def` whose body is such a conjunction. -/
example {Ω : Type} (A C : Prop) (D E : Ω → Prop) (w : Ω) (ha : A) (hd : ∀ ω, D ω) (he : E w) :
    A ∧ (∀ ω, D ω) ∧ (C ∨ ∃ ω, E ω) := by
  refine ⟨?_, fun ω => ?_, Or.inr ⟨w, ?_⟩⟩
  exacts [ha, hd ω, he]

/-! ## Closing goals about `if … then 1 else 0` -/

/-! ### R24. `positivity` · closes `0 ≤ if p then 1 else 0` (both branches are `≥ 0`) -/
example {k : ℕ} (j m : Fin k) : 0 ≤ if m = j then (1 : ℝ) else 0 := by
  positivity

/-! ### R25. `simp` · closes `0 < if j = j then 1 else 0` (the condition holds, and `0 < 1`) -/
example {k : ℕ} (j : Fin k) : 0 < if j = j then (1 : ℝ) else 0 := by
  simp

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Solve a linear system `B *ᵥ u = c` with an invertible `B`: R5, R6, R7, R9 -/
example {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) (hB : IsUnit B.det) (u c : Fin k → ℝ)
    (hu : B *ᵥ u = c) : u = B⁻¹ *ᵥ c := by
  have h2 : B⁻¹ *ᵥ (B *ᵥ u) = B⁻¹ *ᵥ c := by
    rw [hu]
  rw [mulVec_mulVec, nonsing_inv_mul B hB] at h2
  rw [one_mulVec] at h2
  exact h2

/-! ### W2. A sum with the factors the other way round: R1 needs R2 -/
example {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) (u : Fin k → ℝ) (j : Fin k) :
    ∑ x, u x * B j x = (B *ᵥ u) j := by
  simp [mulVec, dotProduct]
  simp [mul_comm]

/-! ### W3. The bill for `Pi.single j 2 ᵥ* B` (twice row `j` of `B`): R11 → R12 → R13 -/
example {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) (p : Fin k → ℝ) (j : Fin k) :
    receipt p (Pi.single j 2 ᵥ* B) = 2 * (B *ᵥ p) j := by
  have e : receipt p (Pi.single j 2 ᵥ* B) = (Pi.single j 2 ᵥ* B) ⬝ᵥ p := rfl
  rw [e]
  rw [← dotProduct_mulVec]
  rw [single_dotProduct]

/-! ### W4. Running the machines at levels `Pi.single j 2 ᵥ* B⁻¹` makes 2 units of good `j` and
nothing else: R15, R16 → R17 → R7 → R18 → R19 -/
example {k : ℕ} (R : Fin k → Fin k → ℝ) (B : Matrix (Fin k) (Fin k) ℝ) (hB : IsUnit B.det)
    (hR : ∀ x m, R x m = B x m) (j m : Fin k) :
    output R (Pi.single j 2 ᵥ* B⁻¹) m = if m = j then 2 else 0 := by
  have e : output R (Pi.single j 2 ᵥ* B⁻¹) m = (Pi.single j 2 ᵥ* B⁻¹ ᵥ* B) m := by
    simp only [output, hR]
    rfl
  rw [e]
  rw [vecMul_vecMul]
  rw [nonsing_inv_mul B hB]
  rw [vecMul_one]
  rw [Pi.single_apply]

end M283Guide
