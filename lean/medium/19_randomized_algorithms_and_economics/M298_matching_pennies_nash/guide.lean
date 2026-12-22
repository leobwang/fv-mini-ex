/- Guide for M298 (Matching pennies has a unique Nash equilibrium).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
To change a hypothesis `h1` instead of the goal, write the same tactic with `at h1` at the end.
Part W: worked combinations on objects that are NOT the exercise's (another 2×2 game, `gain`).
Assumed: Lean basics.
-/
import Mathlib

open Matrix

namespace M298Guide

/-! # Part R · Reference entries -/

/-! ## The payoff as numbers -/

/-! ### R1. `unfold d` · goal: a defined name `d` → its body -/
def B : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, 1]
example (P : Matrix (Fin 2) (Fin 2) ℝ → Prop) (h : P !![2, 0; 0, 1]) : P B := by
  unfold B
  exact h

/-! ### R2. `simp only [dotProduct]` · goal: `v ⬝ᵥ w` → the sum of the products of entries -/
example (v w : Fin 2 → ℝ) (P : ℝ → Prop) (h : P (∑ i, v i * w i)) : P (v ⬝ᵥ w) := by
  simp only [dotProduct]
  exact h

/-! ### R3. `simp only [mulVec]` · goal: entry `i` of `M *ᵥ v` → (row `i` of `M`) `⬝ᵥ v` -/
example (M : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (i : Fin 2) (P : ℝ → Prop)
    (h : P ((fun j => M i j) ⬝ᵥ v)) : P ((M *ᵥ v) i) := by
  simp only [mulVec]
  exact h

/-! ### R4. `Fin.sum_univ_two` · goal: a sum over `Fin 2` → two terms -/
example (f : Fin 2 → ℝ) (P : ℝ → Prop) (h : P (f 0 + f 1)) : P (∑ i, f i) := by
  rw [Fin.sum_univ_two]
  exact h

/-! ### R5. `simp` · goal: entries of literals `!![a, b; c, d] i j` and `![a, b] i` → the numbers -/
example (a b c d : ℝ) (P : ℝ → ℝ → Prop) (h : P c b) : P (!![a, b; c, d] 1 0) (![a, b] 1) := by
  simp
  exact h

/-! ### R6. `ring` · closes an identity that holds in every commutative ring -/
example (a b : ℝ) : a * (b + -1) = a * b - a := by
  ring

/-! ## Taking the statement apart -/

/-! ### R7. `constructor` · goal `A ↔ B` → two goals, `A → B` and `B → A` -/
example (A B : Prop) (hab : A → B) (hba : B → A) : A ↔ B := by
  constructor
  · exact hab
  · exact hba

/-! ### R8. `rintro ⟨ha, hb, hc⟩` · goal `A ∧ B ∧ C → G` → context gains the three parts
It looks through a definition: `Trio A B C` need not be unfolded first. -/
def Trio (A B C : Prop) : Prop := A ∧ B ∧ C
example (A B C G : Prop) (g : A → B → C → G) : Trio A B C → G := by
  rintro ⟨ha, hb, hc⟩
  exact g ha hb hc

/-! ### R9. Membership in `stdSimplex ℝ (Fin 2)` is a pair: weights `≥ 0`, and sum `1`
As a goal: `constructor`. As a hypothesis: the pattern `⟨h0, h1⟩`. -/
example (p : Fin 2 → ℝ) (h0 : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) : p ∈ stdSimplex ℝ (Fin 2) := by
  constructor
  · exact h0
  · exact h1

example (p : Fin 2 → ℝ) (G : Prop) (g : (∀ i, 0 ≤ p i) → ∑ i, p i = 1 → G) :
    p ∈ stdSimplex ℝ (Fin 2) → G := by
  rintro ⟨h0, h1⟩
  exact g h0 h1

/-! ## Testing against pure strategies -/

/-! ### R10. `single_mem_stdSimplex ℝ i` · the pure strategy `Pi.single i 1` is a mixed strategy
`Pi.single i 1` has the value `1` at `i` and `0` elsewhere. -/
example (i : Fin 2) : Pi.single i 1 ∈ stdSimplex ℝ (Fin 2) := by
  exact single_mem_stdSimplex ℝ i

/-! ### R11. `have h1 := h p hp` · context gains the instance of `h : ∀ x ∈ S, Q x` at `p` -/
example (S : Set (Fin 2 → ℝ)) (Q : (Fin 2 → ℝ) → Prop) (p : Fin 2 → ℝ) (G : Prop)
    (h : ∀ x ∈ S, Q x) (hp : p ∈ S) (g : Q p → G) : G := by
  have h1 := h p hp
  exact g h1

/-! ### R12. `simp at h1` · context: the entries of `Pi.single i 1` → `1` or `0`, then the arithmetic -/
example (a c : ℝ) (G : Prop) (g : a ≤ c → G)
    (h1 : ((Pi.single 0 1 : Fin 2 → ℝ) 0 - (Pi.single 0 1 : Fin 2 → ℝ) 1) * a ≤ c) : G := by
  simp at h1
  exact g h1

/-! ### R13. `linarith` · closes a linear `=`, `≤` or `<` that follows from the context
A product such as `a * b` counts as one unknown. For a goal `=` it proves `≤` and `≥`. -/
example (a b t : ℝ) (h1 : t ≤ a * b) (h2 : a * b ≤ 3) (h3 : 3 ≤ t) : t = 3 := by
  linarith

/-! ## Vectors, and the other direction -/

/-! ### R14. `ext i`, then `fin_cases i` · goal: an equation of vectors → one goal per entry -/
example (v w : Fin 2 → ℝ) (h0 : v 0 = w 0) (h1 : v 1 = w 1) : v = w := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-! ### R15. `rintro ⟨rfl, rfl⟩` · goal `x = ![a, b] ∧ y = ![c, d] → …` → `x`, `y` replaced everywhere -/
example (a b c d : ℝ) (P : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) (h : P ![a, b] ![c, d])
    (x y : Fin 2 → ℝ) : x = ![a, b] ∧ y = ![c, d] → P x y := by
  rintro ⟨rfl, rfl⟩
  exact h

/-! ### R16. `norm_num` · closes a numeric goal; it evaluates literal entries and their sums by itself -/
example : ∑ i, (![1/4, 3/4] : Fin 2 → ℝ) i = 1 := by
  norm_num

/-! # Part W · Worked combinations (not the exercise's game)
`gain x y` is what a player gets who mixes with `x` while the other independently mixes with `y`: 2 if both pick
index 0, 1 if both pick index 1, and 0 otherwise. -/

def gain (x y : Fin 2 → ℝ) : ℝ := x ⬝ᵥ (B *ᵥ y)

/-! ### W1. A bilinear payoff as a polynomial: R1, R2–R4 together, R5, R6 -/
theorem gain_eq (x y : Fin 2 → ℝ) : gain x y = 2 * (x 0 * y 0) + x 1 * y 1 := by
  unfold gain B
  simp only [dotProduct, mulVec, Fin.sum_univ_two]
  simp
  ring

/-! ### W2. A bound against every mixed strategy, tested at one pure strategy: R10, R11, W1, R12 -/
example (y : Fin 2 → ℝ) (c : ℝ) (h : ∀ x' ∈ stdSimplex ℝ (Fin 2), gain x' y ≤ c) :
    2 * y 0 ≤ c := by
  have h0 := h (Pi.single 0 1) (single_mem_stdSimplex ℝ 0)
  rw [gain_eq] at h0
  simp at h0
  exact h0

/-! ### W3. A vector from linear facts about its entries: R14, R5, R13 -/
example (p : Fin 2 → ℝ) (h : p 0 = 3 * p 1) (h1 : p 0 + p 1 = 1) : p = ![3/4, 1/4] := by
  ext i
  fin_cases i <;> simp
  · linarith
  · linarith

/-! ### W4. A literal vector is a mixed strategy: R9, `fin_cases`, R16 -/
example : (![1/4, 3/4] : Fin 2 → ℝ) ∈ stdSimplex ℝ (Fin 2) := by
  constructor
  · intro i
    fin_cases i <;> norm_num
  · norm_num

/-! ### W5. Indifference: against `![1/3, 2/3]`, every mixed strategy gains the same -/
example (x : Fin 2 → ℝ) (hx : x ∈ stdSimplex ℝ (Fin 2)) : gain x ![1/3, 2/3] = 2 / 3 := by
  obtain ⟨_, h1⟩ := hx
  rw [Fin.sum_univ_two] at h1
  rw [gain_eq]
  simp
  linarith

end M298Guide
