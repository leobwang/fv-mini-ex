/- Guide for M280 (State prices rule out arbitrage).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
The guide's own objects, which are NOT the exercise's:
  `weighted w f`     the total of `f x` weighted by `w x`, over all `x : Fin k`;
  `total f`          the plain total of `f x` over all `x : Fin k`.
Part W: worked combinations on these objects and on plain sums.
Assumed: Lean basics (E001–E033), E156 (the one-period market of topic 18), and M277
(`unfold`, sums `∑ x, …` over all of `Fin n`, `apply`/`intro` through `NoArbitrage`, `obtain` on an
`∃`, `linarith`).
-/
import Mathlib

namespace M280Guide

/-- The total of `f x` weighted by `w x`, over every `x : Fin k`. -/
def weighted {k : ℕ} (w f : Fin k → ℝ) : ℝ := ∑ x, w x * f x

/-- The plain total of `f x` over every `x : Fin k`. -/
def total {k : ℕ} (f : Fin k → ℝ) : ℝ := ∑ x, f x

/-! # Part R · Reference entries -/

/-! ## Unfolding and taking hypotheses apart -/

/-! ### R1. `unfold f g` · goal: both names → their bodies, wherever they occur -/
example {k : ℕ} (w f : Fin k → ℝ) (P : ℝ → ℝ → Prop) (h : P (∑ x, w x * f x) (∑ x, f x)) :
    P (weighted w f) (total f) := by
  unfold weighted total
  exact h

/-! ### R2. `obtain ⟨-, hb⟩ := h` · context: `h : A ∧ B` → `hb : B` (the `-` drops `A`)
`obtain ⟨ha, -⟩ := h` keeps `A` instead. Either way `h` leaves the context. It works through a
`def` whose body is an `∧`, such as `IsStatePrice`. -/
example (A B G : Prop) (h : A ∧ B) (hG : B → G) : G := by
  obtain ⟨-, hb⟩ := h
  exact hG hb

/-! ## Rewriting inside sums -/

/-! ### R3. `simp only [h]` with `h : ∀ i, f i = g i` · goal: every `f i` → `g i`, under `∑` too
`rw [h]` cannot do this: under `∑ i` the `i` is bound, and `rw` finds no `f ?i` to rewrite. -/
example {k : ℕ} (f g c : Fin k → ℝ) (h : ∀ i, f i = g i) (P : ℝ → Prop)
    (hP : P (∑ i, c i * g i)) : P (∑ i, c i * f i) := by
  simp only [h]
  exact hP

/-! ### R4. `Finset.mul_sum` · goal: `a * ∑ j, f j` → `∑ j, a * f j`
With `simp only` it also works inside an outer `∑`, where `rw` cannot reach. -/
example {k m : ℕ} (a : Fin k → ℝ) (f : Fin m → ℝ) (P : ℝ → Prop)
    (h : P (∑ i, ∑ j, a i * f j)) : P (∑ i, a i * ∑ j, f j) := by
  simp only [Finset.mul_sum]
  exact h

/-! ### R5. `Finset.sum_comm` · goal: `∑ x, ∑ y, f x y` → `∑ y, ∑ x, f x y`
`rw [Finset.sum_comm]` swaps the first double sum it meets, i.e. the one on the left of `=`. -/
example {α β : Type} [Fintype α] [Fintype β] (f : α → β → ℝ) (P : ℝ → Prop)
    (h : P (∑ y, ∑ x, f x y)) : P (∑ x, ∑ y, f x y) := by
  rw [Finset.sum_comm]
  exact h

/-! ### R6. `simp only [mul_left_comm]` · closes a goal whose sides differ by moving a front factor
`mul_left_comm : a * (b * c) = b * (a * c)`. On right-nested products `simp` uses it to put the front
factors in one fixed order, on both sides and under `∑`; when both sides then agree, the goal is
closed. It does not handle every reordering: `a * b = b * a` makes no progress and
`a * (b * c) = c * (b * a)` stays open. For any reordering use `ac_rfl` (also under `∑`), or `ring`
when there is no `∑`. -/
example {k : ℕ} (a c : Fin k → ℝ) (b : ℝ) :
    ∑ x, a x * (b * c x) = ∑ x, b * (a x * c x) := by
  simp only [mul_left_comm]

-- Any other reordering (here `mul_left_comm` alone makes no progress): `ac_rfl`.
example {k : ℕ} (a c : Fin k → ℝ) (b : ℝ) :
    ∑ x, a x * (c x * b) = ∑ x, b * (c x * a x) := by
  ac_rfl

/-! ## Assuming an arbitrage -/

/-! ### R7. `intro x hx` · goal `∀ x, ¬A x` → goal `False`, context gains `x` and `hx : A x`
`¬A x` means `A x → False`, so `intro` takes the hypothesis too. It works when the goal is a `def`
that unfolds to `∀ x, ¬A x`, such as `NoArbitrage M`. -/
example {α : Type} (A : α → Prop) (hA : ∀ x, A x → False) : ∀ x, ¬A x := by
  intro x hx
  exact hA x hx

/-! ### R8. `obtain ⟨ha, hb, hc⟩ := h` · context: `h : A ∧ B ∧ C` → `ha : A`, `hb : B`, `hc : C` -/
example (A B C G : Prop) (h : A ∧ B ∧ C) (hG : A → B → C → G) : G := by
  obtain ⟨ha, hb, hc⟩ := h
  exact hG ha hb hc

/-! ### R9. `have h := e` · context gains `h`, with the type of `e` (no need to write it)
Use it to apply a theorem proved earlier in the file to the objects at hand. -/
example (Q : ℕ → Prop) (hq : ∀ m, Q m) (G : Prop) (hG : Q 3 → G) : G := by
  have h := hq 3
  exact hG h

/-! ## Signs of products and sums -/

/-! ### R10. `mul_nonneg`, `h.le` · `0 ≤ a → 0 ≤ b → 0 ≤ a * b`; `(h : 0 < a).le : 0 ≤ a` -/
example (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  exact mul_nonneg ha.le hb

/-! ### R11. `Finset.sum_nonneg` · `(∀ i ∈ s, 0 ≤ f i) → 0 ≤ ∑ i ∈ s, f i`
Here `s` is `Finset.univ`, all of a finite type, and `∑ i ∈ Finset.univ, f i` prints as `∑ i, f i`. -/
example {α : Type} [Fintype α] (f : α → ℝ) (h : ∀ i ∈ Finset.univ, 0 ≤ f i) (G : Prop)
    (hG : 0 ≤ ∑ i, f i → G) : G := by
  have hs := Finset.sum_nonneg h
  exact hG hs

/-! ### R12. `rcases h with hc | ⟨w, hw⟩` · `h : C ∨ ∃ ω, D ω` → two goals
The first goal gets `hc : C`, the second a witness `w` and `hw : D w`. -/
example {Ω : Type} (C G : Prop) (D : Ω → Prop) (h : C ∨ ∃ ω, D ω) (h1 : C → G)
    (h2 : ∀ ω, D ω → G) : G := by
  rcases h with hc | ⟨w, hw⟩
  · exact h1 hc
  · exact h2 w hw

/-! ### R13. `mul_pos` · `0 < a → 0 < b → 0 < a * b` -/
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  exact mul_pos ha hb

/-! ### R14. `Finset.sum_pos'`, `Finset.mem_univ` · terms `≥ 0` and one term `> 0` → sum `> 0`
`Finset.sum_pos' : (∀ i ∈ s, 0 ≤ f i) → (∃ i ∈ s, 0 < f i) → 0 < ∑ i ∈ s, f i`. The second
argument is `⟨w, Finset.mem_univ w, hw⟩`: the index, the proof it is in `s`, and `hw : 0 < f w`. -/
example {α : Type} [Fintype α] (f : α → ℝ) (h : ∀ i ∈ Finset.univ, 0 ≤ f i) (w : α)
    (hw : 0 < f w) (G : Prop) (hG : 0 < ∑ i, f i → G) : G := by
  have hs := Finset.sum_pos' h ⟨w, Finset.mem_univ w, hw⟩
  exact hG hs

/-! ### R15. `linarith` · closes `False` (or a linear goal) from linear hypotheses
It treats a whole sum `∑ i, f i` as one unknown, so `c = S`, `0 ≤ S`, `c < 0` contradict. -/
example (c S : ℝ) (h1 : c = S) (h2 : 0 ≤ S) (h3 : c < 0) : False := by
  linarith

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A table `t i j` read by rows, then by columns: R1, R4, R5
The factors already agree after the swap, so `rw` closes the goal and R6 is not needed. -/
example {k m : ℕ} (a : Fin k → ℝ) (t : Fin k → Fin m → ℝ) :
    weighted a (fun i => ∑ j, t i j) = ∑ j, ∑ i, a i * t i j := by
  unfold weighted
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]

/-! ### W2. Positive weights times squares: R10 inside R11 -/
example {k : ℕ} (w f : Fin k → ℝ) (hw : ∀ x, 0 < w x) : 0 ≤ weighted w (fun x => f x ^ 2) := by
  unfold weighted
  exact Finset.sum_nonneg (fun x _ => mul_nonneg (hw x).le (sq_nonneg (f x)))

/-! ### W3. A deal that is strictly good in one of two ways: R12, then R11 or R13 + R14, and R15 -/
example {k : ℕ} (w f : Fin k → ℝ) (c : ℝ) (hw : ∀ x, 0 < w x) (hf : ∀ x, 0 ≤ f x)
    (hc : 0 ≤ c) (h : 0 < c ∨ ∃ x, 0 < f x) : 0 < c + ∑ x, w x * f x := by
  have hnn : ∀ x ∈ Finset.univ, 0 ≤ w x * f x := fun x _ => mul_nonneg (hw x).le (hf x)
  rcases h with hc' | ⟨x₀, hx₀⟩
  · have hs := Finset.sum_nonneg hnn
    linarith
  · have hs := Finset.sum_pos' hnn ⟨x₀, Finset.mem_univ x₀, mul_pos (hw x₀) hx₀⟩
    linarith

end M280Guide
