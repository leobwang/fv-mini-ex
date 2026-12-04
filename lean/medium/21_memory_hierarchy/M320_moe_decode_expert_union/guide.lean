/- Guide for M320 (MoE decode reads the union of routed experts).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
`G` is a goal that the entry does not touch.
Part W: worked combinations on objects that are NOT the exercise's (a family `pair` of two-element
sets, a family `single` of one-element sets, E166's per-unit cost `x / n` and capped value
`min c (x + 1)`).
Assumed: Lean basics (E001–E033), E166 (the roofline model), M319 (`kTime` and its `calc`).
-/
import Mathlib

namespace M320Guide

/-- A value capped at `c`. -/
def capped (c x : ℝ) : ℝ := min c (x + 1)

/-- A cost `x` shared out over `n` units. -/
noncomputable def perUnit (x n : ℝ) : ℝ := x / n

/-- Index `i` of `Fin 3` picks the two numbers `i` and `i + 3`. -/
def pair (i : Fin 3) : Finset ℕ := {i.val, i.val + 3}

/-- Index `i` of `Fin 3` picks itself alone. -/
def single (i : Fin 3) : Finset (Fin 3) := {i}

/-! # Part R · Reference entries -/

/-! ## Unfolding and splitting -/

/-! ### R1. `rw [D₁, D₂]` · goal: each defined name, outermost first, → its body
`rw [D₁, D₂]` is `rw [D₁]` then `rw [D₂]`. `D₂` only appears once `D₁` is unfolded. -/
example (y c x : ℝ) (P : ℝ → Prop) (h : P (y / min c (x + 1))) : P (perUnit y (capped c x)) := by
  rw [perUnit, capped]
  exact h

/-! ### R2. `apply le_min` · goal `a ≤ min b c` → two goals `a ≤ b` and `a ≤ c`
`le_min : a ≤ b → a ≤ c → a ≤ min b c`: to be below a minimum, be below both. -/
example (a b c : ℕ) (hb : a ≤ b) (hc : a ≤ c) : a ≤ min b c := by
  apply le_min
  · exact hb
  · exact hc

/-! ## Finite sets: members, subsets, sizes -/

/-! ### R3. `Finset.mem_univ x` · closes `x ∈ Finset.univ`
`Finset.univ` is the set of ALL elements of a finite type such as `Fin n`. -/
example (n : ℕ) (x : Fin n) : x ∈ Finset.univ := by
  exact Finset.mem_univ x

/-! ### R4. `⟨0, hn⟩ : Fin n` · builds the element `0` of `Fin n` from `hn : 0 < n`
An element of `Fin n` is a number together with a proof that it is below `n`. `Fin n` is empty
when `n = 0`, so there is no `0 : Fin n` without `hn`. -/
example (n : ℕ) (hn : 0 < n) (P : Fin n → Prop) (h : ∀ i, P i) : P ⟨0, hn⟩ := by
  exact h ⟨0, hn⟩

/-! ### R5. `Finset.subset_biUnion_of_mem t ha` · one member of a family lies inside the union
`Finset.subset_biUnion_of_mem t : a ∈ s → t a ⊆ s.biUnion t`. `s.biUnion t` is the union of the
sets `t a` over all `a ∈ s`. -/
example {ι α : Type} [DecidableEq α] (s : Finset ι) (t : ι → Finset α) (a : ι) (ha : a ∈ s)
    (G : Prop) (g : t a ⊆ s.biUnion t → G) : G := by
  have h := Finset.subset_biUnion_of_mem t ha
  exact g h

/-! ### R6. `Finset.card_le_card hst` · context gains `s.card ≤ t.card` from `hst : s ⊆ t`
`Finset.card_le_card : s ⊆ t → s.card ≤ t.card`. `s.card` is the number of elements of `s`. -/
example {α : Type} (s t : Finset α) (hst : s ⊆ t) (G : Prop) (g : s.card ≤ t.card → G) : G := by
  have h := Finset.card_le_card hst
  exact g h

/-! ### R7. `rw [hf] at h` with `hf : ∀ i, f i = c` · hypothesis `h`: `f a` → `c`
`rw` instantiates the `∀` with the first `f _` it finds in `h`. -/
example {ι : Type} (f : ι → ℕ) (c m : ℕ) (a : ι) (hf : ∀ i, f i = c) (h : f a ≤ m) : c ≤ m := by
  rw [hf] at h
  exact h

/-! ### R8. `Finset.card_biUnion_le` · context gains: a union has at most the sum of the sizes
`Finset.card_biUnion_le : (s.biUnion t).card ≤ ∑ a ∈ s, (t a).card`. Its `s` and `t` are implicit:
name them, `(s := s) (t := t)`, so that `have` knows which union you mean. -/
example {ι α : Type} [DecidableEq α] (s : Finset ι) (t : ι → Finset α) (G : Prop)
    (g : (s.biUnion t).card ≤ ∑ a ∈ s, (t a).card → G) : G := by
  have h := Finset.card_biUnion_le (s := s) (t := t)
  exact g h

/-! ### R9. `simp [hf] at h` · hypothesis `h`: a sum of a constant over `Fin n` → `n * c`
With `hf : ∀ i, f i = c`, every term becomes `c`, and `simp` knows `∑ i : Fin n, c = n * c`
(`Finset.sum_const`, `Finset.card_univ`, `Fintype.card_fin`, `smul_eq_mul`). -/
example (n c m : ℕ) (f : Fin n → ℕ) (hf : ∀ i, f i = c) (h : m ≤ ∑ i, f i) : m ≤ n * c := by
  simp [hf] at h
  exact h

/-! ### R10. `Finset.card_le_univ s` · context gains `s.card ≤ Fintype.card α`
`Fintype.card α` is the number of elements of the finite type `α`. -/
example {α : Type} [Fintype α] (s : Finset α) (G : Prop) (g : s.card ≤ Fintype.card α → G) : G := by
  have h := Finset.card_le_univ s
  exact g h

/-! ### R11. `rw [Fintype.card_fin] at h` · hypothesis `h`: `Fintype.card (Fin n)` → `n`
`Fintype.card_fin : Fintype.card (Fin n) = n`. Without `at h` it rewrites the goal. -/
example (n m : ℕ) (h : m ≤ Fintype.card (Fin n)) : m ≤ n := by
  rw [Fintype.card_fin] at h
  exact h

/-! ## From ℕ to ℝ -/

/-! ### R12. `Nat.cast_le.mpr h` · a `≤` between natural numbers, cast into `ℝ`
`Nat.cast_le : (↑m : ℝ) ≤ ↑n ↔ m ≤ n`; `.mpr` uses it right to left. `exact_mod_cast h` does the same. -/
example (m n : ℕ) (h : m ≤ n) : (m : ℝ) ≤ n := by
  exact Nat.cast_le.mpr h

/-! ### R13. `hx.le` · `0 ≤ x` from `hx : 0 < x`
`LT.lt.le : a < b → a ≤ b`, written with dot notation on the proof `hx`. -/
example (x : ℝ) (hx : 0 < x) : 0 ≤ x := by
  exact hx.le

/-! ### R14. `mul_le_mul_of_nonneg_right h hc` · context gains `a * c ≤ b * c`
`mul_le_mul_of_nonneg_right : a ≤ b → 0 ≤ c → a * c ≤ b * c`: multiply both sides on the right. -/
example (a b c : ℝ) (hab : a ≤ b) (hc : 0 ≤ c) (G : Prop) (g : a * c ≤ b * c → G) : G := by
  have h := mul_le_mul_of_nonneg_right hab hc
  exact g h

/-! ## Comparing quotients (as in M319) -/

/-! ### R15. `calc _ ≤ m := ?_` / `_ = n := ?_` / `_ ≤ c := ?_` · goal `a ≤ c` → three goals
The first `_` is the goal's left side. Each `?_` becomes a goal; you may also write a proof there. -/
example (a m n c : ℝ) (h₁ : a ≤ m) (h₂ : m = n) (h₃ : n ≤ c) : a ≤ c := by
  calc _ ≤ m := ?_
    _ = n := ?_
    _ ≤ c := ?_
  · exact h₁
  · exact h₂
  · exact h₃

/-! ### R16. `apply div_le_div_of_nonneg_left` · goal `a / b ≤ a / c` → three goals
`div_le_div_of_nonneg_left : 0 ≤ a → 0 < c → c ≤ b → a / b ≤ a / c`: a larger denominator gives a
smaller quotient. -/
example (a b c : ℝ) (ha : 0 ≤ a) (hc : 0 < c) (hcb : c ≤ b) : a / b ≤ a / c := by
  apply div_le_div_of_nonneg_left
  exacts [ha, hc, hcb]

/-! ### R17. `positivity` · closes `0 < e` or `0 ≤ e` for `e` built from `+ * /` and positive pieces
It reads hypotheses `0 < x` for the variables, and knows that a cast `↑n` of a natural number is
`≥ 0`. It does not prove `x < y`. -/
example (x y : ℝ) (n : ℕ) (hx : 0 < x) (hy : 0 < y) : 0 < (x + ↑n * y) / y := by
  positivity

/-! ### R18. `le_max_right a b` · closes `b ≤ max a b`
`exact le_max_right _ _` lets Lean find `a` and `b`. -/
example {α : Type} [LinearOrder α] (a b : α) : b ≤ max a b := by
  exact le_max_right a b

/-! ### R19. `rw [div_div_eq_mul_div]` · goal: `a / (b / c)` → `a * c / b`
`div_div_eq_mul_div : a / (b / c) = a * c / b`. It rewrites the first nested division it finds. -/
example (a b c : ℝ) (P : ℝ → Prop) (h : P (a * c / b)) : P (a / (b / c)) := by
  rw [div_div_eq_mul_div]
  exact h

/-! ### R20. `rw [mul_comm (n : ℝ) x]` · goal: only the product `↑n * x` → `x * ↑n`
When `n : ℕ` appears cast into `ℝ`, write the cast: `mul_comm n x` makes Lean read the product in
`ℕ`, and `x : ℝ` does not fit ("Application type mismatch"). -/
example (n : ℕ) (x : ℝ) (P : ℝ → Prop) (h : P (x * n)) : P (n * x) := by
  rw [mul_comm (n : ℝ) x]
  exact h

/-! ### R21. `linarith` · closes a goal that adds up from the hypotheses (`≤ < =` over ℝ)
A product such as `↑m * c` is one unknown to it; it matches the same product in a hypothesis. -/
example (a m n c : ℝ) (h : m * c ≤ n * c) : a + m * c ≤ a + n * c := by
  linarith

/-! ## A set that contains everything -/

/-! ### R22. `apply Finset.eq_univ_of_forall` · goal `s = Finset.univ` → `∀ x, x ∈ s`
`Finset.eq_univ_of_forall : (∀ x, x ∈ s) → s = Finset.univ`. -/
example {α : Type} [Fintype α] (s : Finset α) (h : ∀ x, x ∈ s) : s = Finset.univ := by
  apply Finset.eq_univ_of_forall
  exact h

/-! ### R23. `rw [Finset.mem_biUnion]` · goal: membership in a union → "in some member"
`Finset.mem_biUnion : x ∈ s.biUnion t ↔ ∃ a ∈ s, x ∈ t a`. -/
example {ι α : Type} [DecidableEq α] (s : Finset ι) (t : ι → Finset α) (x : α)
    (h : ∃ a ∈ s, x ∈ t a) : x ∈ s.biUnion t := by
  rw [Finset.mem_biUnion]
  exact h

/-! ### R24. `exact ⟨a, ha, hx⟩` · closes `∃ a ∈ s, Q a`
`∃ a ∈ s, Q a` means `∃ a, a ∈ s ∧ Q a`, so the anonymous constructor takes three parts: the
witness, its membership, and the property. -/
example {ι : Type} (s : Finset ι) (Q : ι → Prop) (a : ι) (ha : a ∈ s) (hq : Q a) :
    ∃ i ∈ s, Q i := by
  exact ⟨a, ha, hq⟩

/-! ### R25. `rw [Finset.card_univ]` · goal: `Finset.univ.card` → `Fintype.card α`
Follow it with `rw [Fintype.card_fin]` (R11) when `α` is `Fin n`. -/
example (n : ℕ) (P : ℕ → Prop) (h : P (Fintype.card (Fin n))) : P (Finset.univ : Finset (Fin n)).card := by
  rw [Finset.card_univ]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. One member bounds the union from below (R3 → R5 → R6, then R7)
`pair 0 = {0, 3}` has two elements, so the union of all three pairs has at least two. -/
example (hp : ∀ i, (pair i).card = 2) : 2 ≤ (Finset.univ.biUnion pair).card := by
  have h := Finset.card_le_card (Finset.subset_biUnion_of_mem pair (Finset.mem_univ 0))
  rw [hp] at h
  exact h

/-! ### W2. The union is at most the sum of the sizes (R8, R9)
Three sets of two elements: at most `3 * 2`, which `simp` computes to `6`. -/
example (hp : ∀ i, (pair i).card = 2) : (Finset.univ.biUnion pair).card ≤ 6 := by
  have h := Finset.card_biUnion_le (s := Finset.univ) (t := pair)
  simp [hp] at h
  exact h

/-! ### W3. A natural-number bound, cast and scaled (R12, R13, R14, R21) -/
example (m n : ℕ) (a c : ℝ) (hmn : m ≤ n) (hc : 0 < c) : a + m * c ≤ a + n * c := by
  have hcast : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
  have h := mul_le_mul_of_nonneg_right hcast hc.le
  linarith

/-! ### W4. Every index is covered, so the union is everything (R22, R23, R24 with R3) -/
example : Finset.univ.biUnion single = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro x
  rw [Finset.mem_biUnion]
  exact ⟨x, Finset.mem_univ x, by simp [single]⟩

/-! ### W5. A quotient by a `max`, through two middle terms (R15–R19, R21)
`y` plays the batch, `max a ((b + d) / 2)` the step time, `b + d` the bytes and `d ≥ 0` extra bytes. -/
example (y a b d : ℝ) (hy : 0 < y) (hb : 0 < b) (hd : 0 ≤ d) :
    y / max a ((b + d) / 2) ≤ 2 * y / b := by
  calc _ ≤ y / ((b + d) / 2) := ?_
    _ = 2 * y / (b + d) := ?_
    _ ≤ 2 * y / b := ?_
  · exact div_le_div_of_nonneg_left (by positivity) (by positivity) (le_max_right _ _)
  · rw [div_div_eq_mul_div, mul_comm y 2]
  · apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    linarith

end M320Guide
