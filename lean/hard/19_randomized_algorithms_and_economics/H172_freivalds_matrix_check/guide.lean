/- Guide for H172 (Freivalds' algorithm checks matrix products).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became. Entries
that change the context have a goal `G` and a `g : … → G` that uses the new fact.
Part W: worked combinations on objects that are NOT the exercise's (single coins, a die, integer vectors).
Assumed: Lean basics.
-/
import Mathlib

open Matrix

namespace H172Guide

/-! # Part R · Reference entries -/

/-! ## The test and the error matrix -/

/-! ### R1. `unfold d` · goal: a defined name (with its arguments) → its body -/
def Fixes {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (v : Fin n → ℚ) : Prop := M *ᵥ v = v
example {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (v : Fin n → ℚ) (h : M *ᵥ v = v) : Fixes M v := by
  unfold Fixes
  exact h

/-! ### R2. `rw [Matrix.mulVec_mulVec]` · goal: two matrices applied in a row → their product applied once -/
example {K : Type} [Field K] {n : ℕ} (M N : Matrix (Fin n) (Fin n) K) (v : Fin n → K)
    (P : (Fin n → K) → Prop) (h : P ((M * N) *ᵥ v)) : P (M *ᵥ (N *ᵥ v)) := by
  rw [Matrix.mulVec_mulVec]
  exact h

/-! ### R3. `rw [Matrix.sub_mulVec]` · goal: a difference of matrices applied to `v` → a difference of vectors -/
example {K : Type} [Field K] {n : ℕ} (M N : Matrix (Fin n) (Fin n) K) (v : Fin n → K)
    (P : (Fin n → K) → Prop) (h : P (M *ᵥ v - N *ᵥ v)) : P ((M - N) *ᵥ v) := by
  rw [Matrix.sub_mulVec]
  exact h

/-! ### R4. `rw [sub_eq_zero]` · goal: `a - b = 0` → `a = b` -/
example {G : Type} [AddGroup G] (a b : G) (P : Prop → Prop) (h : P (a = b)) : P (a - b = 0) := by
  rw [sub_eq_zero]
  exact h

/-! ## Vectors, entry by entry -/

/-! ### R5. `funext k` · goal: equal functions → context gains `k`, goal is equality at `k` -/
example {α β : Type} (f g : α → β) (h : ∀ k, f k = g k) : f = g := by
  funext k
  exact h k

/-! ### R6. `rw [Pi.add_apply]` · goal: a sum of vectors, at position `k` → the sum of the two entries -/
example {K : Type} [Field K] {n : ℕ} (u v : Fin n → K) (k : Fin n) (P : K → Prop)
    (h : P (u k + v k)) : P ((u + v) k) := by
  rw [Pi.add_apply]
  exact h

/-! ### R7. `by_cases hk : q` · goal list: one goal with `hk : q`, one with `hk : ¬q` -/
example {n : ℕ} (k j : Fin n) (G : Prop) (h1 : k = j → G) (h2 : ¬k = j → G) : G := by
  by_cases hk : k = j
  · exact h1 hk
  · exact h2 hk

/-! ### R8. `subst hk` · context: `hk : k = j` disappears, and `k` replaces `j` everywhere -/
example {n : ℕ} (k j : Fin n) (hk : k = j) (Q : Fin n → Fin n → Prop) (h : ∀ x, Q x x) : Q k j := by
  subst hk
  exact h k

/-! ### R9. `rw [Function.update_self]` · goal: the updated function, at the updated position → the new value -/
example {n : ℕ} {β : Type} (f : Fin n → β) (j : Fin n) (b : β) (P : β → Prop) (h : P b) :
    P (Function.update f j b j) := by
  rw [Function.update_self]
  exact h

/-! ### R10. `rw [Function.update_of_ne hk]` · goal: the updated function, anywhere else → the old value -/
example {n : ℕ} {β : Type} (f : Fin n → β) (j k : Fin n) (hk : ¬k = j) (b : β) (P : β → Prop)
    (h : P (f k)) : P (Function.update f j b k) := by
  rw [Function.update_of_ne hk]
  exact h

/-! ### R11. `rw [Pi.single_eq_same]` · goal: the vector `Pi.single j x`, at position `j` → `x` -/
example {K : Type} [Field K] {n : ℕ} (j : Fin n) (x : K) (P : K → Prop) (h : P x) :
    P ((Pi.single j x : Fin n → K) j) := by
  rw [Pi.single_eq_same]
  exact h

/-! ### R12. `rw [Pi.single_eq_of_ne hk]` · goal: the vector `Pi.single j x`, anywhere else → `0` -/
example {K : Type} [Field K] {n : ℕ} (j k : Fin n) (hk : ¬k = j) (x : K) (P : K → Prop) (h : P 0) :
    P ((Pi.single j x : Fin n → K) k) := by
  rw [Pi.single_eq_of_ne hk]
  exact h

/-! ### R13. `cases f k` · goal list: one goal with `false` and one with `true` in place of the Boolean `f k` -/
example {n : ℕ} (f : Fin n → Bool) (k : Fin n) (P : Bool → Prop) (h0 : P false) (h1 : P true) :
    P (f k) := by
  cases f k
  · exact h0
  · exact h1

/-! ### R14. `simp` · closes a goal where every `if` has a known Boolean and the rest is numerals,
and the goals `1 ≠ 0`, `-1 ≠ 0` in a field -/
example {K : Type} [Field K] :
    (1 : K) = (if (!true) = true then 1 else 0) + if true = true then 1 else 0 := by
  simp
example {K : Type} [Field K] : (-1 : K) ≠ 0 := by
  simp

/-! ### R15. `rw [add_zero]` · goal: `a + 0` → `a` -/
example {K : Type} [Field K] (a : K) (P : K → Prop) (h : P a) : P (a + 0) := by
  rw [add_zero]
  exact h

/-! ## One row of a matrix times a vector -/

/-! ### R16. `rw [Matrix.mulVec_add]` · goal: a matrix times a sum of vectors → a sum of products -/
example {K : Type} [Field K] {n : ℕ} (M : Matrix (Fin n) (Fin n) K) (u v : Fin n → K)
    (P : (Fin n → K) → Prop) (h : P (M *ᵥ u + M *ᵥ v)) : P (M *ᵥ (u + v)) := by
  rw [Matrix.mulVec_add]
  exact h

/-! ### R17. `rw [zero_add]` · goal: `0 + a` → `a` -/
example {K : Type} [Field K] (a : K) (P : K → Prop) (h : P a) : P (0 + a) := by
  rw [zero_add]
  exact h

/-! ### R18. `rw [Matrix.mulVec_single, Pi.smul_apply, op_smul_eq_mul, Matrix.col_apply]` · goal:
row `i` of `M` times the vector with the single entry `x` at `j` → `M i j * x`
`MulOpposite.op x •` is "multiply by `x` on the right"; the third lemma removes it. -/
example {K : Type} [Field K] {n : ℕ} (M : Matrix (Fin n) (Fin n) K) (i j : Fin n) (x : K)
    (P : K → Prop) (h : P (M i j * x)) : P ((M *ᵥ Pi.single j x) i) := by
  rw [Matrix.mulVec_single]
  rw [Pi.smul_apply]
  rw [op_smul_eq_mul]
  rw [Matrix.col_apply]
  exact h

/-! ### R19. `apply mul_ne_zero ha` · goal: `a * b ≠ 0` → `b ≠ 0`, when `ha : a ≠ 0` -/
example {K : Type} [Field K] (a b : K) (ha : a ≠ 0) (h : b ≠ 0) : a * b ≠ 0 := by
  apply mul_ne_zero ha
  exact h

/-! ### R20. `split_ifs` · goal list: one goal per branch of the `if` -/
example {K : Type} [Field K] (c : Bool) (x y : K) (P : K → Prop) (h1 : P x) (h2 : P y) :
    P (if c = true then x else y) := by
  split_ifs
  · exact h1
  · exact h2

/-! ## A nonzero entry -/

/-! ### R21. `by_contra hc` · context gains the negation of the goal; goal → `False` -/
example (G : Prop) (g : ¬G → False) : G := by
  by_contra hc
  exact g hc

/-! ### R22. `push Not at hc` · context: `¬∃ … ≠ …` → `∀ … = …` -/
example {K : Type} [Field K] {n : ℕ} (M : Matrix (Fin n) (Fin n) K) (G : Prop)
    (g : (∀ i j, M i j = 0) → G) (hc : ¬∃ i j, M i j ≠ 0) : G := by
  push Not at hc
  exact g hc

/-! ### R23. `have hM : M = N := Matrix.ext hc` · context gains a matrix equation, from equal entries -/
example {K : Type} [Field K] {n : ℕ} (M : Matrix (Fin n) (Fin n) K) (G : Prop) (g : M = 0 → G)
    (hc : ∀ i j, M i j = 0) : G := by
  have hM : M = 0 := Matrix.ext hc
  exact g hM

/-! ### R24. `have he := sub_eq_zero.mp hM` · context gains `a = b`, from `hM : a - b = 0` -/
example {G' : Type} [AddGroup G'] (a b : G') (G : Prop) (g : a = b → G) (hM : a - b = 0) : G := by
  have he := sub_eq_zero.mp hM
  exact g he

/-! ### R25. `obtain ⟨i, j, hij⟩ := hD` · context: an `∃ i j, …` → `i`, `j` and the fact about them -/
example {n : ℕ} (Q : Fin n → Fin n → Prop) (G : Prop) (g : ∀ i j, Q i j → G) (hD : ∃ i j, Q i j) :
    G := by
  obtain ⟨i, j, hij⟩ := hD
  exact g i j hij

/-! ## Counting with an injection -/

/-! ### R26. `apply Finset.card_le_card_of_injOn f` · goal: `s.card ≤ t.card` → two goals:
`f` maps `s` into `t`, and `f` is injective on `s` -/
example {α β : Type} (s : Finset α) (t : Finset β) (f : α → β) (h1 : Set.MapsTo f s t)
    (h2 : Set.InjOn f s) : s.card ≤ t.card := by
  apply Finset.card_le_card_of_injOn f
  · exact h1
  · exact h2

/-! ### R27. `simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hr ⊢` ·
context and goal: membership in a filtered set → the condition itself -/
example {α : Type} [Fintype α] (p q : α → Prop) [DecidablePred p] [DecidablePred q] (f : α → α)
    (r : α) (hr : r ∈ (↑(Finset.univ.filter fun x => p x) : Set α)) (g : p r → q (f r)) :
    f r ∈ (↑(Finset.univ.filter fun x => q x) : Set α) := by
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hr ⊢
  exact g hr

/-! ### R28. `have hi := congrFun hv i` · context gains one entry of an equation of functions -/
example {K : Type} [Field K] {n : ℕ} (u v : Fin n → K) (hv : u = v) (i : Fin n) (G : Prop)
    (g : u i = v i → G) : G := by
  have hi := congrFun hv i
  exact g hi

/-! ### R29. `intro r _ s _ hrs` · goal `Set.InjOn f S` → context gains two elements with the same image -/
example {α β : Type} (f : α → β) (S : Set α) (h : ∀ r s, f r = f s → r = s) : Set.InjOn f S := by
  intro r _ s _ hrs
  exact h r s hrs

/-! ### R30. `simp only [Function.update_self] at hk`, `simp only [Function.update_of_ne hkj] at hk` ·
context: evaluate updated functions inside `hk`, also when they sit in an applied `(fun f => …) f` -/
example {n : ℕ} (f g : Fin n → Bool) (k : Fin n) (G : Prop) (t : (!f k) = (!g k) → G)
    (hk : (fun f : Fin n → Bool => Function.update f k (!f k)) f k
      = (fun f : Fin n → Bool => Function.update f k (!f k)) g k) : G := by
  simp only [Function.update_self] at hk
  exact t hk
example {n : ℕ} (f g : Fin n → Bool) (j k : Fin n) (hkj : ¬k = j) (G : Prop) (t : f k = g k → G)
    (hk : (fun f : Fin n → Bool => Function.update f j (!f j)) f k
      = (fun f : Fin n → Bool => Function.update f j (!f j)) g k) : G := by
  simp only [Function.update_of_ne hkj] at hk
  exact t hk

/-! ### R31. `have hb := Bool.not_inj hk` · context gains `a = b`, from `hk : (!a) = !b` -/
example (a b : Bool) (hk : (!a) = !b) (G : Prop) (g : a = b → G) : G := by
  have hb := Bool.not_inj hk
  exact g hb

/-! ### R32. `have hs := Finset.card_filter_add_card_filter_not (s := Finset.univ) fun x => p x` ·
context gains: (number with `p`) + (number without `p`) = number of all -/
example {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] (G : Prop)
    (g : (Finset.univ.filter fun x => p x).card + (Finset.univ.filter fun x => ¬p x).card
      = (Finset.univ : Finset α).card → G) : G := by
  have hs := Finset.card_filter_add_card_filter_not (s := Finset.univ) fun x => p x
  exact g hs

/-! ### R33. `rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]` · goal: the
number of Boolean vectors of length `n` → `2 ^ n` -/
example {n : ℕ} (P : ℕ → Prop) (h : P (2 ^ n)) : P (Finset.univ : Finset (Fin n → Bool)).card := by
  rw [Finset.card_univ]
  rw [Fintype.card_fun]
  rw [Fintype.card_bool]
  rw [Fintype.card_fin]
  exact h

/-! ### R34. `omega` · closes linear (in)equalities in `ℕ`, using the context; `t` can be any term, such as
`2 ^ n` or a `.card` -/
example (a b t : ℕ) (hle : a ≤ b) (hs : a + b = t) : 2 * a ≤ t := by
  omega

/-! ## From counting to probability -/

/-! ### R35. `rw [PMF.toOuterMeasure_uniformOfFintype_apply]` · goal: a uniform probability → size / size -/
example {α : Type} [Fintype α] [Nonempty α] (p : α → Prop) [DecidablePred p] (P : ENNReal → Prop)
    (h : P (↑(Fintype.card ({x | p x} : Set α)) / ↑(Fintype.card α))) :
    P ((PMF.uniformOfFintype α).toOuterMeasure {x | p x}) := by
  rw [PMF.toOuterMeasure_uniformOfFintype_apply]
  exact h

/-! ### R36. `rw [Fintype.card_subtype]`, `simp only [Set.mem_setOf_eq]` · goal: the size of a set,
counted as a type → the size of a filtered `Finset` -/
example {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] (P : ℕ → Prop)
    (h : P (Finset.univ.filter fun x => p x).card) : P (Fintype.card ({x | p x} : Set α)) := by
  rw [Fintype.card_subtype]
  simp only [Set.mem_setOf_eq]
  exact h

/-! ### R37. `rw [ENNReal.div_le_iff hb hb']` · goal: `a / b ≤ c` → `a ≤ c * b`
In the exercise, `(by simp)` proves `b ≠ 0` and `b ≠ ⊤`. -/
example (a b c : ENNReal) (hb : b ≠ 0) (hb' : b ≠ ⊤) (h : a ≤ c * b) : a / b ≤ c := by
  rw [ENNReal.div_le_iff hb hb']
  exact h

/-! ### R38. `rw [one_div, ← ENNReal.div_eq_inv_mul]` · goal: `1 / c * b` → `b / c` -/
example (b c : ENNReal) (P : ENNReal → Prop) (h : P (b / c)) : P (1 / c * b) := by
  rw [one_div]
  rw [← ENNReal.div_eq_inv_mul]
  exact h

/-! ### R39. `rw [ENNReal.le_div_iff_mul_le hc hc']` · goal: `a ≤ b / c` → `a * c ≤ b`
In the exercise, `(by simp)` proves both side conditions. -/
example (a b c : ENNReal) (hc : c ≠ 0 ∨ b ≠ 0) (hc' : c ≠ ⊤ ∨ b ≠ ⊤) (h : a * c ≤ b) :
    a ≤ b / c := by
  rw [ENNReal.le_div_iff_mul_le hc hc']
  exact h

/-! ### R40. `rw [mul_comm]` · goal: the first product `a * b` it finds → `b * a` -/
example (a b : ENNReal) (P : ENNReal → Prop) (h : P (b * a)) : P (a * b) := by
  rw [mul_comm]
  exact h

/-! ### R41. `exact_mod_cast h` · closes a goal that is `h` up to casts from `ℕ` -/
example (a m : ℕ) (h : 3 * a ≤ m) : (3 : ENNReal) * ↑a ≤ ↑m := by
  exact_mod_cast h

/-! ### R42. `rw [sub_self]`, `rw [Matrix.zero_mulVec]` · goal: `M - M` → `0`, and `0 *ᵥ v` → `0` -/
example {K : Type} [Field K] {n : ℕ} (M : Matrix (Fin n) (Fin n) K) (v : Fin n → K)
    (P : (Fin n → K) → Prop) (h : P 0) : P ((M - M) *ᵥ v) := by
  rw [sub_self]
  rw [Matrix.zero_mulVec]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Updating one entry of an integer vector is adding a one-entry vector: R5–R12, then `ring` -/
example {n : ℕ} (v : Fin n → ℤ) (j : Fin n) (c : ℤ) :
    Function.update v j (3 * c) = v + Pi.single j (3 * c - v j) := by
  funext k
  rw [Pi.add_apply]
  by_cases hk : k = j
  · subst hk
    rw [Function.update_self, Pi.single_eq_same]
    ring
  · rw [Function.update_of_ne hk, Pi.single_eq_of_ne hk, add_zero]

/-! ### W2. At most half of the faces 0, …, 5 of a die are below 3: the injection `k ↦ k + 3`, R26–R34
`Fin 6` adds modulo 6, so `k + 3` is again a face. -/
example : 2 * (Finset.univ.filter fun k : Fin 6 => k < 3).card ≤ 6 := by
  have hle : (Finset.univ.filter fun k : Fin 6 => k < 3).card
      ≤ (Finset.univ.filter fun k : Fin 6 => ¬k < 3).card := by
    apply Finset.card_le_card_of_injOn (fun k => k + 3)
    · intro k hk
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hk ⊢
      omega
    · intro k _ l _ hkl
      exact add_right_cancel hkl
  have hs := Finset.card_filter_add_card_filter_not (s := Finset.univ) fun k : Fin 6 => k < 3
  rw [Finset.card_univ, Fintype.card_fin] at hs
  omega

/-! ### W3. The probability that a die shows less than 2 is at least 1/3: a LOWER bound, with R35–R41
The probability is now on the right of `≤`, so R39 clears its denominator, and R37 clears the 3. -/
example (h : 6 ≤ 3 * (Finset.univ.filter fun k : Fin 6 => k < 2).card) :
    1 / 3 ≤ (PMF.uniformOfFintype (Fin 6)).toOuterMeasure {k | k < 2} := by
  rw [PMF.toOuterMeasure_uniformOfFintype_apply]
  rw [Fintype.card_subtype, Fintype.card_fin]
  simp only [Set.mem_setOf_eq]
  rw [ENNReal.le_div_iff_mul_le (by simp) (by simp)]
  rw [one_div, ← ENNReal.div_eq_inv_mul]
  rw [ENNReal.div_le_iff (by simp) (by simp)]
  rw [mul_comm]
  exact_mod_cast h

end H172Guide
