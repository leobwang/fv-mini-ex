/- Guide for H161 (Speculative decoding samples exactly from the target model).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
`G` is any goal: an entry that only adds a hypothesis passes it on with `g : … → G`.
Part W: worked combinations on objects that are NOT the exercise's (a cap of 2 instead of 1, a
marked index with a constant payoff, `max a b` instead of `min a b`, squares instead of positive parts).
Assumed: Lean basics (E001–E033), `rcases` (E006), `linarith` (E035), `unfold` (E151).
-/
import Mathlib

open Finset

namespace H161Guide

/-! # Part R · Reference entries -/

/-! ## Opening definitions -/

/-- `ratio f g j` is the quotient of two scores at the index `j`. -/
noncomputable def ratio {ι : Type} (f g : ι → ℝ) (j : ι) : ℝ :=
  f j / g j

/-- `posMass f` adds up the positive parts of the entries of `f`. -/
noncomputable def posMass {ι : Type} [Fintype ι] (f : ι → ℝ) : ℝ :=
  ∑ j, max (f j) 0

/-! ### R1. `unfold ratio` · goal: the name → its body -/
example {ι : Type} (f g : ι → ℝ) (k : ι) (P : ℝ → Prop) (h : P (f k / g k)) : P (ratio f g k) := by
  unfold ratio
  exact h

/-! ## A number that may be zero -/

/-! ### R2. `rcases h.eq_or_lt with h0 | hpos` (`h : 0 ≤ a`) · goal list: the case `0 = a` and the case `0 < a`
`LE.le.eq_or_lt : a ≤ b → a = b ∨ a < b`. The first case is written `0 = a`, with the `0` on the left. -/
example (a : ℝ) (h : 0 ≤ a) (P : ℝ → Prop) (hz : P 0) (hp : 0 < a → P a) : P a := by
  rcases h.eq_or_lt with h0 | hpos
  · rw [← h0]
    exact hz
  · exact hp hpos

/-! ### R3. `rw [← h0]` (`h0 : 0 = a`) · goal: every `a` → `0`, also the one under `/`
Lean defines `b / 0 = 0`, so `b / 0` is a real number and nothing breaks. -/
example (a b : ℝ) (h0 : 0 = a) (P : ℝ → Prop) (h : P (0 * (b / 0))) : P (a * (b / a)) := by
  rw [← h0]
  exact h

/-! ### R4. `rw [zero_mul]`, then `rw [mul_one]` · goal: `0 * b` → `0`, `c * 1` → `c` -/
example (b c : ℝ) (P : ℝ → Prop) (h : P (0 + c)) : P (0 * b + c * 1) := by
  rw [zero_mul]
  rw [mul_one]
  exact h

/-! ## min and max -/

/-! ### R5. `rw [min_eq_right h]` (`h : b ≤ a`), `rw [min_eq_left h]` (`h : a ≤ b`) · goal: `min a b` → the smaller one
`min_eq_right : b ≤ a → min a b = b`, `min_eq_left : a ≤ b → min a b = a`. -/
example (a b : ℝ) (h : b ≤ a) (P : ℝ → Prop) (hP : P b) : P (min a b) := by
  rw [min_eq_right h]
  exact hP

example (a b : ℝ) (h : a ≤ b) (P : ℝ → Prop) (hP : P a) : P (min a b) := by
  rw [min_eq_left h]
  exact hP

/-! ### R6. `rw [max_eq_left (by linarith)]`, `rw [max_eq_right h]` · goal: `max a b` → the larger one
`max_eq_left : b ≤ a → max a b = a`, `max_eq_right : a ≤ b → max a b = b`. When the needed fact is not
a hypothesis as it stands (`0 ≤ b - a` from `h : a ≤ b`), prove it in place with `(by linarith)`. -/
example (a b : ℝ) (h : a ≤ b) (P : ℝ → Prop) (hP : P (b - a)) : P (max (b - a) 0) := by
  rw [max_eq_left (by linarith)]
  exact hP

example (a b : ℝ) (h : a ≤ b) (P : ℝ → Prop) (hP : P b) : P (max a b) := by
  rw [max_eq_right h]
  exact hP

/-! ### R7. `rw [mul_min_of_nonneg _ _ ha]` (`ha : 0 ≤ a`) · goal: `a * min b c` → `min (a * b) (a * c)`
`mul_min_of_nonneg (b c) : 0 ≤ a → a * min b c = min (a * b) (a * c)`. The two `_` are `b` and `c`. -/
example (a b c : ℝ) (ha : 0 ≤ a) (P : ℝ → Prop) (h : P (min (a * b) (a * c))) : P (a * min b c) := by
  rw [mul_min_of_nonneg _ _ ha]
  exact h

/-! ### R8. `rw [mul_div_cancel₀ _ hb]` (`hb : b ≠ 0`) · goal: `b * (a / b)` → `a`
`mul_div_cancel₀ (a) : b ≠ 0 → b * (a / b) = a`. From `hpos : 0 < b`, write `hpos.ne'`. A hypothesis
`hb : ¬b = 0` (what `by_cases` gives, R22) is the same as `b ≠ 0` and works as it stands. -/
example (a b : ℝ) (hpos : 0 < b) (P : ℝ → Prop) (h : P a) : P (b * (a / b)) := by
  rw [mul_div_cancel₀ _ hpos.ne']
  exact h

example (a b : ℝ) (hb : ¬b = 0) (P : ℝ → Prop) (h : P a) : P (b * (a / b)) := by
  rw [mul_div_cancel₀ _ hb]
  exact h

/-! ### R9. `rw [min_comm]` · closes `min b a = min a b`
`min_comm : min a b = min b a`. `rw` rewrites the first `min` it finds, and then the two sides are the
same, which `rw` closes by itself. -/
example (a b : ℝ) : min b a = min a b := by
  rw [min_comm]

/-! ### R10. `rcases le_total a b with h | h` · goal list: the case `a ≤ b` and the case `b ≤ a`
`le_total a b : a ≤ b ∨ b ≤ a`. Use it before R5 and R6, which each need one of the two orders. -/
example (a b : ℝ) (P : Prop) (h1 : a ≤ b → P) (h2 : b ≤ a → P) : P := by
  rcases le_total a b with h | h
  · exact h1 h
  · exact h2 h

/-! ## Sums over a finite index type -/

/-! ### R11. `simp only [mul_add, mul_ite, mul_one, mul_zero]` · goal: multiply into a `+` and an `if`, under `∑` too
`mul_add : a * (b + c) = a * b + a * c`, `mul_ite : (a * if P then b else c) = if P then a * b else a * c`,
`mul_sub : a * (b - c) = a * b - a * c`. `rw` cannot rewrite under the binder `∑ j`; `simp only` can. -/
example {ι : Type} [Fintype ι] [DecidableEq ι] (f g : ι → ℝ) (c : ℝ) (k : ι) (P : ℝ → Prop)
    (h : P (∑ j, ((if j = k then f j * g j else 0) + f j * c))) :
    P (∑ j, f j * ((g j * if j = k then 1 else 0) + c)) := by
  simp only [mul_add, mul_ite, mul_one, mul_zero]
  exact h

example {ι : Type} [Fintype ι] (f g : ι → ℝ) (P : ℝ → Prop) (h : P (∑ j, (f j - f j * g j))) :
    P (∑ j, f j * (1 - g j)) := by
  simp only [mul_sub, mul_one]
  exact h

/-! ### R12. `rw [Finset.sum_add_distrib]` · goal: `∑ j, (f j + g j)` → `∑ j, f j + ∑ j, g j`
`Finset.sum_add_distrib : ∑ i ∈ s, (f i + g i) = ∑ i ∈ s, f i + ∑ i ∈ s, g i`. `←` joins two sums into one. -/
example {ι : Type} [Fintype ι] (f g : ι → ℝ) (P : ℝ → Prop) (h : P (∑ j, f j + ∑ j, g j)) :
    P (∑ j, (f j + g j)) := by
  rw [Finset.sum_add_distrib]
  exact h

example {ι : Type} [Fintype ι] (f g : ι → ℝ) (P : ℝ → Prop) (h : P (∑ j, (f j + g j))) :
    P (∑ j, f j + ∑ j, g j) := by
  rw [← Finset.sum_add_distrib]
  exact h

/-! ### R13. `rw [Finset.sum_ite_eq']` · goal: a sum with one surviving term → that term, guarded by `k ∈ univ`
`Finset.sum_ite_eq' s a b : (∑ x ∈ s, if x = a then b x else 0) = if a ∈ s then b a else 0`. The test must
read `j = k` (bound index first); for `k = j` the lemma is `Finset.sum_ite_eq`. -/
example {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → ℝ) (k : ι) (P : ℝ → Prop)
    (h : P (if k ∈ univ then f k else 0)) : P (∑ j, if j = k then f j else 0) := by
  rw [Finset.sum_ite_eq']
  exact h

/-! ### R14. `rw [if_pos (Finset.mem_univ k)]` · goal: `if k ∈ univ then a else b` → `a`
`if_pos : c → (if c then t else e) = t`, and `Finset.mem_univ k : k ∈ univ`. -/
example {ι : Type} [Fintype ι] [DecidableEq ι] (k : ι) (a b : ℝ) (P : ℝ → Prop) (h : P a) :
    P (if k ∈ univ then a else b) := by
  rw [if_pos (Finset.mem_univ k)]
  exact h

/-! ### R15. `rw [thm k (hf k)]` · goal: rewrite with an earlier theorem at chosen arguments
`thm` is any proved equation with arguments and hypotheses: `thm k (hf k)` is its instance at `k`, with
the hypothesis `0 ≤ f k` taken from `hf : ∀ j, 0 ≤ f j`. -/
example {ι : Type} (f g : ι → ℝ) (thm : ∀ j, 0 ≤ f j → f j * g j = g j) (hf : ∀ j, 0 ≤ f j) (k : ι)
    (P : ℝ → Prop) (h : P (g k)) : P (f k * g k) := by
  rw [thm k (hf k)]
  exact h

/-! ### R16. `rw [Finset.sum_mul]` · goal: `(∑ j, f j) * c` → `∑ j, f j * c`
`Finset.sum_mul s f a : (∑ i ∈ s, f i) * a = ∑ i ∈ s, f i * a`. `←` pulls a common factor out. -/
example {ι : Type} [Fintype ι] (f : ι → ℝ) (c : ℝ) (P : ℝ → Prop) (h : P (∑ i, f i * c)) :
    P ((∑ j, f j) * c) := by
  rw [Finset.sum_mul]
  exact h

/-! ### R17. `simp only [mul_assoc]` · closes `a + ∑ j, f j * (g j * c) = a + ∑ j, f j * g j * c`
`mul_assoc : a * b * c = a * (b * c)`. `simp only` regroups both sides, under `∑` too; then they are the
same and it closes the goal. -/
example {ι : Type} [Fintype ι] (f g : ι → ℝ) (a c : ℝ) :
    a + ∑ j, f j * (g j * c) = a + ∑ j, f j * g j * c := by
  simp only [mul_assoc]

/-! ## Facts about every index -/

/-! ### R18. `have h1 : ∀ j, F j = G j := fun j => thm j (hf j)` · context gains a fact for every index -/
example {ι : Type} (f g : ι → ℝ) (thm : ∀ j, 0 ≤ f j → f j * g j = g j) (hf : ∀ j, 0 ≤ f j)
    (G : Prop) (k : (∀ j, f j * g j = g j) → G) : G := by
  have h1 : ∀ j, f j * g j = g j := fun j => thm j (hf j)
  exact k h1

/-! ### R19. `simp only [h1]` (`h1 : ∀ j, F j = G j`) · goal: every `F j` → `G j`, under `∑` too
`rw [h1]` fails here: the `j` inside `∑ j` is bound, and `rw` cannot rewrite a term that mentions it.
A proved theorem `∀ a b, …` works the same way: `simp only [thm]`. -/
example {ι : Type} [Fintype ι] (f g d : ι → ℝ) (h1 : ∀ j, f j * g j = d j) (P : ℝ → Prop)
    (h : P (∑ j, (f j - d j))) : P (∑ j, (f j - f j * g j)) := by
  simp only [h1]
  exact h

/-! ### R20. `rw [Finset.sum_sub_distrib]` · goal: `∑ j, (f j - g j)` → `∑ j, f j - ∑ j, g j` -/
example {ι : Type} [Fintype ι] (f g : ι → ℝ) (P : ℝ → Prop) (h : P (∑ j, f j - ∑ j, g j)) :
    P (∑ j, (f j - g j)) := by
  rw [Finset.sum_sub_distrib]
  exact h

/-! ### R21. `linarith` · closes a linear goal; each sum `∑ j, f j` counts as one unknown
`linarith` does not look inside `∑`, `min`, `max` or `|·|`: it treats each as a fresh number, and only
the hypotheses in the context (or in `linarith [e]`) relate them. -/
example {ι : Type} [Fintype ι] (f : ι → ℝ) (c : ℝ) (h : ∑ j, f j + c = 1) : 1 - ∑ j, f j = c := by
  linarith

/-! ## A sum that is zero, and a quantity that may be zero -/

/-! ### R22. `by_cases h : a = 0` · goal list: one goal with `h : a = 0`, one with `h : ¬a = 0` -/
example (a : ℝ) (P : Prop) (h1 : a = 0 → P) (h2 : a ≠ 0 → P) : P := by
  by_cases h : a = 0
  · exact h1 h
  · exact h2 h

/-! ### R23. `unfold posMass at h` · context: the name in `h` → its body -/
example {ι : Type} [Fintype ι] (f : ι → ℝ) (h : posMass f = 0) (G : Prop)
    (g : ∑ j, max (f j) 0 = 0 → G) : G := by
  unfold posMass at h
  exact g h

/-! ### R24. `rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ => le_max_right _ _)] at h` · context: a zero sum of terms `≥ 0` → every term is zero
`Finset.sum_eq_zero_iff_of_nonneg : (∀ i ∈ s, 0 ≤ f i) → (∑ i ∈ s, f i = 0 ↔ ∀ i ∈ s, f i = 0)`. Its
argument proves every term `≥ 0`: here `le_max_right a b : b ≤ max a b`, with `b = 0`. -/
example {ι : Type} [Fintype ι] (f : ι → ℝ) (h : ∑ j, max (f j) 0 = 0) (G : Prop)
    (g : (∀ i ∈ univ, max (f i) 0 = 0) → G) : G := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ => le_max_right _ _)] at h
  exact g h

/-! ### R25. `exact (h k (Finset.mem_univ k)).symm` · closes `0 = F k` from `h : ∀ i ∈ univ, F i = 0`
`h k (Finset.mem_univ k) : F k = 0`, and `.symm` flips an equation. -/
example {ι : Type} [Fintype ι] (f : ι → ℝ) (h : ∀ i ∈ univ, max (f i) 0 = 0) (k : ι) :
    0 = max (f k) 0 := by
  exact (h k (Finset.mem_univ k)).symm

/-! ## min, max and absolute value -/

/-! ### R26. `have e1 := max_sub_min_eq_abs' a b`, `have e2 := min_add_max a b` · context gains two equations
`max_sub_min_eq_abs' a b : max a b - min a b = |a - b|` and `min_add_max a b : min a b + max a b = a + b`.
With both, `linarith` (R21) can solve for `min a b` or `max a b`. -/
example (a b : ℝ) (G : Prop)
    (g : max a b - min a b = |a - b| → min a b + max a b = a + b → G) : G := by
  have e1 := max_sub_min_eq_abs' a b
  have e2 := min_add_max a b
  exact g e1 e2

/-! ### R27. `rw [← Finset.sum_div]` · goal: `∑ j, f j / c` → `(∑ j, f j) / c`
`Finset.sum_div s f a : (∑ i ∈ s, f i) / a = ∑ i ∈ s, f i / a`; `←` uses it right to left. -/
example {ι : Type} [Fintype ι] (f : ι → ℝ) (c : ℝ) (P : ℝ → Prop) (h : P ((∑ j, f j) / c)) :
    P (∑ j, f j / c) := by
  rw [← Finset.sum_div]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A cap of 2 instead of 1, for `0 < b`: R7, R8 -/
example (a b : ℝ) (hb : 0 < b) : b * min 2 (a / b) = min (b * 2) a := by
  rw [mul_min_of_nonneg _ _ hb.le]
  rw [mul_div_cancel₀ _ hb.ne']

/-! ### W2. Total probability with one marked index `k` and a constant payoff `d`: R11, R12, R13, R14, R16 -/
example {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → ℝ) (c d : ℝ) (k : ι) :
    ∑ j, f j * ((if j = k then c else 0) + d) = f k * c + (∑ j, f j) * d := by
  simp only [mul_add, mul_ite, mul_zero]
  rw [Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq']
  rw [if_pos (Finset.mem_univ k)]
  rw [Finset.sum_mul]

/-! ### W3. `max a b` splits off a positive part: R10, then R6 in each case, then `ring` -/
example (a b : ℝ) : max a b = b + max (a - b) 0 := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (by linarith)]
    ring
  · rw [max_eq_left h, max_eq_left (by linarith)]
    ring

/-! ### W4. A zero sum of squares has every square zero: R24 with `sq_nonneg`, then `exact` -/
example {ι : Type} [Fintype ι] (f : ι → ℝ) (h : ∑ j, f j ^ 2 = 0) (k : ι) : f k ^ 2 = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (f j))] at h
  exact h k (Finset.mem_univ k)

/-! ### W5. `max` through `|·|`: R26, then R21 -/
example (a b : ℝ) : max a b = (a + b + |a - b|) / 2 := by
  have e1 := max_sub_min_eq_abs' a b
  have e2 := min_add_max a b
  linarith

/-! ### W6. Averaging two distributions gives a distribution: R27, R12, `rw [hf, hg]`, then `norm_num` -/
example {ι : Type} [Fintype ι] (f g : ι → ℝ) (hf : ∑ j, f j = 1) (hg : ∑ j, g j = 1) :
    ∑ j, (f j + g j) / 2 = 1 := by
  rw [← Finset.sum_div]
  rw [Finset.sum_add_distrib]
  rw [hf, hg]
  norm_num

end H161Guide
