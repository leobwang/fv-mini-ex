/- Guide for H157 (Interval bounds for a deep ReLU network: sound, monotone, tight per layer).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (no offset, a scalar recurrence
`max (y + c) 0` instead of a layer, an interval widened by `|c|` instead of a box pushed through a
layer, a sign vector `±1` instead of a box corner).
Assumed: Lean basics (E001–E033), list induction (E015), `induction … generalizing` (E085),
`obtain` (E005), `linarith` (E035), `dsimp only` (E052), and M269 (one IBP layer).
-/
import Mathlib

open Finset Matrix

namespace H157Guide

/-! # Part R · Reference entries -/

/-! ## Opening a layer: coordinates of `M *ᵥ v + d` as sums -/

/-- `shiftBy M v d` is an affine map: a matrix-vector product plus an offset. -/
def shiftBy {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) (v : Fin q → ℝ) (d : Fin p → ℝ) : Fin p → ℝ :=
  M *ᵥ v + d

/-! ### R1. `unfold D` · goal: the name `D` → its body
A body that is a vector (no `fun k`) stays a vector applied to `k`: `(M *ᵥ v + d) k`. -/
example {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) (v : Fin q → ℝ) (d : Fin p → ℝ) (k : Fin p)
    (P : ℝ → Prop) (h : P ((M *ᵥ v + d) k)) : P (shiftBy M v d k) := by
  unfold shiftBy
  exact h

/-! ### R2. `rw [Pi.add_apply]` · goal: `(f + g) k` → `f k + g k`
`Pi.add_apply : (f + g) i = f i + g i`. Each `rw` rewrites one pattern, so two different sums of
vectors need two. -/
example {ι : Type} (f g : ι → ℝ) (k : ι) (P : ℝ → Prop) (h : P (f k + g k)) : P ((f + g) k) := by
  rw [Pi.add_apply]
  exact h

/-! ### R3. `simp only [Matrix.mulVec, dotProduct]` · goal: `(M *ᵥ v) k` → `∑ t, M k t * v t` -/
example {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) (v : Fin q → ℝ) (k : Fin p) (P : ℝ → Prop)
    (h : P (∑ t, M k t * v t)) : P ((M *ᵥ v) k) := by
  simp only [Matrix.mulVec, dotProduct]
  exact h

/-! ### R4. `simp only [mul_sub]` · goal: `a * (b - c)` → `a * b - a * c`, under `∑` too -/
example {q : ℕ} (a v w : Fin q → ℝ) (P : ℝ → Prop) (h : P (∑ t, (a t * v t - a t * w t))) :
    P (∑ t, a t * (v t - w t)) := by
  simp only [mul_sub]
  exact h

/-! ### R5. `simp only [Finset.sum_sub_distrib]` · goal: `∑ t, (f t - g t)` → `∑ t, f t - ∑ t, g t` -/
example {q : ℕ} (f g : Fin q → ℝ) (P : ℝ → Prop) (h : P (∑ t, f t - ∑ t, g t)) :
    P (∑ t, (f t - g t)) := by
  simp only [Finset.sum_sub_distrib]
  exact h

/-! ## The triangle inequality for a weighted sum -/

/-! ### R6. `have h : |∑ t, f t| ≤ ∑ t, |f t| := Finset.abs_sum_le_sum_abs _ _` · context gains it -/
example {q : ℕ} (f : Fin q → ℝ) (G : Prop) (g : |∑ t, f t| ≤ ∑ t, |f t| → G) : G := by
  have h : |∑ t, f t| ≤ ∑ t, |f t| := Finset.abs_sum_le_sum_abs _ _
  exact g h

/-! ### R7. `rw [abs_mul]` · goal: `|a * b|` → `|a| * |b|` -/
example (a b : ℝ) (P : ℝ → Prop) (h : P (|a| * |b|)) : P |a * b| := by
  rw [abs_mul]
  exact h

/-! ### R8. `exact mul_le_mul_of_nonneg_left h (abs_nonneg a)` · closes `|a| * b ≤ |a| * c` -/
example (a b c : ℝ) (h : b ≤ c) : |a| * b ≤ |a| * c := by
  exact mul_le_mul_of_nonneg_left h (abs_nonneg a)

/-! ### R9. `have h := Finset.sum_le_sum (fun t (_ : t ∈ univ) => hle t)` · context gains the
termwise bound, summed -/
example {q : ℕ} (f g : Fin q → ℝ) (hle : ∀ t, f t ≤ g t) (G : Prop) (k : ∑ t, f t ≤ ∑ t, g t → G) :
    G := by
  have h := Finset.sum_le_sum (fun t (_ : t ∈ univ) => hle t)
  exact k h

/-! ### R10. `simp only [Matrix.map_apply]` · goal: `M.map abs k t` → `|M k t|` -/
example {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) (k : Fin p) (t : Fin q) (P : ℝ → Prop)
    (h : P |M k t|) : P (M.map abs k t) := by
  simp only [Matrix.map_apply]
  exact h

/-! ### R11. `linarith` · closes a linear (in)equality that follows from the hypotheses
Anything that is not `+`, `-` or a number times a term (`|…|`, `∑ …`, `outRad …`) is one unknown.
It uses both halves of a hypothesis `A ∧ B` by itself. -/
example (a b c : ℝ) (h : a ≤ b ∧ b ≤ c / 2) : 2 * a ≤ c := by
  linarith

/-! ## One layer -/

/-- `AllPos v`: a predicate defined as a `∀`, like the exercise's box predicate. -/
def AllPos {q : ℕ} (v : Fin q → ℝ) : Prop := ∀ k, 0 < v k

/-! ### R12. `intro k` · goal: a predicate whose body is `∀ k, …` → context gains `k`
`intro` looks through the definition by itself; no `unfold` first. -/
example {q : ℕ} (v : Fin q → ℝ) (h : ∀ k, 0 < v k) : AllPos v := by
  intro k
  exact h k

/-- The same in a hypothesis: `h : AllPos v` applies to `k` directly, as `hx j` does for the box. -/
example {q : ℕ} (v : Fin q → ℝ) (h : AllPos v) (k : Fin q) : 0 < v k := by
  exact h k

/-! ### R13. `obtain ⟨h1, h2⟩ := h` · context: `h : A ∧ B` → `h1 : A`, `h2 : B`
`h` may be `hx j` for `hx : ∀ j, A j ∧ B j`, even when that `∀` is hidden inside a definition. -/
example (A B G : Prop) (h : A ∧ B) (g : A → B → G) : G := by
  obtain ⟨h1, h2⟩ := h
  exact g h1 h2

/-! ### R14. `rw [abs_le]` · goal `|a| ≤ b` → `-b ≤ a ∧ a ≤ b`; with `at h`, the same in `h` -/
example (a b : ℝ) (h : -b ≤ a ∧ a ≤ b) : |a| ≤ b := by
  rw [abs_le]
  exact h

example (a b : ℝ) (h : |a| ≤ b) (g : -b ≤ a ∧ a ≤ b → False) : False := by
  rw [abs_le] at h
  exact g h

/-- `twice a` is `a + a`, under a name. -/
def twice (a : ℝ) : ℝ := a + a

/-! ### R15. `have h : T := e` where `e`'s type is `T` with definitions unfolded · context gains `h : T`
Lean accepts `e` when its type and `T` agree after unfolding definitions. Use it to state a lemma's
result with the names your goal uses (`linarith` does not unfold them). -/
example (a : ℝ) (p : 0 ≤ a + a) (G : Prop) (g : 0 ≤ twice a → G) : G := by
  have h : 0 ≤ twice a := p
  exact g h

/-! ### R16. `exact max_le_max h le_rfl` · closes `max a e ≤ max c e` from `h : a ≤ c`
`max_le_max : a ≤ c → b ≤ d → max a b ≤ max c d`; `le_rfl : e ≤ e`. -/
example (a c e : ℝ) (h : a ≤ c) : max a e ≤ max c e := by
  exact max_le_max h le_rfl

/-- `capPair p q` pushes both numbers through `max · 1`, under a name. -/
def capPair (p q : ℝ) : ℝ × ℝ := (max p 1, max q 1)

/-- No `unfold`: `exact` reads `(capPair p q).1` as `max p 1` and `(fun t => max t 1) s` as
`max s 1` by itself. -/
example (p q s : ℝ) (h : p ≤ s) : (capPair p q).1 ≤ (fun t => max t 1) s := by
  exact max_le_max h le_rfl

/-! ## Through the whole list of layers -/

/-- `drive cs y` runs the recurrence `y ↦ max (y + c) 0` over the list `cs`, first element first. -/
noncomputable def drive (cs : List ℝ) (y : ℝ) : ℝ := cs.foldl (fun y c => max (y + c) 0) y

/-! ### R17. `induction cs generalizing y with | nil => ?_ | cons c cs ih => ?_` · goal list and context
Two goals: the empty list and `c :: cs`. `generalizing y` makes `ih` hold for every start value,
which the `cons` case needs: there the rest of the list starts from the value after one step. -/
example (cs : List ℝ) (y : ℝ) (hy : 0 ≤ y) (hn : ∀ y : ℝ, 0 ≤ y → 0 ≤ drive [] y)
    (hc : ∀ (c : ℝ) (cs : List ℝ), (∀ y : ℝ, 0 ≤ y → 0 ≤ drive cs y) →
      ∀ y : ℝ, 0 ≤ y → 0 ≤ drive (c :: cs) y) : 0 ≤ drive cs y := by
  induction cs generalizing y with | nil => ?_ | cons c cs ih => ?_
  · exact hn y hy
  · exact hc c cs ih y hy

/-! ### R18. `exact` computes `foldl` · `drive [] y` is `y`; `drive (c :: cs) y` is `drive cs (one step of y)`
`List.foldl f y [] = y` and `List.foldl f y (c :: cs) = List.foldl f (f y c) cs` hold by definition,
so `exact` accepts a proof about the computed form without any `unfold` or `rw`. -/
example (y : ℝ) (P : ℝ → Prop) (h : P y) : P (drive [] y) := by
  exact h

example (c y : ℝ) (cs : List ℝ) (P : ℝ → Prop) (h : P (drive cs (max (y + c) 0))) :
    P (drive (c :: cs) y) := by
  exact h

/-! ## Moving the box: differences of vectors -/

/-! ### R19. `rw [Pi.sub_apply]` · goal: `(f - g) k` → `f k - g k` -/
example {ι : Type} (f g : ι → ℝ) (k : ι) (P : ℝ → Prop) (h : P (f k - g k)) : P ((f - g) k) := by
  rw [Pi.sub_apply]
  exact h

/-! ### R20. `rw [Matrix.mulVec_sub] at h` · `h`: `M *ᵥ (v - w)` → `M *ᵥ v - M *ᵥ w`
`Matrix.mulVec_sub : A *ᵥ (x - y) = A *ᵥ x - A *ᵥ y`. -/
example {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) (v w : Fin q → ℝ) (k : Fin p) (s : ℝ)
    (h : s ≤ (M *ᵥ (v - w)) k) (g : s ≤ (M *ᵥ v - M *ᵥ w) k → False) : False := by
  rw [Matrix.mulVec_sub] at h
  exact g h

/-! ## A corner of the box that attains the bound -/

/-! ### R21. `split_ifs with hc` · goal with `if c then a else b` → two goals, with `hc : c` and `hc : ¬c` -/
example (c : Prop) [Decidable c] (a b : ℝ) (P : ℝ → Prop) (ha : c → P a) (hb : ¬c → P b) :
    P (if c then a else b) := by
  split_ifs with hc
  · exact ha hc
  · exact hb hc

/-! ### R22. `rw [abs_of_nonneg h]` · goal: `|a|` → `a`, given `h : 0 ≤ a` -/
example (a : ℝ) (h : 0 ≤ a) (P : ℝ → Prop) (k : P a) : P |a| := by
  rw [abs_of_nonneg h]
  exact k

/-! ### R23. `rw [abs_of_neg (not_le.mp h)]` · goal: `|a|` → `-a`, given `h : ¬0 ≤ a`
`abs_of_neg : a < 0 → |a| = -a`, and `not_le.mp : ¬a ≤ b → b < a` turns `¬0 ≤ a` into `a < 0`. -/
example (a : ℝ) (h : ¬0 ≤ a) (P : ℝ → Prop) (k : P (-a)) : P |a| := by
  rw [abs_of_neg (not_le.mp h)]
  exact k

/-! ### R24. `refine ⟨fun k => e k, ?_⟩` · goal `∃ v, Q v` → `Q (fun k => e k)`
With a function as witness, each `v k` in `Q` shows up as `(fun k => e k) k`. -/
example {q : ℕ} (e : Fin q → ℝ) (Q : (Fin q → ℝ) → Prop) (h : Q (fun k => e k)) :
    ∃ v : Fin q → ℝ, Q v := by
  refine ⟨fun k => e k, ?_⟩
  exact h

/-! ### R25. `dsimp only` · goal: `(fun k => e k) t` → `e t` -/
example {q : ℕ} (e : Fin q → ℝ) (t : Fin q) (P : ℝ → Prop) (h : P (e t)) :
    P ((fun k => e k) t) := by
  dsimp only
  exact h

/-! ### R26. `exact Finset.sum_congr rfl (fun t _ => h t)` · closes `∑ t, f t = ∑ t, g t` termwise
`Finset.sum_congr : s₁ = s₂ → (∀ x ∈ s₂, f x = g x) → s₁.sum f = s₂.sum g`. -/
example {q : ℕ} (f g : Fin q → ℝ) (h : ∀ t, f t = g t) : ∑ t, f t = ∑ t, g t := by
  exact Finset.sum_congr rfl (fun t _ => h t)

/-- `img M v` is `M *ᵥ v` under a name. -/
noncomputable def img {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) (v : Fin q → ℝ) : Fin p → ℝ :=
  M *ᵥ v

/-- The right side may be a name whose body is such a sum: `exact` unfolds `img`, `*ᵥ` and the dot
product by itself to find `∑ t, M k t * v t`. -/
example {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) (v f : Fin q → ℝ) (k : Fin p)
    (h : ∀ t, f t = M k t * v t) : ∑ t, f t = img M v k := by
  exact Finset.sum_congr rfl (fun t _ => h t)

/-! ### R27. `rw [← Finset.sum_neg_distrib]` · goal: `∑ t, -f t` → `-∑ t, f t`; right to left,
`-∑ t, f t` → `∑ t, -f t`
`Finset.sum_neg_distrib : ∑ i ∈ s, -f i = -∑ i ∈ s, f i`. -/
example {q : ℕ} (f : Fin q → ℝ) (P : ℝ → Prop) (h : P (∑ t, -f t)) : P (-∑ t, f t) := by
  rw [← Finset.sum_neg_distrib]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Without an offset, the difference of two products is one sum: R3 → R4 → R5 -/
example {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) (v w : Fin q → ℝ) (k : Fin p) :
    (M *ᵥ v) k - (M *ᵥ w) k = ∑ t, M k t * (v t - w t) := by
  simp only [Matrix.mulVec, dotProduct]
  simp only [mul_sub]
  simp only [Finset.sum_sub_distrib]

/-! ### W2. A fact kept by every step survives the whole list: R17, then R18 in both cases -/
example (cs : List ℝ) (y : ℝ) (hy : 0 ≤ y) : 0 ≤ drive cs y := by
  induction cs generalizing y with | nil => ?_ | cons c cs ih => ?_
  · exact hy
  · exact ih (max (y + c) 0) (le_max_right _ _)

/-- `widen cs p` widens the interval `p = (lower, upper)` by `|c|` on each side, for each `c`. -/
noncomputable def widen (cs : List ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  cs.foldl (fun p c => (p.1 - |c|, p.2 + |c|)) p

/-! ### W3. A pair carried through the list: generalize both ends, give `ih` the new pair -/
example (cs : List ℝ) (a b : ℝ) (h : a ≤ b) : (widen cs (a, b)).1 ≤ (widen cs (a, b)).2 := by
  induction cs generalizing a b with | nil => ?_ | cons c cs ih => ?_
  · exact h
  · have hc : a - |c| ≤ b + |c| := by
      have := abs_nonneg c
      linarith
    exact ih (a - |c|) (b + |c|) hc

/-! ### W4. A bound on `M *ᵥ (v - w)` restated with names: R20, R19, then R15 -/
example {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) (v w : Fin q → ℝ) (k : Fin p) (s : ℝ)
    (h : s ≤ (M *ᵥ (v - w)) k) : s ≤ img M v k - img M w k := by
  rw [Matrix.mulVec_sub] at h
  rw [Pi.sub_apply] at h
  have h' : s ≤ img M v k - img M w k := h
  exact h'

/-! ### W5. A sign attains `|a|`: R21, then R22 / R23 and `ring` -/
example (a : ℝ) : a * (if 0 ≤ a then 1 else -1) = |a| := by
  split_ifs with ha
  · rw [abs_of_nonneg ha]
    ring
  · rw [abs_of_neg (not_le.mp ha)]
    ring

/-! ### W6. Termwise into the sum: R26 (and R27 for the negated sum) -/
example {q : ℕ} (a : Fin q → ℝ) (h : ∀ t, a t * (if 0 ≤ a t then -1 else 1) = -|a t|) :
    ∑ t, a t * (if 0 ≤ a t then -1 else 1) = -∑ t, |a t| := by
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun t _ => h t)

/-! ### W7. A function witness, coordinate by coordinate: R24, `intro`, R25, R21 -/
example {q : ℕ} (a : Fin q → ℝ) :
    ∃ v : Fin q → ℝ, ∀ k, -1 ≤ v k ∧ v k ≤ 1 := by
  refine ⟨fun k => if 0 ≤ a k then 1 else -1, ?_⟩
  intro k
  dsimp only
  split_ifs
  · norm_num
  · norm_num

end H157Guide
