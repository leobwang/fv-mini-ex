/- Guide for H231 (Projected Gauss–Seidel solves a two-contact LCP).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became. A goal `G`
with `g : … → G` is used when a step changes the context: `g` then shows the new fact.
Part W: worked combinations on objects that are NOT the exercise's (maps on `ℝ` and on pairs of numbers).
Assumed: Lean basics.
-/
import Mathlib

open Filter Topology

namespace H231Guide

/-- `y` lies between `0` and `c`. -/
def Within (c y : ℝ) : Prop := 0 ≤ y ∧ y ≤ c

/-- A map on pairs: the second part uses the new first part. -/
noncomputable def turn (p : ℝ × ℝ) : ℝ × ℝ :=
  let u := p.2 + 1
  (u, 3 * u)

/-- A contraction of `ℝ` with constant `1/3` and fixed point `15/2`. -/
noncomputable def third (x : ℝ) : ℝ := 1 / 3 * x + 5

/-- One round adds 2. -/
noncomputable def plusTwo (x : ℝ) : ℝ := x + 2

/-! # Part R · Reference entries -/

/-! ## Opening a statement -/

/-! ### R1. `unfold D` · goal: the defined name `D` → its body -/
example (c y : ℝ) (h : 0 ≤ y ∧ y ≤ c) : Within c y := by
  unfold Within
  exact h

/-! ### R2. `constructor` on `↔` · goal list: one goal per direction -/
example (A B : Prop) (hab : A → B) (hba : B → A) : A ↔ B := by
  constructor
  · exact hab
  · exact hba

/-! ### R3. `rintro ⟨ha, hb⟩` · goal loses `A ∧ B →`; context gains the two parts -/
example (A B G : Prop) (g : A → B → G) : A ∧ B → G := by
  rintro ⟨ha, hb⟩
  exact g ha hb

/-! ## Case splits and `max` -/

/-! ### R4. `rcases mul_eq_zero.mp h with h0 | h0` · goal list: one goal per factor that can be 0 -/
example (x y : ℝ) (Q : Prop) (h : x * y = 0) (hx : x = 0 → Q) (hy : y = 0 → Q) : Q := by
  rcases mul_eq_zero.mp h with h0 | h0
  · exact hx h0
  · exact hy h0

/-! ### R5. `rcases le_total x y with hxy | hxy` · goal list: one goal for `x ≤ y`, one for `y ≤ x` -/
example (x y : ℝ) (Q : Prop) (h1 : x ≤ y → Q) (h2 : y ≤ x → Q) : Q := by
  rcases le_total x y with hxy | hxy
  · exact h1 hxy
  · exact h2 hxy

/-! ### R6. `max_eq_left`, `max_eq_right` · goal: a `max` whose larger side is known
With `at h` they change the hypothesis `h` instead. -/
example (x y : ℝ) (P : ℝ → Prop) (hyx : y ≤ x) (h : P x) : P (max x y) := by
  rw [max_eq_left hyx]
  exact h

example (x y : ℝ) (P : ℝ → Prop) (hxy : x ≤ y) (h : P y) : P (max x y) := by
  rw [max_eq_right hxy]
  exact h

/-! ## Quotients -/

/-! ### R7. `div_nonneg`, `div_nonpos_of_nonpos_of_nonneg` · context: the sign of a quotient
With the type written after `h :`, `(by linarith)` can stand for `hx`. Without it, `linarith` does not know `x`. -/
example (x m : ℝ) (G : Prop) (hx : 0 ≤ x) (hm : 0 < m) (g : 0 ≤ x / m → G) : G := by
  have h : 0 ≤ x / m := div_nonneg hx hm.le
  exact g h

example (x m : ℝ) (G : Prop) (hx : x ≤ 0) (hm : 0 < m) (g : x / m ≤ 0 → G) : G := by
  have h : x / m ≤ 0 := div_nonpos_of_nonpos_of_nonneg hx hm.le
  exact g h

/-! ### R8. `eq_div_iff` · goal: `x = y / m` → `x * m = y`
`hm.ne'` turns `hm : 0 < m` into `m ≠ 0`. -/
example (x y m : ℝ) (hm : 0 < m) (h : x * m = y) : x = y / m := by
  rw [eq_div_iff hm.ne']
  exact h

/-! ### R9. `field_simp` · goal: clears denominators that are known to be nonzero; `ring` finishes -/
example (x y m : ℝ) (hm : 0 < m) : m * (x / m) + y = y + x := by
  field_simp
  ring

/-! ### R10. `linarith` · closes a linear `≤`, `<` or `=` that follows from the context -/
example (x y : ℝ) (h1 : x + y = 0) (h2 : 0 ≤ y) : x ≤ 0 := by
  linarith

/-! ## Maps on pairs -/

/-! ### R11. `have e : s = t := by ring`, then `rw [e]` · goal: regroup a sum -/
example (x y z : ℝ) (P : ℝ → Prop) (h : P (x + (z + y))) : P (x + y + z) := by
  have e : x + y + z = x + (z + y) := by ring
  rw [e]
  exact h

/-! ### R12. `rw [lem hm]` with `lem hm : A ↔ B` · goal: replaces the proposition `A` by `B` -/
example (A B : ℝ → Prop) (C : Prop) (lem : ∀ {m : ℝ}, 0 < m → (A m ↔ B m)) (m : ℝ) (hm : 0 < m)
    (h : B m ∧ C) : A m ∧ C := by
  rw [lem hm]
  exact h

/-! ### R13. `simp only [f, Prod.ext_iff]` · goal: an equation of pairs → one equation per part -/
example (p : ℝ × ℝ) (h : p.2 + 1 = p.1 ∧ 3 * (p.2 + 1) = p.2) : turn p = p := by
  simp only [turn, Prod.ext_iff]
  exact h

/-! ### R14. `Prod.ext h1 h2` · closes an equation of pairs from one equation per part -/
example (p q : ℝ × ℝ) (h1 : p.1 = q.1) (h2 : p.2 = q.2) : p = q := by
  exact Prod.ext h1 h2

/-! ## Distances -/

/-! ### R15. `max_comm c` · goal: `max c x` → `max x c` -/
example (x c : ℝ) (P : ℝ → Prop) (h : P (max x c)) : P (max c x) := by
  rw [max_comm c]
  exact h

/-! ### R16. `abs_max_sub_max_le_abs` · goal: two `max` with the same second side → their first sides -/
example (x y c r : ℝ) (h : |x - y| ≤ r) : |max x c - max y c| ≤ r := by
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  exact h

/-! ### R17. `abs_mul`, `abs_neg`, `abs_div`, `abs_of_pos` · goal: the absolute value of a product -/
example (c m x : ℝ) (hm : 0 < m) (P : ℝ → Prop) (h : P (|c| / m * |x|)) : P |-(c / m) * x| := by
  rw [abs_mul]
  rw [abs_neg]
  rw [abs_div]
  rw [abs_of_pos hm]
  exact h

/-! ### R18. `calc` · goal → one goal per link -/
example (a b c d : ℝ) (h1 : a ≤ b) (h2 : b ≤ c) (h3 : c = d) : a ≤ d := by
  calc a ≤ b := ?_
    _ ≤ c := ?_
    _ = d := ?_
  exacts [h1, h2, h3]

/-! ### R19. `refine mul_le_mul_of_nonneg_left ?_ hc` · goal: cancel the common left factor -/
example (a b c : ℝ) (hc : 0 ≤ c) (h : a ≤ b) : c * a ≤ c * b := by
  refine mul_le_mul_of_nonneg_left ?_ hc
  exact h

/-! ### R20. `sq_abs` · `|x| ^ 2 = x ^ 2`; used right to left: `rw [← sq_abs x]` -/
example (x : ℝ) (P : ℝ → Prop) (h : P (|x| ^ 2)) : P (x ^ 2) := by
  rw [← sq_abs x]
  exact h

/-! ### R21. `positivity` · closes `0 ≤ e` or `0 < e` when the signs of the parts show it -/
example (x m n : ℝ) (hm : 0 < m) (hn : 0 < n) : 0 ≤ x ^ 2 / (m * n) := by
  positivity

/-! ## Contractions -/

/-! ### R22. `constructor` on `ContractingWith K f` · goal list: `K < 1`, and `f` is `K`-Lipschitz -/
example (K : NNReal) (f : ℝ → ℝ) (h1 : K < 1) (h2 : LipschitzWith K f) : ContractingWith K f := by
  constructor
  · exact h1
  · exact h2

/-! ### R23. `Real.toNNReal_lt_one`, `div_lt_one` · goal: a bound on a packed quotient → plain numbers -/
example (x m : ℝ) (hm : 0 < m) (h : x < m) : Real.toNNReal (x / m) < 1 := by
  rw [Real.toNNReal_lt_one]
  rw [div_lt_one hm]
  exact h

/-! ### R24. `LipschitzWith.of_dist_le_mul` · goal: Lipschitz → one inequality for two points -/
example (K : NNReal) (f : ℝ → ℝ) (h : ∀ x y, dist (f x) (f y) ≤ K * dist x y) :
    LipschitzWith K f := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  exact h x y

/-! ### R25. `Real.coe_toNNReal`, `Real.dist_eq` · goal: remove the cast; distance → absolute value -/
example (c x y : ℝ) (hc : 0 ≤ c) (P : ℝ → Prop) (h : P (c * |x - y|)) :
    P (↑(Real.toNNReal c) * dist x y) := by
  rw [Real.coe_toNNReal _ hc]
  rw [Real.dist_eq]
  exact h

/-! ### R26. Banach's fixed point theorem · context: a fixed point that every iteration tends to -/
example (K : NNReal) (f : ℝ → ℝ) (hf : ContractingWith K f) (G : Prop)
    (g : ∀ x, f x = x → (∀ x0, Tendsto (fun k => f^[k] x0) atTop (𝓝 x)) → G) : G := by
  obtain ⟨x, hx, hlim⟩ : ∃ x, f x = x ∧ ∀ x0, Tendsto (fun k => f^[k] x0) atTop (𝓝 x) :=
    ⟨hf.fixedPoint, hf.fixedPoint_isFixedPt, hf.tendsto_iterate_fixedPoint⟩
  exact g x hx hlim

/-! ## Iteration -/

/-! ### R27. `induction k with` · goal list: the claim for `0`, and for `k + 1` with `ih` for `k`
`?_` leaves a case as a goal for later. You can also write its proof in place of `?_`. -/
example (P : ℕ → Prop) (h0 : P 0) (hs : ∀ k, P k → P (k + 1)) (k : ℕ) : P k := by
  induction k with | zero => ?_ | succ k ih => ?_
  · exact h0
  · exact hs k ih

/-! ### R28. `Function.iterate_succ_apply'` · goal: `f^[k + 1] x` → `f (f^[k] x)` -/
example (f : ℝ → ℝ) (k : ℕ) (x : ℝ) (P : ℝ → Prop) (h : P (f (f^[k] x))) : P (f^[k + 1] x) := by
  rw [Function.iterate_succ_apply']
  exact h

/-! ## Limits -/

/-! ### R29. `pos_of_mul_pos_right` · context: the sign of the second factor of a positive product -/
example (x y : ℝ) (G : Prop) (hxy : 0 < x * y) (hx : 0 < x) (g : 0 < y → G) : G := by
  have h := pos_of_mul_pos_right hxy hx.le
  exact g h

/-! ### R30. `fun_prop` · closes `Continuous f` for an `f` built from continuous pieces -/
example (c : ℝ) : Continuous fun x : ℝ => max (c * x) (x / 2) := by
  fun_prop

/-! ### R31. `(hc.tendsto y).comp hu` · closes the limit of a continuous function of a sequence
The second goal has this form only by definition (`turn` is defined above); `exact` accepts it as it is. -/
example (f : ℝ → ℝ) (u : ℕ → ℝ) (y : ℝ) (hc : Continuous f) (hu : Tendsto u atTop (𝓝 y)) :
    Tendsto (fun k => f (u k)) atTop (𝓝 (f y)) := by
  exact (hc.tendsto y).comp hu

example (p : ℕ → ℝ × ℝ) (y : ℝ) (hc : Continuous fun x : ℝ => x + 1)
    (hu : Tendsto (fun k => (p k).2) atTop (𝓝 y)) :
    Tendsto (fun k => (turn (p k)).1) atTop (𝓝 (y + 1)) := by
  exact (hc.tendsto y).comp hu

/-! ### R32. `tendsto_add_atTop_iff_nat` · goal: the limit of `u k` ↔ the limit of `u (k + 1)`
`rw [← …]` shifts the goal. As a term, `(tendsto_add_atTop_iff_nat 1).mpr hu` shifts a known limit. -/
example (u : ℕ → ℝ × ℝ) (z : ℝ × ℝ) (h : Tendsto (fun n => u (n + 1)) atTop (𝓝 z)) :
    Tendsto (fun k => u k) atTop (𝓝 z) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  exact h

example (u : ℕ → ℝ) (y : ℝ) (hu : Tendsto u atTop (𝓝 y)) :
    Tendsto (fun n => u (n + 1)) atTop (𝓝 y) := by
  exact (tendsto_add_atTop_iff_nat 1).mpr hu

/-! ### R33. `h1.prodMk_nhds h2` · closes the limit of a sequence of pairs from the limits of its parts -/
example (u : ℕ → ℝ × ℝ) (x y : ℝ) (h1 : Tendsto (fun k => (u k).1) atTop (𝓝 x))
    (h2 : Tendsto (fun k => (u k).2) atTop (𝓝 y)) : Tendsto (fun k => u k) atTop (𝓝 (x, y)) := by
  exact h1.prodMk_nhds h2

/-! # Part W · Worked combinations -/

/-! ### W1. A product that is 0, where one factor gives a quotient (R4, R8, R10)
The first case contradicts `1 ≤ x`; in the second, `eq_div_iff` clears the denominator. -/
example (x m : ℝ) (hm : 0 < m) (hx : 1 ≤ x) (h : x * (m * x - 4) = 0) : x = 4 / m := by
  rcases mul_eq_zero.mp h with h0 | h0
  · linarith
  rw [eq_div_iff hm.ne']
  linarith

/-! ### W2. A contraction with a packed constant (R22 → R25, R11, R17)
The constant `1 / 3` is a real number, and `Real.toNNReal` packs it as an `NNReal`. -/
example : ContractingWith (Real.toNNReal (1 / 3)) third := by
  constructor
  · rw [Real.toNNReal_lt_one]
    norm_num
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.coe_toNNReal _ (by norm_num), Real.dist_eq, Real.dist_eq]
  have e : third x - third y = 1 / 3 * (x - y) := by
    unfold third
    ring
  rw [e, abs_mul, abs_of_pos (by norm_num)]

/-! ### W3. An induction on the number of rounds (R27, R28)
`rw [Function.iterate_succ_apply']` exposes the last round, and `ih` describes the `k` rounds before it. -/
example (x : ℝ) (k : ℕ) : plusTwo^[k] x = x + 2 * k := by
  induction k with | zero => ?_ | succ k ih => ?_
  · simp
  rw [Function.iterate_succ_apply']
  rw [ih]
  unfold plusTwo
  push_cast
  ring

/-! ### W4. A limit that is only visible after one step (R31, R32)
`u 0` is unknown, but every later `u (k + 1)` is a continuous function of `v k`. -/
example (u v : ℕ → ℝ) (y : ℝ) (hv : Tendsto v atTop (𝓝 y)) (hu : ∀ k, u (k + 1) = v k ^ 2) :
    Tendsto u atTop (𝓝 (y ^ 2)) := by
  have hc : Continuous fun x : ℝ => x ^ 2 := by fun_prop
  rw [← tendsto_add_atTop_iff_nat 1]
  simp only [hu]
  exact (hc.tendsto y).comp hv

end H231Guide
