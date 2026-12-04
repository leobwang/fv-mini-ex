/- Guide for M269 (Interval bound propagation through one ReLU layer is sound).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (no bias, the lower end of a box
instead of its centre, a bound of 2 instead of a radius, `max s 1` instead of relu, a witness at the
left end of an interval).
Assumed: Lean basics (E001–E033), `obtain` (E005), `linarith` (E035),
E152 (relu, `*ᵥ`) and M263 (`Finset.sum_le_sum`).
-/
import Mathlib

open Finset Matrix

namespace M269Guide

/-! # Part R · Reference entries -/

/-! ## The error identity: coordinates of `M *ᵥ v + d` as sums -/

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
`Pi.add_apply : (f + g) i = f i + g i`. Each `rw` rewrites one pattern `(f + g) k` (with `f`, `g`
fixed at the first match), so two different sums of vectors need two. -/
example {ι : Type} (f g : ι → ℝ) (k : ι) (P : ℝ → Prop) (h : P (f k + g k)) : P ((f + g) k) := by
  rw [Pi.add_apply]
  exact h

/-! ### R3. `simp only [Matrix.mulVec, dotProduct]` · goal: `(M *ᵥ v) k` → `∑ t, M k t * v t`
`Matrix.mulVec M v k` is `(fun t => M k t) ⬝ᵥ v`, and `dotProduct v w = ∑ i, v i * w i`. Lean renames
the bound variable (here to `x`). -/
example {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) (v : Fin q → ℝ) (k : Fin p) (P : ℝ → Prop)
    (h : P (∑ t, M k t * v t)) : P ((M *ᵥ v) k) := by
  simp only [Matrix.mulVec, dotProduct]
  exact h

/-! ### R4. `simp only [mul_sub]` · goal: `a * (b - c)` → `a * b - a * c`, under `∑` too
`mul_sub a b c : a * (b - c) = a * b - a * c`. `rw` cannot reach under the binder `∑ t`. -/
example {q : ℕ} (a v w : Fin q → ℝ) (P : ℝ → Prop) (h : P (∑ t, (a t * v t - a t * w t))) :
    P (∑ t, a t * (v t - w t)) := by
  simp only [mul_sub]
  exact h

/-! ### R5. `simp only [Finset.sum_sub_distrib]` · goal: `∑ t, (f t - g t)` → `∑ t, f t - ∑ t, g t`
`Finset.sum_sub_distrib : ∑ x ∈ s, (f x - g x) = ∑ x ∈ s, f x - ∑ x ∈ s, g x`. -/
example {q : ℕ} (f g : Fin q → ℝ) (P : ℝ → Prop) (h : P (∑ t, f t - ∑ t, g t)) :
    P (∑ t, (f t - g t)) := by
  simp only [Finset.sum_sub_distrib]
  exact h

/-! ## The bound: absolute values and sums -/

/-! ### R6. `have h : |∑ t, f t| ≤ ∑ t, |f t| := Finset.abs_sum_le_sum_abs f univ` · context gains it
`Finset.abs_sum_le_sum_abs f s : |∑ i ∈ s, f i| ≤ ∑ i ∈ s, |f i|` (the triangle inequality for a
finite sum). Writing the type out lets you name the terms the way your goal does; `_ _` then works
for `f univ`. -/
example {q : ℕ} (f : Fin q → ℝ) (G : Prop) (g : |∑ t, f t| ≤ ∑ t, |f t| → G) : G := by
  have h : |∑ t, f t| ≤ ∑ t, |f t| := Finset.abs_sum_le_sum_abs f univ
  exact g h

/-! ### R7. `rw [abs_mul]` · goal: `|a * b|` → `|a| * |b|` -/
example (a b : ℝ) (P : ℝ → Prop) (h : P (|a| * |b|)) : P |a * b| := by
  rw [abs_mul]
  exact h

/-! ### R8. `obtain ⟨h1, h2⟩ := h` · context: `h : A ∧ B` → `h1 : A`, `h2 : B`
`h` may be any proof of a conjunction: `hx j` for `hx : ∀ j, A j ∧ B j`, or a theorem applied to
its arguments. -/
example (A B G : Prop) (h : A ∧ B) (g : A → B → G) : G := by
  obtain ⟨h1, h2⟩ := h
  exact g h1 h2

/-! ### R9. `rw [abs_le]` · goal `|a| ≤ b` → `-b ≤ a ∧ a ≤ b`; with `at h`, the same in `h`
`abs_le : |a| ≤ b ↔ -b ≤ a ∧ a ≤ b`. -/
example (a b : ℝ) (h : -b ≤ a ∧ a ≤ b) : |a| ≤ b := by
  rw [abs_le]
  exact h

example (a b : ℝ) (h : |a| ≤ b) (g : -b ≤ a ∧ a ≤ b → False) : False := by
  rw [abs_le] at h
  exact g h

/-! ### R10. `linarith` · closes a linear (in)equality that follows from the hypotheses
Numerals such as `/ 2` are fine; anything else that is not `+`, `-` or a number times a term (`|…|`,
`∑ …`, `max …`) is one unknown. It uses both halves of a hypothesis `A ∧ B` by itself. -/
example (a b c : ℝ) (h : a ≤ b ∧ b ≤ c / 2) : 2 * a ≤ c := by
  linarith

/-! ### R11. `exact mul_le_mul_of_nonneg_left h (abs_nonneg a)` · closes `|a| * b ≤ |a| * c`
`mul_le_mul_of_nonneg_left : b ≤ c → 0 ≤ a → a * b ≤ a * c`; `abs_nonneg a : 0 ≤ |a|`. -/
example (a b c : ℝ) (h : b ≤ c) : |a| * b ≤ |a| * c := by
  exact mul_le_mul_of_nonneg_left h (abs_nonneg a)

/-! ### R12. `have h := Finset.sum_le_sum (fun t (_ : t ∈ univ) => hle t)` · context gains the
termwise bound, summed
`Finset.sum_le_sum : (∀ i ∈ s, f i ≤ g i) → s.sum f ≤ s.sum g`. The binder `(_ : t ∈ univ)` tells
Lean which finset to sum over. -/
example {q : ℕ} (f g : Fin q → ℝ) (hle : ∀ t, f t ≤ g t) (G : Prop) (k : ∑ t, f t ≤ ∑ t, g t → G) :
    G := by
  have h := Finset.sum_le_sum (fun t (_ : t ∈ univ) => hle t)
  exact k h

/-! ### R13. `simp only [Matrix.map_apply]` · goal: `M.map abs k t` → `|M k t|`
`Matrix.map_apply : M.map f i j = f (M i j)`: `M.map f` applies `f` to every entry. -/
example {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) (k : Fin p) (t : Fin q) (P : ℝ → Prop)
    (h : P |M k t|) : P (M.map abs k t) := by
  simp only [Matrix.map_apply]
  exact h

/-! ## Through the activation -/

/-! ### R14. `exact max_le_max h le_rfl` · closes `max a e ≤ max c e` from `h : a ≤ c`
`max_le_max : a ≤ c → b ≤ d → max a b ≤ max c d`; `le_rfl : e ≤ e` for the equal second
arguments. -/
example (a c e : ℝ) (h : a ≤ c) : max a e ≤ max c e := by
  exact max_le_max h le_rfl

/-! ## A witness in the box -/

/-! ### R15. `linarith [h k]` · closes the goal, using the instance `h k` of `h : ∀ k, …` as well
`linarith` only reads hypotheses that are (in)equalities; a `∀` must be instantiated, here in the
brackets. -/
example {q : ℕ} (lo hi : Fin q → ℝ) (h : ∀ k, lo k ≤ hi k) (k : Fin q) :
    lo k ≤ (lo k + 3 * hi k) / 4 := by
  linarith [h k]

/-! ### R16. `exact le_trans h1 h2` · closes `a ≤ c` from `h1 : a ≤ b` and `h2 : b ≤ c` -/
example (a b c : ℝ) (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  exact le_trans h1 h2

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Without an offset: the difference of two products is one sum, R3 → R4 → R5
The last `simp only` makes both sides identical and closes the goal. -/
example {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) (v w : Fin q → ℝ) (k : Fin p) :
    (M *ᵥ v) k - (M *ᵥ w) k = ∑ t, M k t * (v t - w t) := by
  simp only [Matrix.mulVec, dotProduct]
  simp only [mul_sub]
  simp only [Finset.sum_sub_distrib]

/-! ### W2. Distance to the LOWER end of an interval: R9, then `constructor <;> linarith` (R10) -/
example (lo hi s : ℝ) (h1 : lo ≤ s) (h2 : s ≤ hi) : |s - lo| ≤ hi - lo := by
  rw [abs_le]
  constructor <;> linarith

/-! ### W3. Inputs bounded by 2 instead of a radius: R6, R7, R11, R12, R10 -/
example {q : ℕ} (a v : Fin q → ℝ) (hv : ∀ t, |v t| ≤ 2) :
    |∑ t, a t * v t| ≤ ∑ t, |a t| * 2 := by
  have h1 : |∑ t, a t * v t| ≤ ∑ t, |a t * v t| := Finset.abs_sum_le_sum_abs _ _
  have h2 : ∀ t, |a t * v t| ≤ |a t| * 2 := by
    intro t
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hv t) (abs_nonneg (a t))
  have h3 := Finset.sum_le_sum (fun t (_ : t ∈ univ) => h2 t)
  linarith

/-! ### W4. A coordinate of `M.map abs *ᵥ w` as a sum: R3, R13 -/
example {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) (w : Fin q → ℝ) (k : Fin p) :
    (M.map abs *ᵥ w) k = ∑ t, |M k t| * w t := by
  simp only [Matrix.mulVec, dotProduct]
  simp only [Matrix.map_apply]

/-- `capPair p q` applies `max · 1` to both ends of a pair. -/
noncomputable def capPair (p q : ℝ) : ℝ × ℝ := (max p 1, max q 1)

/-! ### W5. Bounds survive the monotone map `max · 1`: `constructor`, then R14 twice
No `unfold`: `exact` reads `(capPair p q).1` as `max p 1` by itself. -/
example (p q s : ℝ) (h1 : p ≤ s) (h2 : s ≤ q) :
    (capPair p q).1 ≤ max s 1 ∧ max s 1 ≤ (capPair p q).2 := by
  constructor
  · exact max_le_max h1 le_rfl
  · exact max_le_max h2 le_rfl

/-! ### W6. A sandwich at one witness gives an ordering: R8 with the witness `lo`, then R16 -/
example (F G H : ℝ → ℝ → ℝ) (lo hi : ℝ) (hlh : lo ≤ hi)
    (hs : ∀ s, lo ≤ s → s ≤ hi → F lo hi ≤ G lo s ∧ G lo s ≤ H lo hi) : F lo hi ≤ H lo hi := by
  obtain ⟨h1, h2⟩ := hs lo le_rfl hlh
  exact le_trans h1 h2

end M269Guide
