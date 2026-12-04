/- Guide for M266 (The descent lemma from a Lipschitz derivative).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
`φ φ' : ℝ → ℝ` with `hφ : ∀ u, HasDerivAt φ (φ' u) u` stand for a function and its derivative; `K` is a
constant, `a b` are points, `s t` are the moving variable.
Part W: worked combinations on objects that are NOT the exercise's (a constant 3 instead of a symbol,
the lower side of an absolute value, a step of size 1/(2K)).
Assumed: Lean basics (E001–E033), `linarith` (E035, here R11), `field_simp` (E045, here R20) and
`HasDerivAt` with `.const_mul`, `.add`, `.congr_deriv` (E105, here R2, R5, R6).
-/
import Mathlib

open Set

namespace M266Guide

/-! # Part R · Reference entries -/

/-! ## Building a derivative from pieces -/

/-! ### R1. `have h := (hasDerivAt_id' s).sub_const a` · context gains `HasDerivAt (fun x => x - a) 1 s`
`hasDerivAt_id' s : HasDerivAt (fun x => x) 1 s`; `.sub_const a` subtracts the constant `a` from
the function and leaves the derivative alone. -/
example (a s : ℝ) (G : Prop) (g : HasDerivAt (fun x => x - a) 1 s → G) : G := by
  have h := (hasDerivAt_id' s).sub_const a
  exact g h

/-! ### R2. `have h2 := h.const_mul c` · context gains the fact for `fun y => c * d y`, derivative `c * d'` -/
example (a s c : ℝ) (h : HasDerivAt (fun x => x - a) 1 s) (G : Prop)
    (g : HasDerivAt (fun y => c * (y - a)) (c * 1) s → G) : G := by
  have h2 := h.const_mul c
  exact g h2

/-! ### R3. `have h2 := h.const_add c` · context gains the fact for `fun x => c + d x`, same derivative -/
example (d : ℝ → ℝ) (d' s c : ℝ) (h : HasDerivAt d d' s) (G : Prop)
    (g : HasDerivAt (fun x => c + d x) d' s → G) : G := by
  have h2 := h.const_add c
  exact g h2

/-! ### R4. `have h2 := h.pow 2` · context gains the fact for `d ^ 2`, derivative `↑2 * d s ^ (2 - 1) * d'`
The function prints as `(fun x => x - a) ^ 2`, a power of a function; it is `fun x => (x - a) ^ 2`. -/
example (a s : ℝ) (h : HasDerivAt (fun x => x - a) 1 s) (G : Prop)
    (g : HasDerivAt ((fun x => x - a) ^ 2) (↑2 * (s - a) ^ (2 - 1) * 1) s → G) : G := by
  have h2 := h.pow 2
  exact g h2

/-! ### R5. `have h3 := h1.add h2`, `h1.sub h2` · context gains the fact for `d + e` (`d - e`),
derivative `d' + e'` (`d' - e'`) -/
example (d e : ℝ → ℝ) (d' e' s : ℝ) (h1 : HasDerivAt d d' s) (h2 : HasDerivAt e e' s) (G : Prop)
    (g : HasDerivAt (d + e) (d' + e') s → HasDerivAt (d - e) (d' - e') s → G) : G := by
  have h3 := h1.add h2
  have h4 := h1.sub h2
  exact g h3 h4

/-! ### R6. `refine h.congr_deriv ?_` · goal: `HasDerivAt F v s` → the equation `v₀ = v`
`HasDerivAt.congr_deriv : HasDerivAt f f' x → f' = g' → HasDerivAt f g' x`. The function in `h`,
`(fun x => 5 + 3 * (x - a)) - φ`, is accepted for the goal's `fun x => 5 + 3 * (x - a) - φ x`:
`refine` and `exact` unfold a difference (or sum) of functions to the pointwise lambda. Only the
derivative value needs a proof, usually `ring`. -/
example (φ φ' : ℝ → ℝ) (a s : ℝ)
    (h : HasDerivAt ((fun x => 5 + 3 * (x - a)) - φ) (3 * 1 - φ' s) s) :
    HasDerivAt (fun x => 5 + 3 * (x - a) - φ x) (3 - φ' s) s := by
  refine h.congr_deriv ?_
  ring

/-! ## The sign of the derivative on a half-line -/

/-! ### R7. `rw [interior_Ici]` · goal: `interior (Ici a)` → `Ioi a`; mirror: `interior_Iic`, `Iic a` → `Iio a`
`Ici a` is `[a, ∞)`, `Ioi a` is `(a, ∞)`; the interior drops the endpoint. -/
example (a : ℝ) (P : ℝ → Prop) (h : ∀ t ∈ Ioi a, P t) : ∀ t ∈ interior (Ici a), P t := by
  rw [interior_Ici]
  exact h

example (a : ℝ) (P : ℝ → Prop) (h : ∀ t ∈ Iio a, P t) : ∀ t ∈ interior (Iic a), P t := by
  rw [interior_Iic]
  exact h

/-! ### R8. `have hd : 0 < t - a := sub_pos.mpr ht` · context gains `hd`, from `ht : t ∈ Ioi a`
`sub_pos : 0 < a - b ↔ b < a`. `t ∈ Ioi a` is by definition `a < t`, so `ht` is accepted as is. -/
example (a t : ℝ) (ht : t ∈ Ioi a) (G : Prop) (g : 0 < t - a → G) : G := by
  have hd : 0 < t - a := sub_pos.mpr ht
  exact g hd

/-! ### R9. `rw [abs_of_pos hd] at h` · in `h`: `|t - a|` → `t - a`, given `hd : 0 < t - a`
`abs_of_pos : 0 < a → |a| = a`. Naming `hd` fixes which `|…|` is rewritten. -/
example (φ' : ℝ → ℝ) (K a t : ℝ) (hd : 0 < t - a) (h : |φ' t - φ' a| ≤ K * |t - a|) (G : Prop)
    (g : |φ' t - φ' a| ≤ K * (t - a) → G) : G := by
  rw [abs_of_pos hd] at h
  exact g h

/-! ### R10. `have h5 := le_abs_self z` · context gains `z ≤ |z|`
The mirror `neg_abs_le z : -|z| ≤ z` gives the other side (W2). -/
example (z : ℝ) (G : Prop) (g : z ≤ |z| → G) : G := by
  have h5 := le_abs_self z
  exact g h5

/-! ### R11. `linarith` · closes a linear goal that follows from the hypotheses
It treats `|w|` as an unknown and multiplies out `K * (t - a)` into the unknowns `K * t`, `K * a`,
so the two facts below combine: `v ≤ |w| ≤ K * t - K * a`. -/
example (K a t v w : ℝ) (h1 : |w| ≤ K * (t - a)) (h2 : v ≤ |w|) : v + K * a ≤ K * t := by
  linarith

/-! ## From the sign of the derivative to monotonicity -/

/-! ### R12. `have hc : ContinuousOn φ (Ici a) := HasDerivAt.continuousOn fun t _ => hφ t`
· context gains continuity on a set, from a derivative at every point of it -/
example (φ φ' : ℝ → ℝ) (hφ : ∀ u, HasDerivAt φ (φ' u) u) (a : ℝ) (G : Prop)
    (g : ContinuousOn φ (Ici a) → G) : G := by
  have hc : ContinuousOn φ (Ici a) := HasDerivAt.continuousOn fun t _ => hφ t
  exact g hc

/-! ### R13. `have hw := (hφ t).hasDerivWithinAt` · context gains the same derivative within a set
A derivative at `t` is also a derivative within any set (`Ioi a` here), which R14 asks for. -/
example (φ φ' : ℝ → ℝ) (hφ : ∀ u, HasDerivAt φ (φ' u) u) (a t : ℝ) (G : Prop)
    (g : HasDerivWithinAt φ (φ' t) (Ioi a) t → G) : G := by
  have hw := (hφ t).hasDerivWithinAt (s := Ioi a)
  exact g hw

/-! ### R14. `have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici a) hc hd hs`
· context gains `MonotoneOn φ (Ici a)`
`monotoneOn_of_hasDerivWithinAt_nonneg : Convex ℝ D → ContinuousOn f D →
(∀ x ∈ interior D, HasDerivWithinAt f (f' x) (interior D) x) → (∀ x ∈ interior D, 0 ≤ f' x) →
MonotoneOn f D`. `convex_Ici a : Convex ℝ (Ici a)`; `hc` is R12, `hd` is `fun t _ => (hφ t).hasDerivWithinAt`
(R13), and the sign is only needed on the interior. -/
example (φ φ' : ℝ → ℝ) (hφ : ∀ u, HasDerivAt φ (φ' u) u) (a : ℝ)
    (hs : ∀ t ∈ interior (Ici a), 0 ≤ φ' t) (G : Prop) (g : MonotoneOn φ (Ici a) → G) : G := by
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici a)
    (HasDerivAt.continuousOn fun t _ => hφ t) (fun t _ => (hφ t).hasDerivWithinAt) hs
  exact g hm

/-! ### R15. `antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic a) hc hd hs` · context gains
`AntitoneOn φ (Iic a)`, from `hs : ∀ t ∈ interior (Iic a), φ' t ≤ 0` -/
example (φ φ' : ℝ → ℝ) (hφ : ∀ u, HasDerivAt φ (φ' u) u) (a : ℝ)
    (hs : ∀ t ∈ interior (Iic a), φ' t ≤ 0) (G : Prop) (g : AntitoneOn φ (Iic a) → G) : G := by
  have hm := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic a)
    (HasDerivAt.continuousOn fun t _ => hφ t) (fun t _ => (hφ t).hasDerivWithinAt) hs
  exact g hm

/-! ### R16. `have h := hm self_mem_Ici hab hab` · context gains `φ a ≤ φ b`, from `hm : MonotoneOn φ (Ici a)`
`MonotoneOn f s` is `∀ a ∈ s, ∀ b ∈ s, a ≤ b → f a ≤ f b`. `self_mem_Ici : a ∈ Ici a`; `hab : a ≤ b`
is by definition `b ∈ Ici a`, so it fills both remaining slots. For `hm : AntitoneOn φ (Iic a)` and
`hba : b ≤ a`, write `hm hba self_mem_Iic hba`, which also gives `φ a ≤ φ b`. -/
example (φ : ℝ → ℝ) (a b : ℝ) (hm : MonotoneOn φ (Ici a)) (hab : a ≤ b) (G : Prop)
    (g : φ a ≤ φ b → G) : G := by
  have h := hm self_mem_Ici hab hab
  exact g h

example (φ : ℝ → ℝ) (a b : ℝ) (hm : AntitoneOn φ (Iic a)) (hba : b ≤ a) (G : Prop)
    (g : φ a ≤ φ b → G) : G := by
  have h := hm hba self_mem_Iic hba
  exact g h

/-! ### R17. `linarith` with an unapplied `(fun t => …) a` · closes the goal
When `φ` in R16 is a lambda, `h` reads `(fun t => …) a ≤ (fun t => …) b`. `linarith` applies the
lambdas and simplifies `(a - a) ^ 2` to `0` by itself, with no `simp` step first. -/
example (φ : ℝ → ℝ) (K a b : ℝ)
    (h : (fun t => K * (t - a) ^ 2 - φ t) a ≤ (fun t => K * (t - a) ^ 2 - φ t) b) :
    φ b ≤ φ a + K * (b - a) ^ 2 := by
  linarith

/-! ### R18. `rcases le_total a b with hab | hba` · goal list: one goal → two, with `hab : a ≤ b` or `hba : b ≤ a`
`le_total a b : a ≤ b ∨ b ≤ a`. -/
example (a b : ℝ) (P : Prop) (h1 : a ≤ b → P) (h2 : b ≤ a → P) : P := by
  rcases le_total a b with hab | hba
  · exact h1 hab
  · exact h2 hba

/-! ## Using an earlier theorem and clearing denominators -/

/-! ### R19. `have h := hT u v` · context gains `hT` at the chosen points
A hypothesis or theorem `∀ u v, Q u v` gives `Q u v` once you pass the arguments, here `a` and
`a - c / K`. A theorem takes its explicit arguments in the order of its binders. -/
example (Q : ℝ → ℝ → Prop) (hT : ∀ u v, Q u v) (a c K : ℝ) (G : Prop) (g : Q a (a - c / K) → G) :
    G := by
  have h := hT a (a - c / K)
  exact g h

/-! ### R20. `field_simp` · goal: an equation with `/ K` → one without denominators
It needs to know `K ≠ 0`; a hypothesis `hK : 0 < K` in the context is enough. `ring` finishes. -/
example (K c : ℝ) (hK : 0 < K) : c / K * K = c := by
  field_simp

example (K c : ℝ) (hK : 0 < K) : c * (c / K) - K * (c / K) ^ 2 = 0 := by
  field_simp
  ring

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. The derivative of `5 + 3 (x - a)² - φ x`: R1, R4, R2, R3, R5, then R6 and `ring` -/
example (φ φ' : ℝ → ℝ) (hφ : ∀ u, HasDerivAt φ (φ' u) u) (a s : ℝ) :
    HasDerivAt (fun x => 5 + 3 * (x - a) ^ 2 - φ x) (6 * (s - a) - φ' s) s := by
  have h1 := (hasDerivAt_id' s).sub_const a
  have h2 := ((h1.pow 2).const_mul 3).const_add 5
  refine (h2.sub (hφ s)).congr_deriv ?_
  ring

/-! ### W2. The LOWER side of a Lipschitz bound with constant 3: R7, R8 → R9, `neg_abs_le`
in place of R10, then R11 -/
example (φ' : ℝ → ℝ) (a : ℝ) (hLip3 : ∀ u v, |φ' u - φ' v| ≤ 3 * |u - v|) :
    ∀ t ∈ interior (Ici a), -(3 * (t - a)) ≤ φ' t - φ' a := by
  rw [interior_Ici]
  intro t ht
  have h4 := hLip3 t a
  have hd : 0 < t - a := sub_pos.mpr ht
  rw [abs_of_pos hd] at h4
  have h5 := neg_abs_le (φ' t - φ' a)
  linarith

/-! ### W3. A function with derivative ≤ 0 left of `a` is smallest at `a` there: R15 (with R12, R13), R16 -/
example (φ φ' : ℝ → ℝ) (hφ : ∀ u, HasDerivAt φ (φ' u) u) (a b : ℝ)
    (hs : ∀ t ∈ interior (Iic a), φ' t ≤ 0) (hba : b ≤ a) : φ a ≤ φ b := by
  have hm := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic a)
    (HasDerivAt.continuousOn fun t _ => hφ t) (fun t _ => (hφ t).hasDerivWithinAt) hs
  exact hm hba self_mem_Iic hba

/-! ### W4. A step of size `c / (2 K)` instead of `c / K`: R20, then `ring` -/
example (K c : ℝ) (hK : 0 < K) :
    c * (-(c / (2 * K))) + K / 2 * (c / (2 * K)) ^ 2 = -(3 * c ^ 2) / (8 * K) := by
  field_simp
  ring

end M266Guide
