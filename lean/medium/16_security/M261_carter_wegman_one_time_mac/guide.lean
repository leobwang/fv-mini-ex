/- Guide for M261 (Carter-Wegman one-time MAC).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (one linear equation in one
unknown, the keys with a fixed second coordinate).
Assumed: Lean basics.
-/
import Mathlib

namespace M261Guide

/-! # Part R · Reference entries -/

/-! ## Unique existence: `∃!` -/

/-! ### R1. `sub_ne_zero.mpr h` · context gains `x - y ≠ 0` from `h : x ≠ y`
`sub_ne_zero : a - b ≠ 0 ↔ a ≠ b`; `.mpr` uses it right to left. -/
example {α : Type} [AddGroup α] (x y : α) (h : x ≠ y) (G : Prop) (g : x - y ≠ 0 → G) : G := by
  have hd : x - y ≠ 0 := sub_ne_zero.mpr h
  exact g hd

/-! ### R2. `refine ⟨w, ⟨?_, ?_⟩, ?_⟩` · goal `∃! x, P x ∧ Q x` → three goals
`∃! x, R x` means `∃ x, R x ∧ ∀ y, R y → y = x`: give the witness `w`, prove `R w`, then that any
other `y` with `R y` is `w`. Here `R x` is itself `P x ∧ Q x`, hence the inner `⟨?_, ?_⟩`. -/
example {α : Type} (P Q : α → Prop) (w : α) (hp : P w) (hq : Q w)
    (hu : ∀ y, P y ∧ Q y → y = w) : ∃! x, P x ∧ Q x := by
  refine ⟨w, ⟨?_, ?_⟩, ?_⟩
  exacts [hp, hq, hu]

/-! ### R3. `simp only [f]` · goal: `f` applied to arguments → `f`'s body -/
def gap {p : ℕ} (k : ZMod p × ZMod p) : ZMod p := k.1 - k.2

example {p : ℕ} (k : ZMod p × ZMod p) (P : ZMod p → Prop) (h : P (k.1 - k.2)) : P (gap k) := by
  simp only [gap]
  exact h

/-! ### R4. `simp only [f] at h₁ h₂` · context: the same unfolding inside the named hypotheses -/
example {p : ℕ} (k j : ZMod p × ZMod p) (c d : ZMod p) (h₁ : gap k = c) (h₂ : gap j = d)
    (G : Prop) (g : k.1 - k.2 = c → j.1 - j.2 = d → G) : G := by
  simp only [gap] at h₁ h₂
  exact g h₁ h₂

/-! ### R5. `field_simp` · goal: an equation with `/ c` → the same equation multiplied out
It needs to know `c ≠ 0`: a hypothesis `hc : c ≠ 0` in the context is enough. -/
example {p : ℕ} [Fact p.Prime] (a b c : ZMod p) (hc : c ≠ 0) (h : a = c * b) : a / c = b := by
  field_simp
  exact h

/-! ### R6. `rintro y ⟨h₁, h₂⟩` · goal `∀ y, (fun x => P x ∧ Q x) y → G y` → context gains `y`, `h₁`, `h₂`
This is the shape of the third goal of R2. `rintro` names `y`, sees through the `fun`, and splits the
`∧` in one step. -/
example {α : Type} (P Q G : α → Prop) (g : ∀ y, P y → Q y → G y) :
    ∀ y, (fun x => P x ∧ Q x) y → G y := by
  rintro y ⟨h₁, h₂⟩
  exact g y h₁ h₂

/-! ### R7. `rw [eq_div_iff hc]` · goal `x = a / c` → `x * c = a`
`eq_div_iff : b ≠ 0 → (c = a / b ↔ c * b = a)`. -/
example {p : ℕ} [Fact p.Prime] (x a c : ZMod p) (hc : c ≠ 0) (h : x * c = a) : x = a / c := by
  rw [eq_div_iff hc]
  exact h

/-! ### R8. `linear_combination e` · closes `lhs = rhs` when `lhs - rhs` equals `e`'s `lhs - rhs`
by ring arithmetic. `e` adds and scales hypotheses: `h₁ + h₂`, `h₁ - c * h₂`, `-h₁`. -/
example {p : ℕ} (x y a b : ZMod p) (h₁ : x + y = a) (h₂ : x - y = b) : 2 * x = a + b := by
  linear_combination h₁ + h₂

/-! ### R9. `ext` on a pair (lemma `Prod.ext`) · goal `k = (u, v)` → two goals, one per coordinate
`(u, v).1` computes to `u`, so `exact` accepts a proof of `k.1 = u` for the first goal. -/
example {α β : Type} (k : α × β) (u : α) (v : β) (h₁ : k.1 = u) (h₂ : k.2 = v) : k = (u, v) := by
  ext
  exact h₁
  exact h₂

/-! ## Counting: `Finset.card` -/

/-! ### R10. `refine Finset.card_bij' i j ?_ ?_ ?_ ?_` · goal `s.card = t.card` → four goals
`i : s → t` and `j : t → s` are maps that undo each other; each takes the element and a proof that
it is in its set (write `fun a _ => …`). The goals, in this order: `i` lands in `t`, `j` lands in
`s`, `j (i a) = a`, `i (j b) = b`. (`apply` instead of `refine` may list them in another order.) -/
example {α β : Type} (s : Finset α) (t : Finset β) (i : α → β) (j : β → α)
    (hi : ∀ a ∈ s, i a ∈ t) (hj : ∀ b ∈ t, j b ∈ s)
    (hl : ∀ a ∈ s, j (i a) = a) (hr : ∀ b ∈ t, i (j b) = b) : s.card = t.card := by
  refine Finset.card_bij' (fun a _ => i a) (fun b _ => j b) ?_ ?_ ?_ ?_
  exacts [hi, hj, hl, hr]

/-! ### R11. `Finset.mem_univ` · closes `x ∈ Finset.univ`; `simp` uses it by itself -/
example {α : Type} [Fintype α] : ∀ x : α, x ∈ (Finset.univ : Finset α) := by
  simp

/-! ### R12. `simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk` · context:
membership in a filtered set → the property itself
`Finset.mem_filter : a ∈ s.filter P ↔ a ∈ s ∧ P a`; with `s = univ` the first half is `True` and
`true_and` drops it. Without `at hk`, the same call works on the goal. -/
example {α : Type} [Fintype α] (f : α → ℕ) (c : ℕ) (k : α)
    (hk : k ∈ Finset.univ.filter fun x => f x = c) (G : Prop) (g : f k = c → G) : G := by
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
  exact g hk

/-! ### R13. `rw [Finset.card_univ]` · goal: the size of `univ` → `Fintype.card α` -/
example {α : Type} [Fintype α] (P : ℕ → Prop) (h : P (Fintype.card α)) :
    P (Finset.univ : Finset α).card := by
  rw [Finset.card_univ]
  exact h

/-! ### R14. `rw [ZMod.card]` · goal: `Fintype.card (ZMod p)` → `p` -/
example {p : ℕ} [Fact p.Prime] (P : ℕ → Prop) (h : P p) : P (Fintype.card (ZMod p)) := by
  rw [ZMod.card]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. One linear equation `c * x = d` with `c ≠ 0` has exactly one solution: R2, R5, R7, R8 -/
example {p : ℕ} [Fact p.Prime] (c d : ZMod p) (hc : c ≠ 0) :
    ∃! x : ZMod p, c * x = d := by
  refine ⟨d / c, ?_, ?_⟩
  · field_simp
  · intro y hy
    rw [eq_div_iff hc]
    linear_combination hy

/-! ### W2. Exactly `p` pairs have second coordinate `c`: R10–R12, R9, then R13, R14 -/
theorem snd_card {p : ℕ} [Fact p.Prime] (c : ZMod p) :
    (Finset.univ.filter fun k : ZMod p × ZMod p => k.2 = c).card
      = (Finset.univ : Finset (ZMod p)).card := by
  refine Finset.card_bij' (fun k _ => k.1) (fun a _ => (a, c)) ?_ ?_ ?_ ?_
  · simp
  · simp
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    ext
    · rfl
    · exact hk.symm
  · simp

example {p : ℕ} [Fact p.Prime] (c : ZMod p) :
    (Finset.univ.filter fun k : ZMod p × ZMod p => k.2 = c).card = p := by
  rw [snd_card, Finset.card_univ, ZMod.card]

end M261Guide
