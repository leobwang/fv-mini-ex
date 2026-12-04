/- Guide for M326 (The shift all-to-all schedule delivers every block exactly once).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a buffer filled by 3-slot
blocks, and two hop counts with the same cast).
Assumed: Lean basics (E001–E033), ZMod n from E171.
-/
import Mathlib

namespace M326Guide

/-- The ring reflected about `c`: node `i` is paired with node `c - i`. -/
def mirrorAt {n : ℕ} (c i : ZMod n) : ZMod n := c - i

/-- Slots used by one header slot plus `m` blocks of 3 slots each. -/
def fill (m : ℕ) : ℕ := 3 * m + 1

/-! # Part R · Reference entries -/

/-! ## Step numbers in a range, and goals of the form `≠` -/

/-! ### R1. `rw [Finset.mem_Ico] at h`, `rw [Finset.mem_Ico]` · `x ∈ Finset.Ico a b` → `a ≤ x ∧ x < b`
`Finset.Ico a b` is the finite set of `x` with `a ≤ x < b` (closed left, open right). In a hypothesis
(context form), `h.1 : a ≤ x` and `h.2 : x < b` are then the two halves. -/
example (a b x : ℕ) (P : Prop) (h : x ∈ Finset.Ico a b) (hP : a ≤ x ∧ x < b → P) : P := by
  rw [Finset.mem_Ico] at h
  exact hP h

/-! In the goal (goal form), the membership to prove becomes the two bounds. -/
example (a b x : ℕ) (h : a ≤ x ∧ x < b) : x ∈ Finset.Ico a b := by
  rw [Finset.mem_Ico]
  exact h

/-! ### R2. `intro h` on `a ≠ b` · goal `a ≠ b` → `False`; context gains `h : a = b`
`a ≠ b` means `a = b → False`, so `intro` works on it like on any implication. -/
example {α : Type} (a b : α) (hne : a = b → False) : a ≠ b := by
  intro h
  exact hne h

/-! ### R3. `rw [D] at h`, `rw [D]` · a defined name, applied to its arguments → its body
Here `D` is `mirrorAt`. `rw [D] at h` does the same in a hypothesis `h`. -/
example {n : ℕ} (c i : ZMod n) (P : ZMod n → Prop) (h : P (c - i)) : P (mirrorAt c i) := by
  rw [mirrorAt]
  exact h

/-! ### R4. `add_eq_left` · `a + b = a ↔ b = 0`; `rw [add_eq_left] at h` cancels the `a` -/
example {n : ℕ} (a b : ZMod n) (P : Prop) (h : a + b = a) (hP : b = 0 → P) : P := by
  rw [add_eq_left] at h
  exact hP h

/-! ## From `ZMod n` back to a natural number -/

/-! ### R5. `ZMod.val_natCast_of_lt` · as a fact: context gains `hv : (↑a).val = a`; as a rewrite: `(↑a).val` → `a`
`ZMod.val_natCast_of_lt : a < n → (↑a : ZMod n).val = a`. A number below `n` survives the trip into
`ZMod n` and back unchanged. `have hv := ZMod.val_natCast_of_lt h` adds it; `h : a < n` is required. -/
example {n : ℕ} (a : ℕ) (h : a < n) (P : Prop) (hP : (a : ZMod n).val = a → P) : P := by
  have hv := ZMod.val_natCast_of_lt h
  exact hP hv

/-! As a rewrite, `rw [ZMod.val_natCast_of_lt h]` replaces `(↑a).val` by `a` in the goal. -/
example {n : ℕ} (a : ℕ) (h : a < n) (P : ℕ → Prop) (hP : P a) : P (a : ZMod n).val := by
  rw [ZMod.val_natCast_of_lt h]
  exact hP

/-! ### R6. `ZMod.val_zero` · `ZMod.val 0 = 0`: the address of node `0` is `0` -/
example {n : ℕ} (P : ℕ → Prop) (h : P 0) : P (ZMod.val (0 : ZMod n)) := by
  rw [ZMod.val_zero]
  exact h

/-! ### R7. `omega` · closes linear arithmetic over `ℕ` and `ℤ` from the hypotheses
It reads `∧`, `≠`, `≤`, `<` in the context and treats any other term, such as `(j - i).val`, as an
unknown number. -/
example (a n : ℕ) (h : 1 ≤ a ∧ a < n) (h0 : 0 = a) : False := by
  omega

/-! ## Exactly one: `∃!` -/

/-! ### R8. `refine ⟨w, ?_, ?_⟩` on `∃! x, P x` · goal → two goals: `w` works, and every `y` that works is `w`
`∃! x, P x` ("there is exactly one x with P x") is `∃ x, P x ∧ ∀ y, P y → y = x`. Lean prints both new
goals with the property as a function applied to the point, `(fun x => …) w`. -/
example {α β : Type} (f : α → β) (b : β) (w : α) (hw : f w = b) (hu : ∀ y, f y = b → y = w) :
    ∃! x, f x = b := by
  refine ⟨w, ?_, ?_⟩
  exact hw
  exact hu

/-! When the property is an `∧`, `refine ⟨w, ⟨?_, ?_⟩, ?_⟩` splits it at once: three goals, the two
halves substituted, and the uniqueness goal unreduced as before. -/
example {α : Type} (P Q : α → Prop) (w : α) (hP : P w) (hQ : Q w) (hu : ∀ y, P y ∧ Q y → y = w) :
    ∃! x, P x ∧ Q x := by
  refine ⟨w, ⟨?_, ?_⟩, ?_⟩
  exact hP
  exact hQ
  exact hu

/-! ### R9. `beta_reduce` · goal: `(fun x => f x = b) w` → `f w = b`
Substitutes the point into the function. `rw` cannot look inside `(fun x => …) w`: `rw [mirrorAt]` there
fails with "Failed to rewrite using equation theorems for `mirrorAt`". `exact` does not mind. -/
example {α β : Type} (f : α → β) (b : β) (w : α) (hw : f w = b) : (fun x => f x = b) w := by
  beta_reduce
  exact hw

/-! ### R10. `intro y h` · goal `∀ y, (fun x => f x = b) y → G y` → `G y`, context gains `h : f y = b`
`intro` substitutes the point for you, so `h` is already reduced. -/
example {α β : Type} (f : α → β) (b : β) (w : α) (hu : ∀ y, f y = b → y = w) :
    ∀ y, (fun x => f x = b) y → y = w := by
  intro y h
  exact hu y h

/-! ### R11. `rintro y ⟨h1, h2⟩` · goal `∀ y, P y ∧ Q y → G y` → `G y`, context gains `y`, `h1`, `h2`
`intro` with a pattern: `⟨h1, h2⟩` takes the `∧` apart as it introduces it, and reduces the
`(fun x => …) y` form first. -/
example {α : Type} (P Q G : α → Prop) (hG : ∀ y, P y → Q y → G y) :
    ∀ y, (fun x => P x ∧ Q x) y → G y := by
  rintro y ⟨h1, h2⟩
  exact hG y h1 h2

/-! ## Addresses of nodes (both lemmas need `[NeZero n]`) -/

/-! ### R12. `ZMod.val_lt` · `a.val < n`: every node's address is below `n` -/
example {n : ℕ} [NeZero n] (a : ZMod n) (P : Prop) (hP : a.val < n → P) : P := by
  have h := ZMod.val_lt a
  exact hP h

/-! ### R13. `ZMod.natCast_zmod_val` · goal: `↑a.val`, the address cast back into `ZMod n` → `a` -/
example {n : ℕ} [NeZero n] (a : ZMod n) (P : ZMod n → Prop) (h : P a) : P (a.val : ZMod n) := by
  rw [ZMod.natCast_zmod_val]
  exact h

/-! ### R14. `ne_eq`, then `ZMod.val_eq_zero` · goal `a.val ≠ 0` → `¬a.val = 0` → `¬a = 0`
`ZMod.val_eq_zero : a.val = 0 ↔ a = 0`. `rw` sees `≠` only after `ne_eq` writes it as `¬ … = …`. -/
example {n : ℕ} (a : ZMod n) (h : ¬a = 0) : a.val ≠ 0 := by
  rw [ne_eq]
  rw [ZMod.val_eq_zero]
  exact h

/-! ## Group algebra on `ZMod n` -/

/-! ### R15. `sub_eq_zero` · `a - b = 0 ↔ a = b` -/
example {n : ℕ} (a b : ZMod n) (P : Prop → Prop) (h : P (a = b)) : P (a - b = 0) := by
  rw [sub_eq_zero]
  exact h

/-! ### R16. `Ne.symm` · from `h : a ≠ b`, `h.symm : b ≠ a` -/
example {α : Type} (a b : α) (h : a ≠ b) : ¬b = a := by
  exact h.symm

/-! ### R17. `add_sub_cancel_left` · `a + b - a = b` -/
example {n : ℕ} (a b : ZMod n) (P : ZMod n → Prop) (h : P b) : P (a + b - a) := by
  rw [add_sub_cancel_left]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Exactly one block count fills a 10-slot buffer: R8, R9, R3; R10, R3 at h, R7
In the first goal `rw [fill]` leaves `3 * 3 + 1 = 10`, which `rw` closes by itself (it tries `rfl`).
In the second, the equation is over `ℕ`, so `omega` finishes once `fill` is unfolded in `h`. -/
example : ∃! m, fill m = 10 := by
  refine ⟨3, ?_, ?_⟩
  -- first goal: `3` works
  beta_reduce
  rw [fill]
  -- second goal: it is the only one
  intro m h
  rw [fill] at h
  omega

/-! ### W2. Two hop counts below `n` with the same cast are equal: R5 backwards, twice, then `rw [h]`
`rw [← ZMod.val_natCast_of_lt ha]` turns `a` into `(↑a).val`, where the hypothesis `h` can reach it. -/
example {n : ℕ} (a b : ℕ) (ha : a < n) (hb : b < n) (h : (a : ZMod n) = b) : a = b := by
  rw [← ZMod.val_natCast_of_lt ha]
  rw [← ZMod.val_natCast_of_lt hb]
  rw [h]

end M326Guide
