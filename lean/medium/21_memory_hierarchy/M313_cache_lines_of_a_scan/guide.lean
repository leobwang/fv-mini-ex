/- Guide for M313 (Cache lines touched by a scan).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's.
Assumed: Lean basics.
-/
import Mathlib

namespace M313Guide

/-! # Part R · Reference entries -/

/-! ## Set equations → membership -/

/-! ### R1. `ext x` (lemma `Finset.ext`) · goal `s = t` → context gains `x`, goal `x ∈ s ↔ x ∈ t` -/
example {α : Type} (s t : Finset α) (h : ∀ x, x ∈ s ↔ x ∈ t) : s = t := by
  ext x
  exact h x

/-! ### R2. `Finset.mem_image` · goal: `b ∈ s.image f` → `∃ a ∈ s, f a = b` -/
example {α β : Type} [DecidableEq β] (f : α → β) (s : Finset α) (b : β) (P : Prop → Prop)
    (h : P (∃ a ∈ s, f a = b)) : P (b ∈ s.image f) := by
  simp only [Finset.mem_image]
  exact h

/-! ### R3. `Finset.mem_Ico` · goal: `x ∈ Finset.Ico a b` → `a ≤ x ∧ x < b` (right end left out) -/
example {α : Type} [Preorder α] [LocallyFiniteOrder α] (a b x : α) (P : Prop → Prop)
    (h : P (a ≤ x ∧ x < b)) : P (x ∈ Finset.Ico a b) := by
  simp only [Finset.mem_Ico]
  exact h

/-! ### R4. `Finset.mem_Icc` · goal: `x ∈ Finset.Icc a b` → `a ≤ x ∧ x ≤ b` (both ends in) -/
example {α : Type} [Preorder α] [LocallyFiniteOrder α] (a b x : α) (P : Prop → Prop)
    (h : P (a ≤ x ∧ x ≤ b)) : P (x ∈ Finset.Icc a b) := by
  simp only [Finset.mem_Icc]
  exact h

/-! ## Logic: splitting `↔`, taking `∃` apart, giving a witness -/

/-! ### R5. `constructor` on `A ↔ B` · goal list: one goal → `A → B` and `B → A` -/
example (A B : Prop) (hab : A → B) (hba : B → A) : A ↔ B := by
  constructor
  exacts [hab, hba]

/-! ### R6. `rintro ⟨x, ⟨hq, hr⟩, rfl⟩` · context: the `∃` and `∧` taken apart; `rfl` substitutes
The pattern follows the shape of the hypothesis. `rfl` on `f x = b` replaces `b` by `f x` everywhere. -/
example {α β : Type} (f : α → β) (Q R : α → Prop) (P : β → Prop) (b : β)
    (h : ∀ x, Q x → R x → P (f x)) : (∃ x, (Q x ∧ R x) ∧ f x = b) → P b := by
  rintro ⟨x, ⟨hq, hr⟩, rfl⟩
  exact h x hq hr

/-! ### R7. `refine ⟨w, ⟨?_, ?_⟩, ?_⟩` · goal `∃ x, (A x ∧ B x) ∧ C x` → three goals about `w` -/
example (Q R S : ℕ → Prop) (w : ℕ) (hq : Q w) (hr : R w) (hs : S w) :
    ∃ x, (Q x ∧ R x) ∧ S x := by
  refine ⟨w, ⟨?_, ?_⟩, ?_⟩
  exacts [hq, hr, hs]

/-! ## Floor division `x / B` -/

/-! ### R8. `Nat.div_le_div_right` · `x ≤ y → x / B ≤ y / B` · goal: quotients → numerators -/
example (x y B : ℕ) (h : x ≤ y) : x / B ≤ y / B := by
  apply Nat.div_le_div_right
  exact h

/-! ### R9. `Nat.lt_div_mul_add` · `0 < B → x < x / B * B + B` · context gains it
`x / B * B` is the first address of `x`'s line, so `x` lies below the start of the next line. -/
example (x B : ℕ) (hB : 0 < B) (G : Prop) (g : x < x / B * B + B → G) : G := by
  have h := Nat.lt_div_mul_add (a := x) hB
  exact g h

/-! ### R10. `Nat.div_mul_le_self` · `x / B * B ≤ x` · context gains it (no `0 < B` needed) -/
example (x B : ℕ) (G : Prop) (g : x / B * B ≤ x → G) : G := by
  have h := Nat.div_mul_le_self x B
  exact g h

/-! ### R11. `Nat.mul_le_mul_right` · `x ≤ y → x * k ≤ y * k` · context gains the scaled fact
The factor `k` is explicit and comes first: `Nat.mul_le_mul_right k h`. -/
example (x y k : ℕ) (hxy : x ≤ y) (G : Prop) (g : x * k ≤ y * k → G) : G := by
  have h := Nat.mul_le_mul_right k hxy
  exact g h

/-! ### R12. `Nat.div_eq_iff` · `0 < B → (x / B = ℓ ↔ ℓ * B ≤ x ∧ x ≤ ℓ * B + B - 1)` · goal -/
example (x B ℓ : ℕ) (hB : 0 < B) (h : ℓ * B ≤ x ∧ x ≤ ℓ * B + B - 1) : x / B = ℓ := by
  rw [Nat.div_eq_iff hB]
  exact h

/-! ### R13. `omega` · closes linear ℕ/ℤ arithmetic; `ℓ * B`, `x / B * B` and `max` are fine
A product of two variables, or a quotient by a variable, is treated as one unknown number. -/
example (x y B : ℕ) (h1 : x * B ≤ y) (h2 : y < x * B + B) : max y (x * B) - x * B < B := by omega

/-! ## Counting the lines -/

/-! ### R14. `Nat.card_Icc` · goal: `(Finset.Icc a b).card` → `b + 1 - a` -/
example (a b : ℕ) (P : ℕ → Prop) (h : P (b + 1 - a)) : P (Finset.Icc a b).card := by
  rw [Nat.card_Icc]
  exact h

/-! ### R15. `Nat.sub_mul` · `(n - m) * k = n * k - m * k` · goal: a product of a difference
Turns a count times `B` into a difference of products that `omega` can compare one by one. -/
example (n m k : ℕ) (P : ℕ → Prop) (h : P (n * k - m * k)) : P ((n - m) * k) := by
  rw [Nat.sub_mul]
  exact h

/-! ### R16. `Nat.add_mul` · `(n + m) * k = n * k + m * k` · goal: a product of a sum -/
example (n m k : ℕ) (P : ℕ → Prop) (h : P (n * k + m * k)) : P ((n + m) * k) := by
  rw [Nat.add_mul]
  exact h

/-! ### R17. `Nat.add_mul_div_left` · `0 < B → (x + B * z) / B = x / B + z` · goal
The whole lines `B * z` come out of the quotient. `B * z` must be written in this order. -/
example (x z B : ℕ) (hB : 0 < B) (P : ℕ → Prop) (h : P (x / B + z)) : P ((x + B * z) / B) := by
  rw [Nat.add_mul_div_left _ _ hB]
  exact h

/-! ## Divisibility and the aligned case -/

/-! ### R18. `obtain ⟨c, rfl⟩ := h` with `h : B ∣ a` · context: `a` is replaced by `B * c`
`B ∣ a` unfolds to `∃ c, a = B * c`; `rfl` substitutes it everywhere. -/
example (B a : ℕ) (P : ℕ → Prop) (h : B ∣ a) (hp : ∀ c, P (B * c)) : P a := by
  obtain ⟨c, rfl⟩ := h
  exact hp c

/-! ### R19. `rcases m with _ | n` · goal list: one goal for `m = 0`, one for `m = n + 1` -/
example (P : ℕ → Prop) (h0 : P 0) (hs : ∀ n, P (n + 1)) (m : ℕ) : P m := by
  rcases m with _ | n
  exacts [h0, hs n]

/-! ### R20. `Nat.mul_div_cancel_left` · `0 < B → B * m / B = m` · goal
With `_` for `m`, one `rw` rewrites only the first quotient `B * _ / B`; repeat it for each. -/
example (B m : ℕ) (hB : 0 < B) (P : ℕ → Prop) (h : P m) : P (B * m / B) := by
  rw [Nat.mul_div_cancel_left m hB]
  exact h

/-! ### R21. `Nat.mul_pos` · `0 < B → 0 < m → 0 < B * m` · goal → two goals -/
example (B m : ℕ) (hB : 0 < B) (hm : 0 < m) : 0 < B * m := by
  apply Nat.mul_pos
  exacts [hB, hm]

/-! ### R22. `Nat.mul_add_one` · `B * (n + 1) = B * n + B` · goal -/
example (B n : ℕ) (P : ℕ → Prop) (h : P (B * n + B)) : P (B * (n + 1)) := by
  rw [Nat.mul_add_one]
  exact h

/-! ### R23. `Nat.mul_add` · `B * (p + n) = B * p + B * n` · goal -/
example (B p n : ℕ) (P : ℕ → Prop) (h : P (B * p + B * n)) : P (B * (p + n)) := by
  rw [Nat.mul_add]
  exact h

/-! ### R24. `Nat.div_eq_of_lt` · `x < B → x / B = 0` · goal: a quotient below one line → `0` -/
example (x B : ℕ) (hx : x < B) (P : ℕ → Prop) (h : P 0) : P (x / B) := by
  rw [Nat.div_eq_of_lt hx]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A concrete scan: words 5…13 with 4-word lines touch lines 1, 2, 3 -/
example : (Finset.Ico 5 14).image (· / 4) = Finset.Icc 1 3 := by decide

/-! ### W2. The line of an address in the middle of a line: R12, then R13 -/
example (ℓ B : ℕ) (hB : 3 < B) : (ℓ * B + 3) / B = ℓ := by
  rw [Nat.div_eq_iff (by omega)]
  omega

/-! ### W3. The shape of Part 1 on a shift instead of a division: R1–R7, then R13
Here the witness for `y` is `y - 1`; with a division there is no exact inverse, so Part 1 needs
a different witness. -/
example (a b : ℕ) : (Finset.Icc a b).image (· + 1) = Finset.Icc (a + 1) (b + 1) := by
  ext y
  simp only [Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨y - 1, ⟨?_, ?_⟩, ?_⟩
    all_goals omega

/-! ### W4. Multiply a count out before omega: R15, R16, then R13
`omega` alone fails here: it reads `(y + 1 - x) * B` as one unknown. After the rewrites the goal
mentions only `y * B`, `x * B` and `B`, and the hypotheses bound exactly those. -/
example (x y B : ℕ) (hx : 5 < x * B + B) (hy : y * B ≤ 9) : (y + 1 - x) * B ≤ 2 * B + 4 := by
  rw [Nat.sub_mul, Nat.add_mul]
  omega

/-! ### W5. An empty range: `simp` knows `Finset.Ico x (x + 0)` is empty -/
example (f : ℕ → ℕ) (x B : ℕ) : ((Finset.Ico x (x + B * 0)).image f).card = B * 0 / B := by simp

end M313Guide
