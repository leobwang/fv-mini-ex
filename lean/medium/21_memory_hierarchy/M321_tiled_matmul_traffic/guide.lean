/- Guide for M321 (Tiled matmul: traffic, reuse and the best tile).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (1-D segments of a vector, a
small grid of pairs, a made-up cost `60 / d + 7`).
Assumed: Lean basics.
-/
import Mathlib

namespace M321Guide

/-! # Part R · Reference entries -/

/-! ## Counting: divisibility, cards of products and intervals, sums of constants -/

/-! ### R1. `obtain ⟨q, rfl⟩ := h` with `h : b ∣ n` · context: `n` is replaced by `b * q`
`b ∣ n` unfolds to `∃ q, n = b * q`; `rfl` substitutes it everywhere, and `n` is gone. -/
example (b n : ℕ) (P : ℕ → Prop) (h : b ∣ n) (hp : ∀ q, P (b * q)) : P n := by
  obtain ⟨q, rfl⟩ := h
  exact hp q

/-! ### R2. `Finset.card_product` · goal: `(s ×ˢ t).card` → `s.card * t.card` -/
example {α β : Type} (s : Finset α) (t : Finset β) (P : ℕ → Prop) (h : P (s.card * t.card)) :
    P (s ×ˢ t).card := by
  rw [Finset.card_product]
  exact h

/-! ### R3. `Nat.card_Ico` · goal: `(Finset.Ico a b).card` → `b - a` -/
example (a b : ℕ) (P : ℕ → Prop) (h : P (b - a)) : P (Finset.Ico a b).card := by
  rw [Nat.card_Ico]
  exact h

/-! ### R4. `Nat.add_sub_cancel_left` · goal: `x + m - x` → `m` -/
example (x m : ℕ) (P : ℕ → Prop) (h : P m) : P (x + m - x) := by
  rw [Nat.add_sub_cancel_left]
  exact h

/-! ### R5. `Finset.sum_const` · goal: a sum of a constant `c` → `s.card • c` -/
example {ι : Type} (s : Finset ι) (c : ℕ) (P : ℕ → Prop) (h : P (s.card • c)) :
    P (∑ _x ∈ s, c) := by
  rw [Finset.sum_const]
  exact h

/-! ### R6. `Finset.card_range` · goal: `(Finset.range m).card` → `m` -/
example (m : ℕ) (P : ℕ → Prop) (h : P m) : P (Finset.range m).card := by
  rw [Finset.card_range]
  exact h

/-! ### R7. `smul_eq_mul` · goal: `m • c` (repeated addition) → `m * c` -/
example (m c : ℕ) (P : ℕ → Prop) (h : P (m * c)) : P (m • c) := by
  rw [smul_eq_mul]
  exact h

/-! ### R8. `Nat.mul_div_cancel_left` · `0 < b → b * q / b = q` · goal
`rw` rewrites every copy of the same `b * q / b` at once. -/
example (b q : ℕ) (hb : 0 < b) (P : ℕ → Prop) (h : P q) : P (b * q / b) := by
  rw [Nat.mul_div_cancel_left q hb]
  exact h

/-! ## Proving a fact for every value, and tile membership -/

/-! ### R9. `intro x y` · goal `∀ x y, Q x y` → context gains `x y`, goal `Q x y`
Also for `→`: `intro h` moves the premise of `A → B` into the context. -/
example (Q : ℕ → ℕ → Prop) (h : ∀ x y, Q x y) : ∀ x y, Q x y := by
  intro x y
  exact h x y

/-! ### R10. `Finset.mem_product` · goal: `(x, y) ∈ s ×ˢ t` → `x ∈ s ∧ y ∈ t`
`simp only` also reduces `(x, y).1` to `x` and `(x, y).2` to `y`. -/
example {α β : Type} (s : Finset α) (t : Finset β) (x : α) (y : β) (P : Prop → Prop)
    (h : P (x ∈ s ∧ y ∈ t)) : P ((x, y) ∈ s ×ˢ t) := by
  simp only [Finset.mem_product]
  exact h

/-! ### R11. `Finset.mem_Ico` · goal: `x ∈ Finset.Ico a b` → `a ≤ x ∧ x < b` -/
example (a b x : ℕ) (P : Prop → Prop) (h : P (a ≤ x ∧ x < b)) : P (x ∈ Finset.Ico a b) := by
  simp only [Finset.mem_Ico]
  exact h

/-! ### R12. `Nat.div_eq_iff` · `0 < b → (x / b = I ↔ I * b ≤ x ∧ x ≤ I * b + b - 1)` · goal -/
example (x b I : ℕ) (hb : 0 < b) (P : Prop → Prop) (h : P (I * b ≤ x ∧ x ≤ I * b + b - 1)) :
    P (x / b = I) := by
  rw [Nat.div_eq_iff hb]
  exact h

/-! ### R13. `omega` · closes linear ℕ/ℤ arithmetic, with `∧`, `↔` and `=` between the facts
A product of two variables (`I * b`) or a quotient by a variable (`x / b`) is one unknown number to
it, so `omega` matches `x / b` in a hypothesis with `x / b` in the goal. -/
example (x b I : ℕ) (hb : 0 < b) : (I * b ≤ x ∧ x < I * b + b) ↔ (I * b ≤ x ∧ x ≤ I * b + b - 1) := by
  omega

/-! ### R14. `Nat.div_lt_div_of_lt_of_dvd` · `b ∣ n → x < n → x / b < n / b` · context gains it -/
example (x n b : ℕ) (hbn : b ∣ n) (hx : x < n) (G : Prop) (g : x / b < n / b → G) : G := by
  have h := Nat.div_lt_div_of_lt_of_dvd hbn hx
  exact g h

/-! ## Sets of triples: equality by membership -/

/-! ### R15. `ext ⟨x, y, z⟩` (lemma `Finset.ext`) · goal `s = t` → membership of one triple
The pattern names the three parts of a triple `(x, y, z) = (x, (y, z))`. -/
example (s t : Finset (ℕ × ℕ × ℕ)) (h : ∀ x y z, (x, y, z) ∈ s ↔ (x, y, z) ∈ t) : s = t := by
  ext ⟨x, y, z⟩
  exact h x y z

/-! ### R16. `Finset.mem_filter` · goal: `a ∈ s.filter p` → `a ∈ s ∧ p a` -/
example (s : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] (a : ℕ) (P : Prop → Prop)
    (h : P (a ∈ s ∧ p a)) : P (a ∈ s.filter p) := by
  simp only [Finset.mem_filter]
  exact h

/-! ### R17. `Finset.mem_range` · goal: `x ∈ Finset.range m` → `x < m` -/
example (x m : ℕ) (P : Prop → Prop) (h : P (x < m)) : P (x ∈ Finset.range m) := by
  simp only [Finset.mem_range]
  exact h

/-! ### R18. `Finset.mem_singleton` · goal: `x ∈ {a}` → `x = a` -/
example (x a : ℕ) (P : Prop → Prop) (h : P (x = a)) : P (x ∈ ({a} : Finset ℕ)) := by
  simp only [Finset.mem_singleton]
  exact h

/-! ### R19. `Finset.card_singleton` · goal: `({a} : Finset α).card` → `1` -/
example {α : Type} (a : α) (P : ℕ → Prop) (h : P 1) : P ({a} : Finset α).card := by
  rw [Finset.card_singleton]
  exact h

/-! ## Taking a definition apart, and dividing back -/

/-! ### R20. `obtain ⟨h1, h2, -⟩ := h` · context: `h` (an `∧` of three facts) → its parts
It sees through a definition whose body is an `∧`. `-` drops a part you do not need. -/
def Usable (d m : ℕ) : Prop := 0 < d ∧ d ∣ m ∧ d ≤ 8

example (d m : ℕ) (G : Prop) (h : Usable d m) (g : 0 < d → d ∣ m → G) : G := by
  obtain ⟨h1, h2, -⟩ := h
  exact g h1 h2

/-! ### R21. `Nat.eq_div_of_mul_eq_left` · `d ≠ 0 → T * d = N → T = N / d` · context gains it
Undoes a "multiplied out" equation. The `d ≠ 0` can be `(by omega)` when `0 < d` is in context. -/
example (T N d : ℕ) (hd : 0 < d) (hT : T * d = N) (G : Prop) (g : T = N / d → G) : G := by
  have h := Nat.eq_div_of_mul_eq_left (by omega) hT
  exact g h

/-! ### R22. `Nat.add_mul_div_right` · `0 < d → (x + y * d) / d = x / d + y` · in a hypothesis
`rw [lemma] at h` rewrites `h` instead of the goal. The product must be written `y * d`. -/
example (x y d T : ℕ) (hd : 0 < d) (h : T = (x + y * d) / d) (G : Prop) (g : T = x / d + y → G) :
    G := by
  rw [Nat.add_mul_div_right _ _ hd] at h
  exact g h

/-! ### R23. `Nat.div_le_div_left` · `c ≤ d → 0 < c → a / d ≤ a / c` · context gains it
A larger divisor gives a smaller quotient. Name the numerator: `(a := …)`. -/
example (a c d : ℕ) (hcd : c ≤ d) (hc : 0 < c) (G : Prop) (g : a / d ≤ a / c → G) : G := by
  have h := Nat.div_le_div_left (a := a) hcd hc
  exact g h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Part 1's counting on a vector cut into segments of `b` words: R1, then
`simp only` with R3–R7, then R8 and `ring`. The segments of a length-`b * q` vector cover it. -/
example (b m : ℕ) (hb : 0 < b) (hbm : b ∣ m) :
    (∑ I ∈ Finset.range (m / b), (Finset.Ico (I * b) (I * b + b)).card) = m := by
  obtain ⟨q, rfl⟩ := hbm
  simp only [Nat.card_Ico, Nat.add_sub_cancel_left, Finset.sum_const, Finset.card_range,
    smul_eq_mul]
  rw [Nat.mul_div_cancel_left q hb]
  ring

/-! ### W2. The 1-D segment test: R11, R12, then R13 -/
example (b x I : ℕ) (hb : 0 < b) : x ∈ Finset.Ico (I * b) (I * b + b) ↔ x / b = I := by
  simp only [Finset.mem_Ico]
  rw [Nat.div_eq_iff hb]
  omega

/-! ### W3. A filtered grid is a product: `ext` on pairs, `simp only` with R16, R10, R17, R18,
then R13. Then count a set known to equal that product: `rw [e]`, then R2, R19, R6. -/
example : (Finset.range 4 ×ˢ Finset.range 3).filter (fun t => t.1 = 2) = {2} ×ˢ Finset.range 3 := by
  ext ⟨x, y⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_singleton]
  omega

example (s : Finset (ℕ × ℕ)) (e : s = {2} ×ˢ Finset.range 3) : s.card = 3 := by
  rw [e]
  rw [Finset.card_product, Finset.card_singleton, Finset.card_range]

/-! ### W4. A cost of the form `60 / d + 7`, from a multiplied-out equation: R21, R22.
Then a bigger divisor costs less: R23 and R13. -/
example (T d : ℕ) (hd : 0 < d) (hT : T * d = 60 + 7 * d) : T = 60 / d + 7 := by
  have h := Nat.eq_div_of_mul_eq_left (by omega) hT
  rw [Nat.add_mul_div_right _ _ hd] at h
  exact h

example (c d : ℕ) (hcd : c ≤ d) (hc : 0 < c) : 60 / d + 7 ≤ 60 / c + 7 := by
  have h := Nat.div_le_div_left (a := 60) hcd hc
  omega

end M321Guide
