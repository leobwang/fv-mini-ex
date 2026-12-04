/- Guide for M263 (Max-subtracted softmax and log-sum-exp).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a ratio of two exponentials,
a single positive number under `log`, a min instead of a max, a bound of 2 instead of 1, `a - log S`).
Assumed: Lean basics (E001–E033) and E151 (softmax); `linarith` and `positivity` are R22 and R6.
-/
import Mathlib

open Finset Real

namespace M263Guide

/-! # Part R · Reference entries -/

/-! ## Shifting every score: a common factor -/

/-- `nrm f` rescales a vector of scores so that its entries sum to `1` (when the total is not `0`). -/
noncomputable def nrm {ι : Type} [Fintype ι] (f : ι → ℝ) : ι → ℝ :=
  fun i => f i / ∑ j, f j

/-! ### R1. `unfold nrm` · goal: the name → its body; an argument `fun …` stays unapplied
`unfold` applies the body's `fun i` to its argument, but a `(fun j => …) i` coming from the argument
itself is left as it is. It means `f i + c`; `simp only [...]` (R2) and `linarith` (R22) see through it. -/
example {ι : Type} [Fintype ι] (f : ι → ℝ) (c : ℝ) (i : ι) (P : ℝ → Prop)
    (h : P ((fun j => f j + c) i / ∑ j, (fun j => f j + c) j)) : P (nrm (fun j => f j + c) i) := by
  unfold nrm
  exact h

/-! ### R2. `simp only [Real.exp_sub]` · goal: every `exp (a - b)` → `exp a / exp b`, under `∑` too
`Real.exp_sub : rexp (x - y) = rexp x / rexp y`. `rw` cannot rewrite under the binder `∑ j`;
`simp only` can, and it also applies `(fun i => …) j` to `j` first. -/
example {ι : Type} [Fintype ι] (f : ι → ℝ) (c : ℝ) (P : ℝ → Prop)
    (h : P (∑ j, exp (f j) / exp c)) : P (∑ j, exp ((fun i => f i - c) j)) := by
  simp only [Real.exp_sub]
  exact h

/-! ### R3. `rw [← Finset.sum_div]` · goal: `∑ i, f i / c` → `(∑ i, f i) / c`
`Finset.sum_div : (∑ i ∈ s, f i) / a = ∑ i ∈ s, f i / a`; `←` uses it right to left. -/
example {ι : Type} [Fintype ι] (f : ι → ℝ) (c : ℝ) (P : ℝ → Prop) (h : P ((∑ i, f i) / c)) :
    P (∑ i, f i / c) := by
  rw [← Finset.sum_div]
  exact h

/-! ### R4. `have h := (Real.exp_pos a).ne'` · context gains `h : rexp a ≠ 0`
`Real.exp_pos a : 0 < rexp a`. `.ne'` turns `0 < b` into `b ≠ 0`; `.le` turns it into `0 ≤ b`. -/
example (a : ℝ) (G : Prop) (g : exp a ≠ 0 → G) : G := by
  have h := (Real.exp_pos a).ne'
  exact g h

/-! ### R5. `rw [div_div_div_cancel_right₀ h]` · goal: `a / c / (b / c)` → `a / b`, given `h : c ≠ 0`
`div_div_div_cancel_right₀ : c ≠ 0 → a / c / (b / c) = a / b`. -/
example (a b c : ℝ) (h : c ≠ 0) (P : ℝ → Prop) (hP : P (a / b)) : P (a / c / (b / c)) := by
  rw [div_div_div_cancel_right₀ h]
  exact hP

/-! ### R6. `positivity` · closes `0 < ∑ j, exp (…)` over a nonempty index type `Fin (m + 1)` -/
example {m : ℕ} (y : Fin (m + 1) → ℝ) (c : ℝ) : 0 < ∑ j, exp (y j - c) := by
  positivity

/-! ### R7. `rw [Real.log_div hx hy]` · goal: `log (x / y)` → `log x - log y`
`Real.log_div : x ≠ 0 → y ≠ 0 → log (x / y) = log x - log y`. Lean's `log 0 = 0`, so both
hypotheses are needed. -/
example (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) (P : ℝ → Prop) (h : P (log x - log y)) :
    P (log (x / y)) := by
  rw [Real.log_div hx hy]
  exact h

/-! ### R8. `rw [Real.log_exp]` · goal: `log (exp a)` → `a` -/
example (a : ℝ) (P : ℝ → Prop) (h : P a) : P (log (exp a)) := by
  rw [Real.log_exp]
  exact h

/-! ## The maximum `univ.sup' univ_nonempty f` -/

/-! ### R9. `rw [Real.exp_le_one_iff]` · goal: `exp a ≤ 1` → `a ≤ 0` -/
example (a : ℝ) (h : a ≤ 0) : exp a ≤ 1 := by
  rw [Real.exp_le_one_iff]
  exact h

/-! ### R10. `rw [sub_nonpos]` · goal: `a - b ≤ 0` → `a ≤ b` -/
example (a b : ℝ) (h : a ≤ b) : a - b ≤ 0 := by
  rw [sub_nonpos]
  exact h

/-! ### R11. `exact Finset.le_sup' f (Finset.mem_univ i)` · closes `f i ≤ univ.sup' ⋯ f`
`Finset.le_sup' f : b ∈ s → f b ≤ s.sup' ⋯ f`: every entry is at most the max.
`Finset.mem_univ i : i ∈ univ`. The `⋯` is the proof that `univ` is nonempty. -/
example {m : ℕ} (f : Fin (m + 1) → ℝ) (i : Fin (m + 1)) : f i ≤ univ.sup' univ_nonempty f := by
  exact Finset.le_sup' f (Finset.mem_univ i)

/-! ### R12. `obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup' univ_nonempty f` · context gains the
index `k` where the max is attained
`Finset.exists_mem_eq_sup' H f : ∃ i ∈ s, s.sup' H f = f i`. The `-` drops `k ∈ univ`. -/
example {m : ℕ} (f : Fin (m + 1) → ℝ) (G : Prop)
    (g : ∀ k, univ.sup' univ_nonempty f = f k → G) : G := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup' univ_nonempty f
  exact g k hk

/-! ### R13. `have h := Finset.single_le_sum hg (Finset.mem_univ k)` · context gains `g k ≤ ∑ j, g j`
`Finset.single_le_sum : (∀ i ∈ s, 0 ≤ f i) → a ∈ s → f a ≤ ∑ x ∈ s, f x`: one term of a sum of
nonnegative terms is at most the sum. For exponentials, `hg` is `fun j _ => (Real.exp_pos (…)).le`. -/
example {m : ℕ} (g : Fin (m + 1) → ℝ) (hg : ∀ j ∈ univ, 0 ≤ g j) (k : Fin (m + 1)) (G : Prop)
    (t : g k ≤ ∑ j, g j → G) : G := by
  have h := Finset.single_le_sum hg (Finset.mem_univ k)
  exact t h

/-! ### R14. `rw [hk] at h ⊢` · rewrites in the hypothesis `h` and in the goal -/
example (a b : ℝ) (P Q : ℝ → Prop) (hk : a = b) (h : P a) (t : P b → Q b) : Q a := by
  rw [hk] at h ⊢
  exact t h

/-! ### R15. `rw [sub_self, Real.exp_zero] at h` · in `h`: `exp (a - a)` → `exp 0` → `1`
`sub_self a : a - a = 0`; `Real.exp_zero : rexp 0 = 1`. -/
example (a S : ℝ) (h : exp (a - a) ≤ S) : 1 ≤ S := by
  rw [sub_self] at h
  rw [Real.exp_zero] at h
  exact h

/-! ### R16. `have h := Finset.sum_le_sum (fun j (_ : j ∈ univ) => hle j)` · context gains the
termwise bound summed
`Finset.sum_le_sum : (∀ i ∈ s, f i ≤ g i) → s.sum f ≤ s.sum g`. Writing `(_ : j ∈ univ)` tells Lean
which finset `s` is. -/
example {m : ℕ} (g : Fin (m + 1) → ℝ) (hle : ∀ j, g j ≤ 1) (G : Prop)
    (t : ∑ j, g j ≤ ∑ _j : Fin (m + 1), (1 : ℝ) → G) : G := by
  have h := Finset.sum_le_sum (fun j (_ : j ∈ univ) => hle j)
  exact t h

/-! ### R17. `simp at h` · in `h`: `∑ j : Fin (m + 1), 1` → `↑m + 1`
`simp` counts the terms (`Finset.sum_const`, `Finset.card_univ`, `Fintype.card_fin`) and casts. -/
example {m : ℕ} (S : ℝ) (h : S ≤ ∑ _j : Fin (m + 1), (1 : ℝ)) : S ≤ m + 1 := by
  simp at h
  exact h

/-! ## Logs and the final inequalities -/

/-! ### R18. `obtain ⟨-, hb, hc⟩ := h` · context: `h : A ∧ B ∧ C` → `hb : B`, `hc : C` (`-` drops `A`) -/
example (A B C G : Prop) (h : A ∧ B ∧ C) (g : B → C → G) : G := by
  obtain ⟨-, hb, hc⟩ := h
  exact g hb hc

/-! ### R19. `rw [hF a]` · goal: `F` → `a + G a`, for `hF : ∀ c, F = c + G c`
A theorem `∀ c, …` is rewritten with after choosing `c`: `rw [hF a]` uses the instance `c := a`. -/
example (F a : ℝ) (G : ℝ → ℝ) (hF : ∀ c, F = c + G c) (P : ℝ → Prop) (h : P (a + G a)) : P F := by
  rw [hF a]
  exact h

/-! ### R20. `have h := Real.log_nonneg hx` · context gains `0 ≤ log x`, from `hx : 1 ≤ x` -/
example (x : ℝ) (hx : 1 ≤ x) (G : Prop) (g : 0 ≤ log x → G) : G := by
  have h := Real.log_nonneg hx
  exact g h

/-! ### R21. `have h := Real.log_le_log hx hxy` · context gains `log x ≤ log y`
`Real.log_le_log : 0 < x → x ≤ y → log x ≤ log y` (log is monotone on positives). Write
`(by positivity)` for `hx` when `x` is a sum of exponentials. -/
example (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) (G : Prop) (g : log x ≤ log y → G) : G := by
  have h := Real.log_le_log hx hxy
  exact g h

/-! ### R22. `linarith` · closes a linear (in)equality that follows from hypotheses
It treats `log (…)`, `exp (…)` and `univ.sup' ⋯ f` as unknowns, and adds and scales hypotheses.
Two unknowns that differ only by an unapplied `(fun i => …) j` count as the same one: below, the
goal's `(fun i => f i - c) j` is matched with `h`'s `f j - c`, with no `simp` step first. -/
example {ι : Type} [Fintype ι] (f : ι → ℝ) (c M L : ℝ) (h : L ≤ log (∑ j, exp (f j - c))) :
    M + L ≤ M + log (∑ j, exp ((fun i => f i - c) j)) := by
  linarith

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A common shift cancels in a ratio of exponentials: R2, R4 → R5 -/
example (a b : ℝ) : exp (a - 2) / exp (b - 2) = exp a / exp b := by
  simp only [Real.exp_sub]
  rw [div_div_div_cancel_right₀ (Real.exp_pos 2).ne']

/-! ### W2. A shift by 2 inside a sum becomes one common divisor: R2, R3 -/
example {m : ℕ} (y : Fin (m + 1) → ℝ) : ∑ j, exp (y j - 2) = (∑ j, exp (y j)) / exp 2 := by
  simp only [Real.exp_sub]
  rw [← Finset.sum_div]

/-! ### W3. Dividing a positive number by `exp 2` subtracts 2 from its log: R4 → R7, R8, then `ring` -/
example (y : ℝ) (hy : 0 < y) : log (y / exp 2) + 2 = log y := by
  rw [Real.log_div hy.ne' (Real.exp_pos 2).ne']
  rw [Real.log_exp]
  ring

/-! ### W4. The same chain for the MIN over a nonempty finset `s`: R9 → R10, then
`Finset.inf'_le f : b ∈ s → s.inf' ⋯ f ≤ f b` (the min is at most every entry) in place of R11 -/
example (s : Finset ℕ) (hs : s.Nonempty) (f : ℕ → ℝ) (i : ℕ) (hi : i ∈ s) :
    exp (s.inf' hs f - f i) ≤ 1 := by
  rw [Real.exp_le_one_iff]
  rw [sub_nonpos]
  exact Finset.inf'_le f hi

/-! ### W5. The max of nonnegative scores is at most their sum: R12, R13, R14 -/
example {m : ℕ} (f : Fin (m + 1) → ℝ) (hf : ∀ j ∈ univ, 0 ≤ f j) :
    univ.sup' univ_nonempty f ≤ ∑ j, f j := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup' univ_nonempty f
  have h := Finset.single_le_sum hf (Finset.mem_univ k)
  rw [hk]
  exact h

/-! ### W6. Termwise `≤ 2`, so the sum is `≤ 2 (m + 1)`: R16, R17 -/
example {m : ℕ} (g : Fin (m + 1) → ℝ) (hle : ∀ j, g j ≤ 2) : ∑ j, g j ≤ 2 * (m + 1) := by
  have h := Finset.sum_le_sum (fun j (_ : j ∈ univ) => hle j)
  simp at h
  linarith

/-! ### W7. Two-sided bound on `a - log S` from `1 ≤ S ≤ m + 1`: R21, R20, each with R22 -/
example {m : ℕ} (a S : ℝ) (hlo : 1 ≤ S) (hhi : S ≤ m + 1) :
    a - log (m + 1) ≤ a - log S ∧ a - log S ≤ a := by
  constructor
  · have h := Real.log_le_log (by linarith) hhi
    linarith
  · have h := Real.log_nonneg hlo
    linarith

end M263Guide
