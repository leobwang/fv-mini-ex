/- Guide for H159 (The perceptron makes at most R²/γ² mistakes).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
`G` is any goal: an entry that only adds a hypothesis passes it on with `g : … → G`.
Part W: worked combinations on objects that are NOT the exercise's (a walk on ℝ that climbs by
steps from a set, a vector of norm 2 instead of 1, `n² ≤ n * b` instead of a product with γ).
Assumed: Lean basics (E001–E033), `rcases` (E006), `subst` (E050), `linarith` (E035), `positivity`
(E037), `push_cast`/`exact_mod_cast` (E063), induction on an inductive `Prop` (M004, M005).
-/
import Mathlib

open scoped InnerProductSpace

namespace H159Guide

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! # Part R · Reference entries -/

/-! ## Induction on a run -/

/-- `Climb S a n`: starting at height `0`, after `n` steps from the set `S` the walker is at height `a`.
Each step may use any `s ∈ S`, in any order. -/
inductive Climb (S : Set ℝ) : ℝ → ℕ → Prop
  | ground : Climb S 0 0
  | up {a : ℝ} {n : ℕ} {s : ℝ} : Climb S a n → s ∈ S → Climb S (a + s) (n + 1)

/-! ### R1. `induction h` (`h : Climb S a n`) · goal list: one goal per constructor; context: the step's parts
The `up` goal has the earlier run `hc`, its premise `hs` and the induction hypothesis `ih` for the earlier
run. Lean names the implicit `a n s` and the premises `a✝ …` (inaccessible); `rename_i` names them, or
write `induction h with | ground => … | @up a n s hc hs ih => …` (the `@` names the implicit ones too). -/
example (S : Set ℝ) (P : ℝ → ℕ → Prop) (h0 : P 0 0)
    (hstep : ∀ a n s, P a n → s ∈ S → P (a + s) (n + 1)) {a : ℝ} {n : ℕ} (h : Climb S a n) :
    P a n := by
  induction h
  · exact h0
  rename_i a n s hc hs ih
  exact hstep a n s ih hs

/-! ### R2. `simp` · closes the start case: `inner_zero_right`, `norm_zero`, `zero_pow`, `zero_mul`
`↑0` is `((0 : ℕ) : ℝ)`, which `simp` turns into `0` (`CharP.cast_eq_zero`). It then turns `⟪x, 0⟫_ℝ`,
`‖0‖ ^ 2` and `0 * r` into `0` and closes `0 ≤ 0`. -/
example (x : E) (r : ℝ) : ((0 : ℕ) : ℝ) * r ≤ ⟪x, 0⟫_ℝ := by
  simp

example (r : ℝ) : ‖(0 : E)‖ ^ 2 ≤ ((0 : ℕ) : ℝ) * r ^ 2 := by
  simp

/-! ## Inner products and norms -/

/-! ### R3. `rw [inner_add_right]` · goal: `⟪x, y + z⟫_ℝ` → `⟪x, y⟫_ℝ + ⟪x, z⟫_ℝ`
`inner_add_right : ⟪x, y + z⟫_𝕜 = ⟪x, y⟫_𝕜 + ⟪x, z⟫_𝕜` (here `𝕜 = ℝ`). -/
example (x y z : E) (P : ℝ → Prop) (h : P (⟪x, y⟫_ℝ + ⟪x, z⟫_ℝ)) : P ⟪x, y + z⟫_ℝ := by
  rw [inner_add_right]
  exact h

/-! ### R4. `rw [real_inner_smul_right]` · goal: `⟪x, r • y⟫_ℝ` → `r * ⟪x, y⟫_ℝ` -/
example (x y : E) (r : ℝ) (P : ℝ → Prop) (h : P (r * ⟪x, y⟫_ℝ)) : P ⟪x, r • y⟫_ℝ := by
  rw [real_inner_smul_right]
  exact h

/-! ### R5. `have hb := hS s hs` · context gains the instance of a `∀ s ∈ S, …` hypothesis at `s`
`hS : ∀ s ∈ S, Q s` is a function: give it the point `s` and the proof `hs : s ∈ S`. -/
example (S : Set ℝ) (Q : ℝ → Prop) (hS : ∀ s ∈ S, Q s) (s : ℝ) (hs : s ∈ S) (G : Prop)
    (g : Q s → G) : G := by
  have hb := hS s hs
  exact g hb

/-! ### R6. `push_cast` · goal: `↑(n + 1)` → `↑n + 1` (the cast of a sum → a sum of casts) -/
example (n : ℕ) (r : ℝ) (P : ℝ → Prop) (h : P ((↑n + 1) * r)) : P (↑(n + 1) * r) := by
  push_cast
  exact h

/-! ### R7. `linarith` · closes a linear (in)equality from the hypotheses, after multiplying out
It expands products first, so `(↑n + 1) * r` is `↑n * r + r` and `(c * r) ^ 2` is `c * (c * r ^ 2)`:
each product of unknowns (`↑n * r`, `c ^ 2 * r ^ 2`) then counts as one unknown. It does not unfold
definitions and does not multiply two hypotheses together. -/
example (n : ℕ) (r a b : ℝ) (h1 : ↑n * r ≤ a) (h2 : r ≤ b) : (↑n + 1) * r ≤ a + b := by
  linarith

example (c r b : ℝ) (h : (c * r) ^ 2 ≤ c * b) : c * (c * r ^ 2) ≤ c * b := by
  linarith

/-! ### R8. `rcases h with h | h` · goal list: `h : A ∨ B` → one goal with `h : A`, one with `h : B` -/
example (A B : Prop) (G : Prop) (h : A ∨ B) (ga : A → G) (gb : B → G) : G := by
  rcases h with h | h
  · exact ga h
  · exact gb h

/-! ### R9. `simp [h]` · closes `‖r‖ = 1` when `h : r = 1` or `h : r = -1`
`simp` substitutes `h`, then `norm_neg : ‖-a‖ = ‖a‖` and `norm_one : ‖1‖ = 1` finish. -/
example (r : ℝ) (h : r = -1) : ‖r‖ = 1 := by
  simp [h]

/-! ### R10. `pow_le_pow_left₀ ha hab n` · a term: `0 ≤ a → a ≤ b → a ^ n ≤ b ^ n`
For a norm, `norm_nonneg x : 0 ≤ ‖x‖` gives `ha`. -/
example (x : E) (b : ℝ) (hb : ‖x‖ ≤ b) (G : Prop) (g : ‖x‖ ^ 2 ≤ b ^ 2 → G) : G := by
  have h := pow_le_pow_left₀ (norm_nonneg x) hb 2
  exact g h

/-! ### R11. `rw [norm_add_sq_real]` · goal: `‖x + y‖ ^ 2` → `‖x‖ ^ 2 + 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2` -/
example (x y : E) (P : ℝ → Prop) (h : P (‖x‖ ^ 2 + 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2)) : P (‖x + y‖ ^ 2) := by
  rw [norm_add_sq_real]
  exact h

/-! ### R12. `rw [norm_smul]` · goal: `‖r • x‖` → `‖r‖ * ‖x‖`
For a real `r`, `‖r‖` is `|r|`; with a fact `hr : ‖r‖ = 1`, `rw [hr, one_mul]` leaves `‖x‖`. -/
example (x : E) (r : ℝ) (P : ℝ → Prop) (h : P (‖r‖ * ‖x‖)) : P ‖r • x‖ := by
  rw [norm_smul]
  exact h

/-! ### R13. `real_inner_le_norm x y` · a term: `⟪x, y⟫_ℝ ≤ ‖x‖ * ‖y‖` (Cauchy–Schwarz) -/
example (x y : E) (G : Prop) (g : ⟪x, y⟫_ℝ ≤ ‖x‖ * ‖y‖ → G) : G := by
  have hcs := real_inner_le_norm x y
  exact g hcs

/-! ### R14. `rw [hx, one_mul] at h` · context: rewrite inside the hypothesis `h`, not the goal
`one_mul : 1 * a = a`. `at h ⊢` rewrites both. -/
example (x y : E) (hx : ‖x‖ = 1) (h : ⟪x, y⟫_ℝ ≤ ‖x‖ * ‖y‖) (G : Prop) (g : ⟪x, y⟫_ℝ ≤ ‖y‖ → G) :
    G := by
  rw [hx, one_mul] at h
  exact g h

/-! ## Dividing by a natural number that may be zero -/

/-! ### R15. `rcases Nat.eq_zero_or_pos n with hn | hn` · goal list: the case `n = 0` and the case `n > 0`
`Nat.eq_zero_or_pos n : n = 0 ∨ n > 0`, and `n > 0` is notation for `0 < n`. -/
example (n : ℕ) (P : ℕ → Prop) (h0 : P 0) (hpos : 0 < n → P n) : P n := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · rw [hn]
    exact h0
  · exact hpos hn

/-! ### R16. `subst hn` (`hn : n = 0`) · context and goal: every `n` becomes `0`, and `n` disappears -/
example (n : ℕ) (r : ℝ) (hn : n = 0) (P : ℝ → Prop) (h : P (((0 : ℕ) : ℝ) * r)) : P (↑n * r) := by
  subst hn
  exact h

/-! ### R17. `simp` · goal: `↑0 * a ≤ b` → `0 ≤ b` (`CharP.cast_eq_zero`, `zero_mul`); it does not close `0 ≤ b ^ 2` -/
example (a b : ℝ) : ((0 : ℕ) : ℝ) * a ≤ b ^ 2 := by
  simp
  positivity

/-! ### R18. `positivity` · closes `0 ≤ e` / `0 < e` built from squares, casts, products and atoms
An atom such as `r` counts as positive when a hypothesis `hr : 0 < r` is in the context. -/
example (b : ℝ) : 0 ≤ b ^ 2 := by
  positivity

example (n : ℕ) (r : ℝ) (hr : 0 < r) : 0 ≤ (n : ℝ) * r := by
  positivity

/-! ### R19. `exact_mod_cast hn` · closes `(0 : ℝ) < ↑n` from `hn : n > 0` in ℕ -/
example (n : ℕ) (hn : n > 0) (G : Prop) (g : (0 : ℝ) < n → G) : G := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  exact g hn'

/-! ### R20. `apply le_of_mul_le_mul_left _ hc` · goal: `a ≤ b` → `c * a ≤ c * b`, given `hc : 0 < c`
`le_of_mul_le_mul_left : a * b ≤ a * c → 0 < a → b ≤ c`. The `_` is the goal that remains. -/
example (a b c : ℝ) (hc : 0 < c) (h : c * a ≤ c * b) : a ≤ b := by
  apply le_of_mul_le_mul_left _ hc
  exact h

/-! ### R21. `nlinarith` · closes a goal that needs a product of two facts (here `0 < a` times the negated goal)
It multiplies pairs of hypotheses (and the negated goal) and adds squares such as `b ^ 2 ≥ 0`, then
runs `linarith`. It finds the division in W4 and in Part 4 of the cheatsheet in one step. -/
example (a b : ℝ) (ha : 0 < a) (h : a * a ≤ a * b) : a ≤ b := by
  nlinarith

/-! ### R22. `h1.trans h2` (`le_trans`) · a term: `a ≤ b` and `b ≤ c` give `a ≤ c` -/
example (a b c : ℝ) (h1 : a ≤ b) (h2 : b ≤ c) (G : Prop) (g : a ≤ c → G) : G := by
  have h := h1.trans h2
  exact g h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Rule induction with `with`: a walk with steps of size at most `B` is below `n * B`
R1 (the `with` form), R2-style `simp`, R5, R6, R7. -/
example (S : Set ℝ) (B : ℝ) (hS : ∀ s ∈ S, s ≤ B) {a : ℝ} {n : ℕ} (h : Climb S a n) :
    a ≤ n * B := by
  induction h with
  | ground => simp
  | @up a n s hc hs ih =>
    have hb := hS s hs
    push_cast
    linarith

/-! ### W2. Cauchy–Schwarz against a vector of norm 2: R13, R14 -/
example (x y : E) (hx : ‖x‖ = 2) : ⟪x, y⟫_ℝ ≤ 2 * ‖y‖ := by
  have hcs := real_inner_le_norm x y
  rw [hx] at hcs
  exact hcs

/-! ### W3. Expanding a squared norm of `x + 2 • y`: R11, R4, R12 -/
example (x y : E) : ‖x + (2 : ℝ) • y‖ ^ 2 = ‖x‖ ^ 2 + 4 * ⟪x, y⟫_ℝ + 4 * ‖y‖ ^ 2 := by
  rw [norm_add_sq_real]
  rw [real_inner_smul_right, norm_smul]
  simp
  ring

/-! ### W4. Divide `↑n ^ 2 ≤ ↑n * b` by `↑n`, with the case `n = 0` apart: R15, R16, R17, R19, R20, R7
The second proof is the R21 shortcut: `nlinarith` does the case analysis and the division at once. -/
example (n : ℕ) (b : ℝ) (hb : 0 ≤ b) (h : (n : ℝ) ^ 2 ≤ n * b) : (n : ℝ) ≤ b := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp
    exact hb
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    apply le_of_mul_le_mul_left _ hn'
    linarith

example (n : ℕ) (b : ℝ) (hb : 0 ≤ b) (h : (n : ℝ) ^ 2 ≤ n * b) : (n : ℝ) ≤ b := by
  nlinarith

end H159Guide
