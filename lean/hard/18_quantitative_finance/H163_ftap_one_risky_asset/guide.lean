/- Guide for H163 (Fundamental theorem for one risky asset over n states).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
The guide's own objects, which are NOT the exercise's:
  `IsWeights w`      the weights `w x` are all positive and add up to 1;
  `Bargain c v`      a deal that costs `c` now and pays `v x` later in case `x` is free money;
  `NoBargain c v`    no choice `a` makes the deal (`c a`, `v a`) a bargain.
Part W: worked combinations on these objects and on plain sums.
Assumed: Lean basics (E001–E033); E156 (the one-period market of topic 18: `Market`, `cost`,
`value`, `IsArbitrage`, `NoArbitrage`); and M277 (building an arbitrage by contradiction). M281 is
the two-state case of this theorem; it is not needed.
-/
import Mathlib

namespace H163Guide

/-- The weights `w x` are all positive and add up to 1. -/
def IsWeights {ι : Type} [Fintype ι] (w : ι → ℝ) : Prop :=
  (∀ x, 0 < w x) ∧ ∑ x, w x = 1

/-- A deal that costs `c` now and pays `v x` later in case `x`: it never costs anything, never
pays a negative amount, and is strictly good somewhere. -/
def Bargain {ι : Type} (c : ℝ) (v : ι → ℝ) : Prop :=
  c ≤ 0 ∧ (∀ x, 0 ≤ v x) ∧ (c < 0 ∨ ∃ x, 0 < v x)

/-- No choice `a` turns the deal into a bargain. -/
def NoBargain {α ι : Type} (c : α → ℝ) (v : α → ι → ℝ) : Prop :=
  ∀ a, ¬ Bargain (c a) (v a)

/-! # Part R · Reference entries -/

/-! ## Sums over `Fin 2` and two-entry vectors -/

/-! ### R1. `Fin.sum_univ_two` · goal: a sum over `Fin 2` → two terms -/
example (f : Fin 2 → ℝ) (P : ℝ → Prop) (h : P (f 0 + f 1)) : P (∑ i, f i) := by
  rw [Fin.sum_univ_two]
  exact h

/-! ### R2. Entries of `![a, b]` (`Matrix.cons_val_zero`, `Matrix.cons_val_one`) · goal
`simp` evaluates them by itself. -/
example {α : Type} (a b : α) (P : α → α → Prop) (h : P a b) : P (![a, b] 0) (![a, b] 1) := by
  simp
  exact h

/-! ## Rewriting inside a sum -/

/-! ### R3. `simp only [h]` with `h : ∀ x, f x = g x` · goal: every term of the sum is rewritten
`rw [h]` fails here: `x` is bound by the `∑`, and `rw` cannot rewrite under a binder. -/
example {ι : Type} [Fintype ι] (f g : ι → ℝ) (hfg : ∀ x, f x = g x) (P : ℝ → Prop)
    (h : P (∑ x, g x)) : P (∑ x, f x) := by
  simp only [hfg]
  exact h

/-! ### R4. `Finset.sum_add_distrib` · goal: a sum of sums → a sum of two sums -/
example {ι : Type} [Fintype ι] (f g : ι → ℝ) (P : ℝ → Prop) (h : P (∑ x, f x + ∑ x, g x)) :
    P (∑ x, (f x + g x)) := by
  rw [Finset.sum_add_distrib]
  exact h

/-! ### R5. `Finset.mul_sum` · `a * ∑ x, f x = ∑ x, a * f x`; right to left: pull `a` out -/
example {ι : Type} [Fintype ι] (a : ℝ) (f : ι → ℝ) (P : ℝ → Prop) (h : P (a * ∑ x, f x)) :
    P (∑ x, a * f x) := by
  rw [← Finset.mul_sum]
  exact h

/-! ## Unpacking definitions -/

/-! ### R6. `obtain ⟨h1, h2⟩ := hw` · context: a `def` that is a conjunction → its parts
`obtain` sees through the `def`. -/
example {ι : Type} [Fintype ι] (w : ι → ℝ) (hw : IsWeights w) (G : Prop)
    (h : (∀ x, 0 < w x) → ∑ x, w x = 1 → G) : G := by
  obtain ⟨hpos, h1⟩ := hw
  exact h hpos h1

/-! The same on an `∃`: `obtain ⟨x, hx⟩ := h` names a witness and its fact. -/
example {ι : Type} (f : ι → ℝ) (a : ℝ) (h : ∃ x, f x < a) (G : Prop)
    (hG : ∀ x, f x < a → G) : G := by
  obtain ⟨x, hx⟩ := h
  exact hG x hx

/-! ### R7. `rintro a ⟨hc, hv, hs⟩` · goal `∀ a, ¬(A ∧ B ∧ C)` → context gains `a` and the parts
`¬X` is `X → False`, so the goal becomes `False`. `rintro` sees through `def`s (here `NoBargain`,
`Bargain`). -/
example {α ι : Type} (c : α → ℝ) (v : α → ι → ℝ) (h : ∀ a, c a ≤ 0 → 0 < c a) :
    NoBargain c v := by
  rintro a ⟨hc, hv, hs⟩
  exact absurd (h a hc) (not_lt.2 hc)

/-! ## Signs of sums and products -/

/-! ### R8. `Finset.sum_nonneg` · from `∀ x ∈ s, 0 ≤ f x`, get `0 ≤ ∑ x ∈ s, f x` -/
example {ι : Type} [Fintype ι] (f : ι → ℝ) (hf : ∀ x ∈ Finset.univ, 0 ≤ f x) :
    0 ≤ ∑ x, f x := by
  exact Finset.sum_nonneg hf

/-! ### R9. `Finset.sum_pos'` · terms `≥ 0` and one term `> 0` give a sum `> 0`
Its second argument is `⟨x, Finset.mem_univ x, proof of 0 < f x⟩`. -/
example {ι : Type} [Fintype ι] (f : ι → ℝ) (hf : ∀ x ∈ Finset.univ, 0 ≤ f x) (b : ι)
    (hb : 0 < f b) : 0 < ∑ x, f x := by
  exact Finset.sum_pos' hf ⟨b, Finset.mem_univ b, hb⟩

/-! ### R10. `mul_nonneg`, `mul_pos`, `h.le` · signs of a product
`h.le` turns `h : 0 < a` into `0 ≤ a`. -/
example (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  exact mul_nonneg ha.le hb

example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  exact mul_pos ha hb

/-! ### R11. `rcases h with h1 | ⟨x, hx⟩` · goal list: one goal per side of `h : C ∨ ∃ x, D x` -/
example {ι : Type} (C : Prop) (D : ι → Prop) (G : Prop) (h : C ∨ ∃ x, D x) (h1 : C → G)
    (h2 : ∀ x, D x → G) : G := by
  rcases h with hC | ⟨x, hx⟩
  exact h1 hC
  exact h2 x hx

/-! ### R12. `nlinarith` · closes a goal that needs a product of two hypotheses
Here it multiplies `0 < a` by `c < 0`: `a * c < 0`, against `s = a * c` and `0 ≤ s`. -/
example (a c s : ℝ) (ha : 0 < a) (hc : c < 0) (hs : s = a * c) (h0 : 0 ≤ s) : False := by
  nlinarith

/-! ## Case splits and contradictions -/

/-! ### R13. `by_cases h : p` · goal list: one goal with `h : p`, one with `h : ¬p` -/
example (p G : Prop) (h1 : p → G) (h2 : ¬p → G) : G := by
  by_cases hp : p
  exact h1 hp
  exact h2 hp

/-! ### R14. `push Not at h` · context: moves `¬` inward
`¬∃ x, a < f x` becomes `∀ x, f x ≤ a`. -/
example {ι : Type} (f : ι → ℝ) (a : ℝ) (h : ¬∃ x, a < f x) : ∀ x, f x ≤ a := by
  push Not at h
  exact h

/-! ### R15. `exact Or.inl ⟨ha, hb⟩` (`Or.inr`) · closes `(A ∧ B) ∨ C` by its left (right) side -/
example (A B C : Prop) (ha : A) (hb : B) : (A ∧ B) ∨ C := by
  exact Or.inl ⟨ha, hb⟩

/-! ### R16. `exfalso` · goal `G` → goal `False` -/
example (G : Prop) (h : False) : G := by
  exfalso
  exact h

/-! ### R17. `apply hN a` · goal `False` → goal `Bargain (c a) (v a)`, when `hN : NoBargain c v`
`hN a : ¬Bargain (c a) (v a)` turns a proof of the bargain into `False`. -/
example {α ι : Type} (c : α → ℝ) (v : α → ι → ℝ) (hN : NoBargain c v) (a : α)
    (h : Bargain (c a) (v a)) : False := by
  apply hN a
  exact h

/-! ### R18. `refine ⟨?_, fun x => ?_, Or.inr ⟨b, ?_⟩⟩` · goal `A ∧ (∀ x, B x) ∧ (C ∨ ∃ x, D x)`
→ three goals. `refine` sees through a `def` such as `Bargain`. -/
example {ι : Type} (A C : Prop) (B D : ι → Prop) (b : ι) (ha : A) (hB : ∀ x, B x) (hD : D b) :
    A ∧ (∀ x, B x) ∧ (C ∨ ∃ x, D x) := by
  refine ⟨?_, fun x => ?_, Or.inr ⟨b, ?_⟩⟩
  exacts [ha, hB x, hD]

/-! ### R19. `linarith [h x]` · closes a linear goal; `[h x]` adds an instance of a `∀` -/
example {ι : Type} (f : ι → ℝ) (a : ℝ) (h : ∀ x, f x ≤ a) (x : ι) : f x ≤ a + 1 := by
  linarith [h x]

/-! ### R20. `le_antisymm` · `a ≤ b → b ≤ a → a = b` -/
example (a b : ℝ) (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  exact le_antisymm h1 h2

/-! ## The number of states -/

/-! ### R21. `Fintype.card_pos` · `0 < Fintype.card ι` in `ℕ`, for a nonempty finite `ι`
The type `ι` is an implicit argument: Lean reads it off the goal, so you never write it. -/
example {ι : Type} [Fintype ι] [Nonempty ι] : 0 < Fintype.card ι := by
  exact Fintype.card_pos

/-! ### R22. `exact_mod_cast e` · closes a goal about casts `(↑n : ℝ)` with a fact `e` about `n : ℕ` -/
example (n : ℕ) (hn : 0 < n) : (0 : ℝ) < n := by
  exact_mod_cast hn

/-! ### R23. `div_pos` · `0 < a → 0 < b → 0 < a / b` -/
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  exact div_pos ha hb

/-! ## `if`-weights -/

/-! ### R24. `dsimp only` · goal: `(fun x => e x) b` → `e b` (beta reduction) -/
example (g : ℝ → ℝ) (b : ℝ) (P : ℝ → Prop) (h : P (g b + 1)) : P ((fun x => g x + 1) b) := by
  dsimp only
  exact h

/-! ### R25. `split_ifs` · goal list: one goal per branch of an `if` in the goal
Each goal gets the branch's condition, named `h✝` (write `split_ifs with hx` to name it). -/
example {ι : Type} [DecidableEq ι] (x b : ι) (s : ℝ) (hs : 0 ≤ s) :
    0 ≤ (if x = b then s else 0) := by
  split_ifs
  exact hs
  exact le_refl 0

/-! ### R26. `add_mul` · goal: `(a + b) * c` → `a * c + b * c`
`simp` does **not** use it by itself: name it. -/
example (a b c : ℝ) (P : ℝ → Prop) (h : P (a * c + b * c)) : P ((a + b) * c) := by
  rw [add_mul]
  exact h

/-! ### R27. `Finset.sum_const`, `Finset.card_univ`, `nsmul_eq_mul` · goal: a sum of a constant
→ the number of terms times it. `simp` does all three by itself. -/
example {ι : Type} [Fintype ι] (c : ℝ) (P : ℝ → Prop) (h : P (Fintype.card ι * c)) :
    P (∑ _x : ι, c) := by
  rw [Finset.sum_const]
  rw [Finset.card_univ]
  rw [nsmul_eq_mul]
  exact h

/-! ### R28. `ite_mul`, `Finset.sum_ite_eq'` · goal: a sum where only the term `x = b` survives
`simp` does both, and the `b ∈ Finset.univ` that follows, by itself. -/
example {ι : Type} [Fintype ι] [DecidableEq ι] (b : ι) (s : ℝ) (g : ι → ℝ) (P : ℝ → Prop)
    (h : P (s * g b)) : P (∑ x, (if x = b then s else 0) * g x) := by
  simp
  exact h

/-! ### R29. `field_simp` · goal: multiplies out denominators it can show are nonzero
For `↑(Fintype.card ι)` it needs `[Nonempty ι]`; for a variable `d` it needs `hd : d ≠ 0` in the
context. -/
example {ι : Type} [Fintype ι] [Nonempty ι] (c : ℝ) (P : ℝ → Prop) (h : P c) :
    P (Fintype.card ι * (c / Fintype.card ι)) := by
  field_simp
  exact h

/-! ### R30. `linear_combination h` · closes `L = R` when `L - R` is a constant times `h`'s
`lhs - rhs`, up to `ring` -/
example (a b x y : ℝ) (h : a * x = y - b) : b + a * x = y := by
  linear_combination h

/-! ## Assembling the theorem -/

/-! ### R31. `classical` · every proposition becomes decidable for the rest of the proof
Then an `if x = b then … else …` over any type elaborates, and lemmas asking `[DecidableEq ι]`
apply. -/
example {ι : Type} [Fintype ι] (b : ι) : ∃ f : ι → ℝ, ∑ x, f x = 1 := by
  classical
  exact ⟨fun x => if x = b then 1 else 0, by simp⟩

/-! ### R32. `constructor` on `↔` · goal `A ↔ B` → goals `A → B` (`mp`) and `B → A` (`mpr`) -/
example (A B : Prop) (hab : A → B) (hba : B → A) : A ↔ B := by
  constructor
  exact hab
  exact hba

/-! ### R33. `obtain ⟨m, hm⟩ : ∃ m, Q m := ⟨e, proof⟩` · context gains a name `m` and its fact
Afterwards `m` is an unknown: the goal no longer shows the expression `e`. -/
example (a b : ℝ) (hb : b ≠ 0) (G : Prop) (hG : ∀ m, a = b * m → G) : G := by
  obtain ⟨m, hm⟩ : ∃ m, a = b * m := ⟨a / b, by field_simp⟩
  exact hG m hm

/-! ### R34. `rcases h with ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ | h'` · nested patterns: `∨`, then `∧` of two `∃` -/
example {ι : Type} (A B C : ι → Prop) (G : Prop) (h : ((∃ x, A x) ∧ ∃ y, B y) ∨ ∀ z, C z)
    (h1 : ∀ x y, A x → B y → G) (h2 : (∀ z, C z) → G) : G := by
  rcases h with ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ | hC
  exact h1 x y hx hy
  exact h2 hC

/-! ### R35. `refine ⟨_, f t ?_ ?_⟩` · goal `∃ x, P x` → the hypotheses of `f t` as goals
`_` is filled from the conclusion of `f t`; each `?_` becomes a goal. -/
example (P : ℝ → Prop) (f : ∀ t, 0 ≤ t → t < 1 → P (2 * t)) : ∃ x, P x := by
  refine ⟨_, f (1 / 2) ?_ ?_⟩
  norm_num
  norm_num

/-! ## Choosing a weight: division facts -/

/-! ### R36. `div_nonneg`, `div_nonneg_of_nonpos` · `0 ≤ a / b` from the signs of `a`, `b` -/
example (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a / b := by
  exact div_nonneg ha hb

example (a b : ℝ) (ha : a ≤ 0) (hb : b ≤ 0) : 0 ≤ a / b := by
  exact div_nonneg_of_nonpos ha hb

/-! ### R37. `div_lt_one hb`, `div_lt_one_of_neg hb` · goal `a / b < 1` → `a < b` (`b < a`)
`div_lt_one : 0 < b → (a / b < 1 ↔ a < b)`, `div_lt_one_of_neg : b < 0 → (a / b < 1 ↔ b < a)`. -/
example (a b : ℝ) (hb : 0 < b) (h : a < b) : a / b < 1 := by
  rw [div_lt_one hb]
  exact h

example (a b : ℝ) (hb : b < 0) (h : b < a) : a / b < 1 := by
  rw [div_lt_one_of_neg hb]
  exact h

/-! ### R38. `div_mul_cancel₀` · `b ≠ 0 → a / b * b = a`
`h.ne'` turns `h : 0 < b` into `b ≠ 0`; `h.ne` turns `h : b < 0` into `b ≠ 0`. -/
example (a b : ℝ) (hb : 0 < b) : a / b * b = a := by
  exact div_mul_cancel₀ a hb.ne'

/-! ### R39. `Classical.arbitrary ι` · some element of a nonempty type `ι` -/
example {ι : Type} [Nonempty ι] (Q : ι → Prop) (h : ∀ x, Q x) : ∃ x, Q x := by
  exact ⟨Classical.arbitrary ι, h _⟩

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A weighted sum of `a + b * g x`, with weights adding up to 1: R3, R4, R5 -/
example {ι : Type} [Fintype ι] (w g : ι → ℝ) (a b : ℝ) (hw : IsWeights w) :
    ∑ x, w x * (a + b * g x) = a + b * ∑ x, w x * g x := by
  obtain ⟨-, h1⟩ := hw
  have hterm : ∀ x, w x * (a + b * g x) = a * w x + b * (w x * g x) := by
    intro x
    ring
  simp only [hterm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1]
  ring

/-! ### W2. Positive weights, payoffs `≥ 0`, one payoff `> 0`: the weighted sum is `> 0` -/
example {ι : Type} [Fintype ι] (w v : ι → ℝ) (hw : IsWeights w) (hv : ∀ x, 0 ≤ v x) (b : ι)
    (hb : 0 < v b) : 0 < ∑ x, w x * v x := by
  obtain ⟨hpos, -⟩ := hw
  exact Finset.sum_pos' (fun x _ => mul_nonneg (hpos x).le (hv x))
    ⟨b, Finset.mem_univ b, mul_pos (hpos b) hb⟩

/-! ### W3. `simp` on a sum of `(c + if …) * g x`: R26, R4, R5, R28 in one call
Without `add_mul` in the list, this `simp` makes no progress. -/
example {ι : Type} [Fintype ι] [DecidableEq ι] (c s : ℝ) (b : ι) (g : ι → ℝ) :
    ∑ x, (c + if x = b then s else 0) * g x = c * ∑ x, g x + s * g b := by
  simp [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]

/-! ### W4. A weight `t` in `[0, 1)` that hits `y` between `a` and `b`: R36, R37, R38 -/
example (a b y : ℝ) (hay : a ≤ y) (hyb : y < b) :
    ∃ t, 0 ≤ t ∧ t < 1 ∧ t * (b - a) = y - a := by
  have hba : 0 < b - a := by linarith
  refine ⟨(y - a) / (b - a), ?_, ?_, ?_⟩
  exact div_nonneg (by linarith) hba.le
  rw [div_lt_one hba]
  linarith
  exact div_mul_cancel₀ _ hba.ne'

end H163Guide
