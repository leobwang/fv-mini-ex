/- Guide for H160 (PAC learning a finite hypothesis class).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
`G` is any goal: an entry that only adds a hypothesis passes it on with `g : … → G`.
Part W: worked combinations on objects that are NOT the exercise's (a box `{F | ∀ i, F i ∈ A}` of
three draws, a bound from `ε ≤ ν Aᶜ` instead of `<`, sets of measure at most `r`, two hypotheses
instead of `n`, the transfer without the factor `n`).
Assumed: Lean basics (E001–E033), `intro`/`apply` (E003), `obtain` (E005, E007), `rcases` (E006),
`calc` (E020), `linarith` (E035), `positivity` (E037), set `ext` (E040), `gcongr` (E044),
`subst`/`rw … at` (E050), `exact_mod_cast` (E063), `prob_compl_eq_one_sub`, `measure_mono`,
`prob_le_one` (E095), the union bound (M080), `Measure.pi` and `Finset.prod_const` (M101).
-/
import Mathlib

open MeasureTheory
open scoped ENNReal

namespace H160Guide

variable {α : Type} [MeasurableSpace α]

/-! # Part R · Reference entries -/

/-! ## Product measures of boxes -/

/-! ### R1. `ext F` then `simp` (lemma `Set.mem_univ_pi`) · closes `{F | ∀ i, F i ∈ A} = Set.univ.pi …` -/
example {k : ℕ} (A : Set α) : {F : Fin k → α | ∀ i, F i ∈ A} = Set.univ.pi (fun _ => A) := by
  ext F
  simp

/-! ### R2. `rw [Measure.pi_pi]` · goal: the product measure of a box → the product of the factors -/
example {k : ℕ} (ν : Measure α) [IsProbabilityMeasure ν] (A : Set α) (P : ℝ≥0∞ → Prop)
    (h : P (∏ _i : Fin k, ν A)) : P (Measure.pi (fun _ : Fin k => ν) (Set.univ.pi (fun _ => A))) := by
  rw [Measure.pi_pi]
  exact h

/-! ### R3. `rw [Finset.prod_const]` · goal: `∏ _i, a` → `a ^ Finset.univ.card` -/
example {k : ℕ} (a : ℝ≥0∞) (P : ℝ≥0∞ → Prop) (h : P (a ^ (Finset.univ : Finset (Fin k)).card)) :
    P (∏ _i : Fin k, a) := by
  rw [Finset.prod_const]
  exact h

/-! ### R4. `rw [Finset.card_univ, Fintype.card_fin]` · goal: `Finset.univ.card` → `Fintype.card (Fin k)` → `k` -/
example {k : ℕ} (a : ℝ≥0∞) (P : ℝ≥0∞ → Prop) (h : P (a ^ k)) :
    P (a ^ (Finset.univ : Finset (Fin k)).card) := by
  rw [Finset.card_univ]
  rw [Fintype.card_fin]
  exact h

/-! ## Complements and subtraction in `ℝ≥0∞` -/

/-! ### R5. `rw [← prob_compl_eq_one_sub hA]` · goal: `1 - ν A` → `ν Aᶜ`
`prob_compl_eq_one_sub : MeasurableSet s → μ sᶜ = 1 - μ s` (E095); `←` uses it right to left. -/
example (ν : Measure α) [IsProbabilityMeasure ν] (A : Set α) (hA : MeasurableSet A)
    (P : ℝ≥0∞ → Prop) (h : P (ν Aᶜ)) : P (1 - ν A) := by
  rw [← prob_compl_eq_one_sub hA]
  exact h

/-! ### R6. `rfl` · closes `ν {x | f x = g x}ᶜ = ν {x | f x ≠ g x}`
The complement `Sᶜ` is by definition `{x | x ∉ S}`, and `a ≠ b` is by definition `¬ a = b`, so the two
sets are the same term: `rfl` sees through `ᶜ` of a set-builder. -/
example (ν : Measure α) (f g : α → Bool) : ν {x | f x = g x}ᶜ = ν {x | f x ≠ g x} := by
  rfl

/-! ### R7. `rw [ENNReal.sub_sub_cancel ENNReal.one_ne_top hle]` · goal: `1 - (1 - a)` → `a`
`ENNReal.sub_sub_cancel : a ≠ ∞ → b ≤ a → a - (a - b) = b`. Subtraction in `ℝ≥0∞` is truncated
(`a - b = 0` when `a ≤ b`), so the cancellation needs `b ≤ a`; for a probability `prob_le_one` gives it. -/
example (ν : Measure α) [IsProbabilityMeasure ν] (A : Set α) (P : ℝ≥0∞ → Prop) (h : P (ν A)) :
    P (1 - (1 - ν A)) := by
  rw [ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]
  exact h

/-! ### R8. `tsub_le_tsub_left hab c` · closes `c - b ≤ c - a` from `hab : a ≤ b`
Subtracting more gives less. `hlt.le` turns `hlt : a < b` into `a ≤ b`. -/
example (a b c : ℝ≥0∞) (hlt : a < b) : c - b ≤ c - a := by
  exact tsub_le_tsub_left hlt.le c

/-! ### R9. `calc` · closes `a ≤ c` from a chain of `=` and `≤` steps (E020, M080)
Each step is `_ = e := proof` or `_ ≤ e := proof`; `_` is the right side of the step above. A step's
proof may be a term or `by` with tactics, indented under the step. -/
example (a b c : ℝ≥0∞) (h1 : a = b) (h2 : b ≤ c) : a ≤ c := by
  calc a = b := h1
    _ ≤ c := by
      exact h2

/-! ## Sets: subset, set-builder, unions -/

/-! ### R10. `intro F hF` · goal `s ⊆ t` → context gains `F` and `hF : F ∈ s`, goal `F ∈ t` -/
example (s t : Set α) (h : ∀ x, x ∈ s → x ∈ t) : s ⊆ t := by
  intro F hF
  exact h F hF

/-! ### R11. `obtain ⟨b, hb, h1, h2⟩ := hF` · context: `F ∈ {F | ∃ b ∈ s, Q b ∧ R b F}` → its parts
Membership in `{F | p F}` is by definition `p F`, so `obtain` takes the `∃` and `∧` apart directly.
`∃ b ∈ s, …` is `∃ b, b ∈ s ∧ …`. In reverse, a proof of `p F` proves `F ∈ {F | p F}` (second example). -/
example {β : Type} (s : Finset β) (Q : β → Prop) (R : β → α → Prop) (F : α)
    (hF : F ∈ {F | ∃ b ∈ s, Q b ∧ R b F}) (G : Prop) (g : ∀ b, b ∈ s → Q b → R b F → G) : G := by
  obtain ⟨b, hb, h1, h2⟩ := hF
  exact g b hb h1 h2

example {k : ℕ} (A : Set α) (F : Fin k → α) (h : ∀ i, F i ∈ A) : F ∈ {F | ∀ i, F i ∈ A} := by
  exact h

/-! ### R12. `simp only [Set.mem_iUnion]` · goal: `F ∈ ⋃ b ∈ s, T b` → `∃ b, ∃ (_ : b ∈ s), F ∈ T b`
`⋃ b ∈ s, T b` is two nested unions (over `b`, then over proofs of `b ∈ s`), so the goal becomes two
nested `∃`. The anonymous constructor `⟨b, hb, hF⟩` then fills both. -/
example {β : Type} (s : Finset β) (T : β → Set α) (F : α) (P : Prop → Prop)
    (h : P (∃ b, ∃ (_ : b ∈ s), F ∈ T b)) : P (F ∈ ⋃ b ∈ s, T b) := by
  simp only [Set.mem_iUnion]
  exact h

/-! ### R13. `Finset.mem_filter` · `a ∈ s.filter q ↔ a ∈ s ∧ q a`
`Finset.filter q s` keeps the elements of `s` where `q` holds; Lean prints it `{x ∈ s | q x}`. Use
`.mpr ⟨ha, hq⟩` to prove membership, or `rw [Finset.mem_filter] at hh` to read it. -/
example {β : Type} (s : Finset β) (q : β → Prop) [DecidablePred q] (a : β) (ha : a ∈ s) (hq : q a) :
    a ∈ s.filter q := by
  exact Finset.mem_filter.mpr ⟨ha, hq⟩

example {β : Type} (s : Finset β) (q : β → Prop) [DecidablePred q] (a : β) (hh : a ∈ s.filter q)
    (G : Prop) (g : a ∈ s ∧ q a → G) : G := by
  rw [Finset.mem_filter] at hh
  exact g hh

/-! ### R14. `Finset.filter_subset q s` · closes `s.filter q ⊆ s` -/
example {β : Type} (s : Finset β) (q : β → Prop) [DecidablePred q] : s.filter q ⊆ s := by
  exact Finset.filter_subset q s

/-! ## Measures of unions -/

/-! ### R15. `measure_mono hst` · closes `ν s ≤ ν t` from `hst : s ⊆ t` (E095) -/
example (ν : Measure α) (s t : Set α) (hst : s ⊆ t) : ν s ≤ ν t := by
  exact measure_mono hst

/-! ### R16. `measure_biUnion_finset_le s T` · closes `ν (⋃ b ∈ s, T b) ≤ ∑ b ∈ s, ν (T b)`
The union bound for finitely many sets. No measurability is needed. -/
example {β : Type} (ν : Measure α) (s : Finset β) (T : β → Set α) :
    ν (⋃ b ∈ s, T b) ≤ ∑ b ∈ s, ν (T b) := by
  exact measure_biUnion_finset_le s T

/-! ### R17. `apply Finset.sum_le_card_nsmul` · goal `∑ b ∈ s, f b ≤ s.card • r` → `∀ x ∈ s, f x ≤ r`
Each term is at most `r`, so the sum is at most `s.card` copies of `r`. -/
example {β : Type} (s : Finset β) (f : β → ℝ≥0∞) (r : ℝ≥0∞) (h : ∀ x ∈ s, f x ≤ r) :
    ∑ b ∈ s, f b ≤ s.card • r := by
  apply Finset.sum_le_card_nsmul
  exact h

/-! ### R18. `rw [nsmul_eq_mul]` · goal: `n • a` → `↑n * a` (M080) -/
example (n : ℕ) (a : ℝ≥0∞) (P : ℝ≥0∞ → Prop) (h : P (↑n * a)) : P (n • a) := by
  rw [nsmul_eq_mul]
  exact h

/-! ### R19. `gcongr` · goal `↑(s.filter q).card * a ≤ ↑s.card * a` → `s.filter q ⊆ s`
`gcongr` (E044) strips the common factor `a`, then keeps going: through the cast `↑` and through
`Finset.card` (a smaller set has fewer elements), down to `⊆`. If a hypothesis `h : s' ⊆ s` is in
the context, `gcongr` uses it and closes the goal itself. -/
example {β : Type} (s : Finset β) (q : β → Prop) [DecidablePred q] (a : ℝ≥0∞) :
    ((s.filter q).card : ℝ≥0∞) * a ≤ (s.card : ℝ≥0∞) * a := by
  gcongr
  exact Finset.filter_subset q s

/-! ## Real exponentials and logarithms -/

/-! ### R20. `Real.one_sub_le_exp_neg x` · `1 - x ≤ rexp (-x)` for every real `x` -/
example (x : ℝ) (G : Prop) (g : 1 - x ≤ Real.exp (-x) → G) : G := by
  have h := Real.one_sub_le_exp_neg x
  exact g h

/-! ### R21. `pow_le_pow_left₀ ha hab n` · `a ^ n ≤ b ^ n` from `ha : 0 ≤ a` and `hab : a ≤ b`
Works in any ordered semiring: `ℝ`, and `ℝ≥0∞`, where `0 ≤ a` is `zero_le` (true for every `a`). -/
example (a b : ℝ) (n : ℕ) (ha : 0 ≤ a) (hab : a ≤ b) (G : Prop) (g : a ^ n ≤ b ^ n → G) : G := by
  have h := pow_le_pow_left₀ ha hab n
  exact g h

example (a b : ℝ≥0∞) (n : ℕ) (hab : a ≤ b) : a ^ n ≤ b ^ n := by
  exact pow_le_pow_left₀ zero_le hab n

/-! ### R22. `rw [← Real.exp_nat_mul] at h` · context: `rexp x ^ n` → `rexp (↑n * x)` in `h`
`Real.exp_nat_mul : rexp (↑n * x) = rexp x ^ n`; `←` uses it right to left. -/
example (x a : ℝ) (n : ℕ) (h : a ≤ Real.exp x ^ n) (G : Prop) (g : a ≤ Real.exp (↑n * x) → G) : G := by
  rw [← Real.exp_nat_mul] at h
  exact g h

/-! ### R23. `rwa [show a = b by ring]` · goal: `a` → `b`, then closes it with a hypothesis
`show a = b by ring` is a proof of the identity, built on the spot; `rwa` is `rw` followed by
`assumption` (some hypothesis must now match the goal exactly). -/
example (x y a : ℝ) (h : a ≤ Real.exp (y * -x)) : a ≤ Real.exp (-(x * y)) := by
  rwa [show -(x * y) = y * -x by ring]

/-! ### R24. `rw [Real.exp_add]` · goal: `rexp (x + y)` → `rexp x * rexp y` -/
example (x y : ℝ) (P : ℝ → Prop) (h : P (Real.exp x * Real.exp y)) : P (Real.exp (x + y)) := by
  rw [Real.exp_add]
  exact h

/-! ### R25. `rw [Real.exp_log hx]` · goal: `rexp (Real.log x)` → `x`, given `hx : 0 < x` -/
example (x : ℝ) (hx : 0 < x) (P : ℝ → Prop) (h : P x) : P (Real.exp (Real.log x)) := by
  rw [Real.exp_log hx]
  exact h

/-! ### R26. `rw [Real.exp_le_exp]` · goal: `rexp x ≤ rexp y` → `x ≤ y` -/
example (x y : ℝ) (h : x ≤ y) : Real.exp x ≤ Real.exp y := by
  rw [Real.exp_le_exp]
  exact h

/-! ### R27. `rw [one_div, Real.log_inv] at h` · context: `Real.log (1 / d)` → `-Real.log d` in `h` -/
example (d a : ℝ) (h : a ≤ Real.log (1 / d)) (G : Prop) (g : a ≤ -Real.log d → G) : G := by
  rw [one_div] at h
  rw [Real.log_inv] at h
  exact g h

/-! ### R28. `(div_le_iff₀ hc).mp h` · `h : a / c ≤ b` → `a ≤ b * c`, given `hc : 0 < c` -/
example (a b c : ℝ) (hc : 0 < c) (h : a / c ≤ b) (G : Prop) (g : a ≤ b * c → G) : G := by
  have h' := (div_le_iff₀ hc).mp h
  exact g h'

/-! ### R29. `rcases Nat.eq_zero_or_pos n with hn | hn` · goal list: the case `n = 0` and the case `n > 0` -/
example (n : ℕ) (P : ℕ → Prop) (h0 : P 0) (hpos : 0 < n → P n) : P n := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · rw [hn]
    exact h0
  · exact hpos hn

/-! ### R30. `gcongr` · goal `↑n * a ≤ ↑n * b` → `a ≤ b` (the common factor must be `≥ 0`)
`gcongr` proves `0 ≤ ↑n` itself (with `positivity`). If `a ≤ b` is already a hypothesis, `gcongr`
uses it and closes the goal; here it is not, so the goal `a ≤ b` is left for you. -/
example (n : ℕ) (a b : ℝ) (h : ∀ t, t = a → t ≤ b) : (n : ℝ) * a ≤ n * b := by
  gcongr
  exact h a rfl

/-! ## Moving between `ℝ` and `ℝ≥0∞` -/

/-! ### R31. `rw [ENNReal.ofReal_mul hp]` · goal: `ENNReal.ofReal (p * q)` → `ENNReal.ofReal p * ENNReal.ofReal q`
`ENNReal.ofReal p` is the real `p` as an extended nonnegative real (negative `p` become `0`), so the
lemma needs `hp : 0 ≤ p`; `(by positivity)` usually proves it. -/
example (p q : ℝ) (hp : 0 ≤ p) (P : ℝ≥0∞ → Prop) (h : P (ENNReal.ofReal p * ENNReal.ofReal q)) :
    P (ENNReal.ofReal (p * q)) := by
  rw [ENNReal.ofReal_mul hp]
  exact h

/-! ### R32. `rw [ENNReal.ofReal_pow hp]` · goal: `ENNReal.ofReal (p ^ n)` → `ENNReal.ofReal p ^ n`, given `hp : 0 ≤ p` -/
example (p : ℝ) (n : ℕ) (hp : 0 ≤ p) (P : ℝ≥0∞ → Prop) (h : P (ENNReal.ofReal p ^ n)) :
    P (ENNReal.ofReal (p ^ n)) := by
  rw [ENNReal.ofReal_pow hp]
  exact h

/-! ### R33. `rw [ENNReal.ofReal_sub p hq]` · goal: `ENNReal.ofReal (p - q)` → `ENNReal.ofReal p - ENNReal.ofReal q`, given `hq : 0 ≤ q` -/
example (p q : ℝ) (hq : 0 ≤ q) (P : ℝ≥0∞ → Prop) (h : P (ENNReal.ofReal p - ENNReal.ofReal q)) :
    P (ENNReal.ofReal (p - q)) := by
  rw [ENNReal.ofReal_sub p hq]
  exact h

/-! ### R34. `rw [ENNReal.ofReal_one, ENNReal.ofReal_natCast]` · goal: `ENNReal.ofReal 1` → `1`, `ENNReal.ofReal ↑n` → `↑n` -/
example (n : ℕ) (P : ℝ≥0∞ → ℝ≥0∞ → Prop) (h : P 1 (n : ℝ≥0∞)) :
    P (ENNReal.ofReal 1) (ENNReal.ofReal (n : ℝ)) := by
  rw [ENNReal.ofReal_one]
  rw [ENNReal.ofReal_natCast]
  exact h

/-! ### R35. `ENNReal.ofReal_le_ofReal h` · closes `ENNReal.ofReal p ≤ ENNReal.ofReal q` from `h : p ≤ q` -/
example (p q : ℝ) (h : p ≤ q) : ENNReal.ofReal p ≤ ENNReal.ofReal q := by
  exact ENNReal.ofReal_le_ofReal h

/-! # Part W · Worked combinations -/

/-! ### W1. A box of three draws: R1, then R2, R3, R4 in one `rw` -/
example (ν : Measure α) [IsProbabilityMeasure ν] (A : Set α) :
    Measure.pi (fun _ : Fin 3 => ν) {F | ∀ i, F i ∈ A} = ν A ^ 3 := by
  have e : {F : Fin 3 → α | ∀ i, F i ∈ A} = Set.univ.pi (fun _ => A) := by
    ext F
    simp
  rw [e, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-! ### W2. From `ε ≤ ν Aᶜ` (not `<`) to `ν A ≤ 1 - ε`: R5, R7, R8 in a `calc` (R9) -/
example (ν : Measure α) [IsProbabilityMeasure ν] (A : Set α) (hA : MeasurableSet A) (ε : ℝ≥0∞)
    (hε : ε ≤ ν Aᶜ) : ν A ≤ 1 - ε := by
  rw [prob_compl_eq_one_sub hA] at hε
  calc ν A = 1 - (1 - ν A) := by
        rw [ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]
    _ ≤ 1 - ε := tsub_le_tsub_left hε 1

/-! ### W3. The union bound with every set of measure at most `r`: R16, R17, R18 -/
example {β : Type} (ν : Measure α) (s : Finset β) (T : β → Set α) (r : ℝ≥0∞)
    (hT : ∀ b ∈ s, ν (T b) ≤ r) : ν (⋃ b ∈ s, T b) ≤ s.card * r := by
  calc ν (⋃ b ∈ s, T b) ≤ ∑ b ∈ s, ν (T b) := measure_biUnion_finset_le s T
    _ ≤ s.card • r := by
        apply Finset.sum_le_card_nsmul
        exact hT
    _ = s.card * r := by
        rw [nsmul_eq_mul]

/-! ### W4. Two hypotheses instead of `n`: R28, R27, then R24, R25, R26 -/
example (ε δ : ℝ) (m : ℕ) (hε : 0 < ε) (hδ : 0 < δ)
    (hm : (Real.log 2 + Real.log (1 / δ)) / ε ≤ m) : 2 * Real.exp (-(ε * m)) ≤ δ := by
  have hm' := (div_le_iff₀ hε).mp hm
  rw [one_div, Real.log_inv] at hm'
  calc 2 * Real.exp (-(ε * m)) = Real.exp (Real.log 2 - ε * m) := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (by norm_num)]
    _ ≤ Real.exp (Real.log δ) := by
        rw [Real.exp_le_exp]
        linarith
    _ = δ := Real.exp_log hδ

/-! ### W5. The transfer without the factor `n`: R32, R33, R34 -/
example (ε : ℝ) (m : ℕ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    (1 - ENNReal.ofReal ε) ^ m = ENNReal.ofReal ((1 - ε) ^ m) := by
  rw [ENNReal.ofReal_pow (by linarith), ENNReal.ofReal_sub _ h0, ENNReal.ofReal_one]

end H160Guide
