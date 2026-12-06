/- Guide for M284 (Trinomial model: many risk-neutral measures, an interval of prices).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
The guide's own objects, which are NOT the exercise's:
  `Shop`      a shop with two goods: `tag k` is the price of good `k` today, `ship k s` the amount
              it delivers in season `s : Fin 3`;
  `corner`    one concrete shop.
Part W: worked combinations on these objects and on plain numbers.
Assumed: Lean basics (E001–E033), E156 (the one-period market of topic 18) and M280 (state prices).
-/
import Mathlib

namespace M284Guide

/-- A shop with two goods: `tag k` is today's price of good `k`, `ship k s` what it delivers in
season `s`. -/
structure Shop where
  tag : Fin 2 → ℝ
  ship : Fin 2 → Fin 3 → ℝ

/-- A concrete shop: good 0 costs 2 and always delivers 2; good 1 costs 9 and delivers 12, 9 or 6. -/
def corner : Shop where
  tag := ![2, 9]
  ship := ![fun _ => 2, ![12, 9, 6]]

/-! # Part R · Reference entries -/

/-! ## Splitting and unpacking -/

/-! ### R1. `constructor` · goal `A ↔ B` → two goals `A → B` and `B → A`
On a goal `A ∧ B` it gives the goals `A` and `B`. -/
example (A B : Prop) (hab : A → B) (hba : B → A) : A ↔ B := by
  constructor
  exacts [hab, hba]

/-! ### R2. `rintro ⟨ha, hb⟩` · goal `A ∧ B → G` → context gains `ha : A`, `hb : B`; goal `G`
It sees through a `def` whose body is a conjunction, such as `IsStatePrice`. -/
example (A B G : Prop) (h : A → B → G) : A ∧ B → G := by
  rintro ⟨ha, hb⟩
  exact h ha hb

/-! ### R3. `have h := hf a` · context gains `h`, the instance of `hf : ∀ x, Q x` at `a` -/
example {α : Type} (Q : α → Prop) (hf : ∀ x, Q x) (a : α) : Q a := by
  have h := hf a
  exact h

/-! ## Evaluating a concrete market -/

/-! ### R4. `Fin.sum_univ_three` · goal: a sum over `Fin 3` → its three terms -/
example (f : Fin 3 → ℝ) (P : ℝ → Prop) (h : P (f 0 + f 1 + f 2)) : P (∑ i, f i) := by
  rw [Fin.sum_univ_three]
  exact h

/-! ### R5. Entries of a vector literal `![a, b, c] i` · goal: the entry → `a`, `b` or `c`
`simp` does it by itself (lemmas `Matrix.cons_val_zero`, `Matrix.cons_val_one`, …). It also reads
the index `(fun i => i) ⟨1, ⋯⟩` that `fin_cases` prints. -/
example (a b c : ℝ) (P : ℝ → Prop) (h : P b) : P (![a, b, c] 1) := by
  simp
  exact h

/-! ### R6. `simp [D, l] at h` · context: hypothesis `h` simplified, unfolding the definition `D`
`simp … at h₁ h₂` works on both. Unfolding a concrete structure such as `corner` also reads its
fields: `corner.tag 1` becomes `9`. Without `at h`, `simp [D, l]` does the same to the goal
(second example). -/
example (w : Fin 3 → ℝ) (h : corner.tag 1 = ∑ s, w s * corner.ship 1 s) :
    9 = w 0 * 12 + w 1 * 9 + w 2 * 6 := by
  simp [corner, Fin.sum_univ_three] at h
  exact h

example (w : Fin 3 → ℝ) (h : 9 = w 0 * 12 + w 1 * 9 + w 2 * 6) :
    corner.tag 1 = ∑ s, w s * corner.ship 1 s := by
  simp [corner, Fin.sum_univ_three]
  exact h

/-! ## Choosing a witness -/

/-! ### R7. `refine ⟨w, hw, ?_, ?_⟩` · goal `∃ t, A t ∧ B t ∧ C t` → goals `B w` and `C w`
The parts you supply now (`w`, `hw`) are not asked again. -/
example (A B C : ℝ → Prop) (w : ℝ) (hw : A w) (hb : B w) (hc : C w) :
    ∃ t, A t ∧ B t ∧ C t := by
  refine ⟨w, hw, ?_, ?_⟩
  exacts [hb, hc]

/-! Second form: `refine ⟨w, ?_, ?_⟩` gives only the witness and leaves both parts of
`∃ t, A t ∧ B t` open, as goals `A w` and `B w`. -/
example (A B : ℝ → Prop) (w : ℝ) (ha : A w) (hb : B w) : ∃ t, A t ∧ B t := by
  refine ⟨w, ?_, ?_⟩
  exacts [ha, hb]

/-! ### R8. `linarith [h x]` · closes a linear `<`, `≤`, `=` goal from the hypotheses
`[h x]` adds the instance `h x` of a `∀` hypothesis, which `linarith` does not instantiate itself. -/
example (w : Fin 3 → ℝ) (hpos : ∀ s, 0 < w s) (h : w 0 + w 1 = 1) : w 0 < 1 := by
  linarith [hpos 1]

/-! ## Equal functions on `Fin 3` -/

/-! ### R9. `funext i` · goal `f = g` (functions) → context gains `i`, goal `f i = g i` -/
example (f g : Fin 3 → ℝ) (h : ∀ i, f i = g i) : f = g := by
  funext i
  exact h i

/-! ### R10. `fin_cases i` · context loses `i : Fin 3`; goal → one goal per value `0`, `1`, `2`
The values print as `(fun i => i) ⟨0, ⋯⟩`; `simp` reads them (R5). -/
example (P : Fin 3 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) (i : Fin 3) : P i := by
  fin_cases i
  exacts [h0, h1, h2]

/-! ## Substituting with `rfl` -/

/-! ### R11. `rintro ⟨t, ht, rfl⟩` · goal `(∃ t, A t ∧ f = e t) → G f` → `f` replaced by `e t`
The pattern `rfl` uses the equation `f = e t` to replace the variable `f` everywhere. -/
example (A : ℝ → Prop) (e : ℝ → Fin 3 → ℝ) (G : (Fin 3 → ℝ) → Prop) (f : Fin 3 → ℝ)
    (hG : ∀ t, A t → G (e t)) : (∃ t, A t ∧ f = e t) → G f := by
  rintro ⟨t, ht, rfl⟩
  exact hG t ht

/-! ### R12. `refine ⟨fun ω => ?_, fun i => ?_⟩` · goal `(∀ ω, A ω) ∧ ∀ i, B i` → two goals
Each goal gets its own variable. `refine` sees through a `def` whose body is such a conjunction. -/
example (A : Fin 3 → Prop) (B : Fin 2 → Prop) (ha : ∀ ω, A ω) (hb : ∀ i, B i) :
    (∀ ω, A ω) ∧ ∀ i, B i := by
  refine ⟨fun ω => ?_, fun i => ?_⟩
  exacts [ha ω, hb i]

/-! ## Evaluating `max` of numbers -/

/-! ### R13. `norm_num` · goal: `max` of numerals → its value; `x * 0` terms disappear
`simp` alone leaves `max (120 - 100) 0` as it is. -/
example (x : ℝ) (P : ℝ → Prop) (h : P (x * 7)) : P (x * max (10 - 3) 0 + x * max (2 - 5) 0) := by
  norm_num
  exact h

/-! ## Equal sets -/

/-! ### R14. `ext c` (lemma `Set.ext`) · goal `S = T` (sets) → context gains `c`, goal `c ∈ S ↔ c ∈ T` -/
example (S T : Set ℝ) (h : ∀ c, c ∈ S ↔ c ∈ T) : S = T := by
  ext c
  exact h c

/-! ### R15. `Set.mem_setOf_eq` · goal: `c ∈ {x | Q x}` → `Q c` -/
example (Q : ℝ → Prop) (c : ℝ) (P : Prop → Prop) (h : P (Q c)) : P (c ∈ {x | Q x}) := by
  rw [Set.mem_setOf_eq]
  exact h

/-! ### R16. `Set.mem_Ioo` · goal: `c ∈ Set.Ioo a b` → `a < c ∧ c < b` (the open interval) -/
example (a b c : ℝ) (P : Prop → Prop) (h : P (a < c ∧ c < b)) : P (c ∈ Set.Ioo a b) := by
  rw [Set.mem_Ioo]
  exact h

/-! ## Using an earlier theorem -/

/-! ### R17. `rw [hiff] at h` · context: `h : A x` → `h : B x`, for `hiff : ∀ x, A x ↔ B x`
An earlier theorem of the form `∀ x, A x ↔ B x` works the same way. Without `at h`, it rewrites
the goal. -/
example (A B : ℝ → Prop) (hiff : ∀ x, A x ↔ B x) (x : ℝ) (h : A x) : B x := by
  rw [hiff] at h
  exact h

/-! ### R18. `obtain ⟨t, ht, rfl⟩ := h` · context: `h : ∃ t, A t ∧ f = e t` → `t`, `ht`; `f` replaced
by `e t` everywhere -/
example (A : ℝ → Prop) (e : ℝ → Fin 3 → ℝ) (G : (Fin 3 → ℝ) → Prop) (f : Fin 3 → ℝ)
    (h : ∃ t, A t ∧ f = e t) (hG : ∀ t, A t → G (e t)) : G f := by
  obtain ⟨t, ht, rfl⟩ := h
  exact hG t ht

/-! ### R19. `rw [hf]` with `hf : ∀ t, F t = g t` · goal: `F a` → `g a`
`rw` finds `t := a` by matching the pattern `F ?t` in the goal. -/
example (F g : ℝ → ℝ) (hf : ∀ t, F t = g t) (a : ℝ) (P : ℝ → Prop) (h : P (g a)) : P (F a) := by
  rw [hf]
  exact h

/-! ### R20. `exact ⟨w, by tac, by tac, rfl⟩` · closes `∃ t, A t ∧ B t ∧ f = e t` in one term
Each `by tac` proves its part on the spot; `rfl` proves `f = e w` when both sides are the same. -/
example (x : ℝ) (hx : 0 < x) : ∃ t : ℝ, 0 < t ∧ t < x + 1 ∧ ![x, 2 * x] = ![t, 2 * t] := by
  exact ⟨x, by linarith, by linarith, rfl⟩

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Pricing equations of `corner` as linear equations: R3, R6, R4 -/
example (w : Fin 3 → ℝ) (hp : ∀ k, corner.tag k = ∑ s, w s * corner.ship k s) :
    w 0 = w 2 := by
  have h0 := hp 0
  have h1 := hp 1
  simp [corner, Fin.sum_univ_three] at h0 h1
  linarith

/-! ### W2. What `simp … at h` leaves without R4 -/
example (w : Fin 3 → ℝ) (hp : ∀ k, corner.tag k = ∑ s, w s * corner.ship k s) :
    w 0 = w 2 := by
  have h1 := hp 1
  simp [corner] at h1
  simp [Fin.sum_univ_three] at h1
  have h0 := hp 0
  simp [corner, Fin.sum_univ_three] at h0
  linarith

/-! ### W3. A function on `Fin 3` from two equations: R9, R10, R5, R8 -/
example (w : Fin 3 → ℝ) (h1 : w 1 = 3 * w 0) (h2 : w 2 + w 0 = 0) :
    w = ![w 0, 3 * w 0, -w 0] := by
  funext i
  fin_cases i
  all_goals simp
  all_goals linarith

/-! ### W4. A set described by a parameter is an interval: R14, R15, R16, R1, R11, R8, R20 -/
example : {x : ℝ | ∃ s : ℝ, (0 < s ∧ s < 2) ∧ x = 3 * s} = Set.Ioo 0 6 := by
  ext c
  rw [Set.mem_setOf_eq, Set.mem_Ioo]
  constructor
  · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
    constructor <;> linarith
  · rintro ⟨h0, h1⟩
    exact ⟨c / 3, ⟨by linarith, by linarith⟩, by ring⟩

end M284Guide
