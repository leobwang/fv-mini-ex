/- Guide for M294 (Kraft's inequality for code trees).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (mixed drinks, powers of 3).
Assumed: Lean basics.
-/
import Mathlib

namespace M294Guide

/-! ## Placeholder objects: a drink is water, syrup, or two drinks poured together -/

inductive Drink where
  | water
  | syrup
  | pour (a b : Drink)

/-- The parts of a drink, in order: 0 for water, 1 for syrup. -/
def parts : Drink → List ℕ
  | .water => [0]
  | .syrup => [1]
  | .pour a b => parts a ++ parts b

/-- How many parts are syrup. -/
def count (d : Drink) : ℕ := (parts d).sum

/-- The share of syrup, if `pour a b` takes one measure of `a` and three of `b`. -/
def share : Drink → ℚ
  | .water => 0
  | .syrup => 1
  | .pour a b => (share a + 3 * share b) / 4

/-- No water anywhere. -/
def Pure : Drink → Prop
  | .water => False
  | .syrup => True
  | .pour a b => Pure a ∧ Pure b

/-! # Part R · Reference entries -/

/-! ## An equation between functions -/

/-! ### R1. `funext n` · context gains `n`; goal `f = g` → `f n = g n` -/
example {α β : Type} (f g : α → β) (h : ∀ n, f n = g n) : f = g := by
  funext n
  exact h n

/-! ### R2. `Function.comp_apply` · goal: `(g ∘ f) x` → `g (f x)` -/
example {α β γ : Type} (f : α → β) (g : β → γ) (x : α) (P : γ → Prop) (h : P (g (f x))) :
    P ((g ∘ f) x) := by
  rw [Function.comp_apply]
  exact h

/-! ### R3. `pow_succ` · goal: `a ^ (n + 1)` → `a ^ n * a` -/
example {M : Type} [Monoid M] (a : M) (n : ℕ) (P : M → Prop) (h : P (a ^ n * a)) :
    P (a ^ (n + 1)) := by
  rw [pow_succ]
  exact h

/-! ## Opening definitions -/

/-! ### R4. `unfold D` · goal: every `D …` → its body -/
example (d : Drink) (P : ℕ → Prop) (h : P (parts d).sum) : P (count d) := by
  unfold count
  exact h

/-! ### R5. `rw [f]` for a recursive `f` · goal: `f (constructor …)` → that line of the definition -/
example (a b : Drink) (P : List ℕ → Prop) (h : P (parts a ++ parts b)) : P (parts (.pour a b)) := by
  rw [parts]
  exact h

/-! ## Sums over lists -/

/-! ### R6. `List.map_map` · goal: two `map`s → one `map` of the composition -/
example {α β γ : Type} (f : α → β) (g : β → γ) (xs : List α) (P : List γ → Prop)
    (h : P (List.map (g ∘ f) xs)) : P (List.map g (List.map f xs)) := by
  rw [List.map_map]
  exact h

/-! ### R7. `List.sum_map_mul_right` · goal: a factor common to all terms moves out of the sum -/
example {ι : Type} (f : ι → ℚ) (c : ℚ) (xs : List ι) (P : ℚ → Prop)
    (h : P ((List.map f xs).sum * c)) : P (List.map (fun i => f i * c) xs).sum := by
  rw [List.sum_map_mul_right]
  exact h

/-! ### R8. `List.map_append` · goal: `map` of `++` → `++` of two `map`s -/
example {α β : Type} (f : α → β) (xs ys : List α) (P : List β → Prop)
    (h : P (List.map f xs ++ List.map f ys)) : P (List.map f (xs ++ ys)) := by
  rw [List.map_append]
  exact h

/-! ### R9. `List.sum_append` · goal: sum of `++` → sum of two sums -/
example (xs ys : List ℚ) (P : ℚ → Prop) (h : P (xs.sum + ys.sum)) : P (xs ++ ys).sum := by
  rw [List.sum_append]
  exact h

/-! ### R10. `ring` · closes an identity in a field; division by a numeral is allowed -/
example (x y : ℚ) : (x + y) * (1 / 5) = (y + x) / 5 := by
  ring

/-! ## Induction on a tree -/

/-! ### R11. `induction d with …` · goal → one goal per constructor
A constructor with subtrees adds one induction hypothesis per subtree. The `?_` leave all goals open;
in a proof you write the tactics of each case after its `=>`, as in W2. -/
example (P : Drink → Prop) (h0 : P .water) (h1 : P .syrup)
    (h2 : ∀ a b, P a → P b → P (.pour a b)) (d : Drink) : P d := by
  induction d with | water => ?_ | syrup => ?_ | pour a b iha ihb => ?_
  · exact h0
  · exact h1
  · exact h2 a b iha ihb

/-! ### R11 with a hypothesis `h : Q d` · `Q` becomes a premise of each induction hypothesis -/
example (P Q : Drink → Prop) (h0 : P .water) (h1 : P .syrup)
    (h2 : ∀ a b, (Q a → P a) → (Q b → P b) → Q (.pour a b) → P (.pour a b))
    (d : Drink) (h : Q d) : P d := by
  induction d with | water => ?_ | syrup => ?_ | pour a b iha ihb => ?_
  · exact h0
  · exact h1
  · exact h2 a b iha ihb h

/-! ### R12. `simp [D, f]` · closes a goal about a concrete constructor by computing -/
example : count .syrup ≤ 1 := by
  simp [count, parts]

/-! ### R13. `linarith` · closes a linear goal over ℚ from the hypotheses in the context -/
example (x y : ℚ) (hx : x ≤ 1) (hy : y ≤ 1) : (x + 3 * y) / 4 ≤ 1 := by
  linarith

/-! ### R14. A recursive Prop that computes to `False`: `exact h.elim` · closes any goal -/
example (G : Prop) (h : Pure .water) : G := by
  exact h.elim

/-! ### R14. A recursive Prop that computes to `∧`: `obtain` · context: `h` → two facts -/
example (G : Prop) (a b : Drink) (g : Pure a → Pure b → G) (h : Pure (.pour a b)) : G := by
  obtain ⟨ha, hb⟩ := h
  exact g ha hb

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A shift inside a sum. First the equation between functions: R1 → R2 → R3 -/
theorem triple_shift : (fun n => (3 : ℚ) ^ n) ∘ (· + 1) = fun n => (3 : ℚ) ^ n * 3 := by
  funext n
  rw [Function.comp_apply]
  rw [pow_succ]

/-! ### W1, continued. The sum itself: R6, `rw [hg]`, R7, R10 -/
example (xs : List ℕ) :
    (List.map (fun n => (3 : ℚ) ^ n) (List.map (· + 1) xs)).sum
      = 3 * (List.map (fun n => (3 : ℚ) ^ n) xs).sum := by
  have hg := triple_shift
  rw [List.map_map]
  rw [hg]
  rw [List.sum_map_mul_right]
  ring

/-! ### W2. An upper bound by induction. The step for `pour`: R5, R13 -/
theorem share_pour_le (a b : Drink) (iha : share a ≤ 1) (ihb : share b ≤ 1) :
    share (.pour a b) ≤ 1 := by
  rw [share]
  linarith

/-! ### W2, continued. The whole induction: R11, R12, then the step -/
example (d : Drink) : share d ≤ 1 := by
  induction d with
  | water => simp [share]
  | syrup => simp [share]
  | pour a b iha ihb => exact share_pour_le a b iha ihb

/-! ### W3. An exact value from a recursive hypothesis. The step for `pour`: R14, R5, `rw [ih h']` -/
theorem share_pour_pure (a b : Drink) (iha : Pure a → share a = 1) (ihb : Pure b → share b = 1)
    (h : Pure (.pour a b)) : share (.pour a b) = 1 := by
  obtain ⟨ha, hb⟩ := h
  rw [share]
  rw [iha ha]
  rw [ihb hb]
  norm_num

/-! ### W3, continued. The whole induction: R11, R14, R12, then the step -/
example (d : Drink) (h : Pure d) : share d = 1 := by
  induction d with
  | water => exact h.elim
  | syrup => simp [share]
  | pour a b iha ihb => exact share_pour_pure a b iha ihb h

end M294Guide
