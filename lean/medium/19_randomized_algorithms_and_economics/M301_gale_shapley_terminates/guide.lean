/- Guide for M301 (Gale–Shapley terminates within n² proposals).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
For a step that changes the context, `G` is any goal and `g` finishes it.
Part W: worked combinations on objects that are NOT the exercise's (water tanks, a number that is halved).
Assumed: Lean basics.
-/
import Mathlib

namespace M301Guide

/-! # Objects of the examples -/

/-- Three water tanks: `level i` litres in tank `i`, and a flag for the tap. -/
structure Tanks where
  level : Fin 3 → ℕ
  tap : Bool

/-- All the water. -/
def total (t : Tanks) : ℕ := ∑ i, t.level i

/-- Three empty tanks. -/
def dry : Tanks := { level := fun _ => 0, tap := true }

/-- One step: with the tap open, pour 2 litres into a tank that holds less than 10. -/
inductive Pour (t : Tanks) : Tanks → Prop
  | fill (i : Fin 3) (hopen : t.tap = true) (hlow : t.level i < 10) :
      Pour t { level := Function.update t.level i (t.level i + 2), tap := t.tap }

/-- One step: a positive number is replaced by its half, rounded down. -/
inductive Halve (a : ℕ) : ℕ → Prop
  | half (hpos : 0 < a) : Halve a (a / 2)

/-- No step is possible from `a`. -/
def Done (a : ℕ) : Prop := ∀ b, ¬ Halve a b

/-! # Part R · Reference entries -/

/-! ## A step, and a sum with one changed term -/

/-! ### R1. `cases h with | rule a h₁ h₂ => …` · context: the step's data; goal: the new state written out
`h : Pour t t'` can only come from the rule `fill`. The variable `t'` is replaced by the state in that rule. -/
example (Q : Tanks → Prop) (t t' : Tanks) (h : Pour t t')
    (g : ∀ i, t.tap = true → t.level i < 10 →
      Q { level := Function.update t.level i (t.level i + 2), tap := t.tap }) : Q t' := by
  cases h with | fill i hopen hlow => ?_
  exact g i hopen hlow

/-! ### R2. `simp only [D]` · goal: a defined name → its body; a field of a written-out state → its value -/
example (P : ℕ → Prop) (f : Fin 3 → ℕ) (h : P (∑ i, f i)) :
    P (total { level := f, tap := true }) := by
  simp only [total]
  exact h

/-! ### R3. `Finset.sum_update_of_mem` · goal: the changed term leaves the sum
`Function.update f i b` is the function `f` with its value at `i` replaced by `b`. -/
example {α : Type} [Fintype α] [DecidableEq α] (f : α → ℕ) (i : α) (b : ℕ) (P : ℕ → Prop)
    (h : P (b + ∑ x ∈ Finset.univ \ {i}, f x)) : P (∑ x, Function.update f i b x) := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ i)]
  exact h

/-! ### R4. `Finset.sdiff_singleton_eq_erase` · goal: `S \ {i}` → `S.erase i`, two ways to remove `i` -/
example {α : Type} [DecidableEq α] (S : Finset α) (i : α) (P : Finset α → Prop)
    (h : P (S.erase i)) : P (S \ {i}) := by
  rw [Finset.sdiff_singleton_eq_erase]
  exact h

/-! ### R5. `← Finset.add_sum_erase` · goal: a sum → one chosen term + the sum of the others -/
example {α : Type} [Fintype α] [DecidableEq α] (f : α → ℕ) (i : α) (P : ℕ → Prop)
    (h : P (f i + ∑ x ∈ Finset.univ.erase i, f x)) : P (∑ x, f x) := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)]
  exact h

/-! ### R6. `omega` · closes linear goals over `ℕ` and `ℤ`, using the context
It treats a term it cannot read (a sum, `f a`) as an unknown number, and it knows `ℕ` subtraction. -/
example (a b c N : ℕ) (h1 : b = a + 1) (h2 : b ≤ N) (h3 : N - a = c) : N - b < c := by
  omega

/-! ## An invariant of a run -/

/-! ### R7. `induction hr with | refl => … | tail _ hstep ih => …` · goal list: one goal per rule
`Relation.ReflTransGen r a b`: finitely many `r`-steps lead from `a` to `b`. Its rules are `refl` (zero
steps) and `tail` (a run to `b✝`, then one step `r b✝ c✝`). `ih` is the goal for `b✝`. -/
example {α : Type} (r : α → α → Prop) (Q : α → Prop) (a b : α) (g₀ : Q a)
    (g : ∀ x y, r x y → Q x → Q y) (hr : Relation.ReflTransGen r a b) : Q b := by
  induction hr with
  | refl => ?_
  | tail _ hstep ih => ?_
  · exact g₀
  · exact g _ _ hstep ih

/-! ### R8. `intro i` · context gains `i` and `hi`; goal loses `∀ i` and `Q i →` -/
example {α : Type} (Q R : α → Prop) (g : ∀ i, Q i → R i) : ∀ i, Q i → R i := by
  intro i hi
  exact g i hi

/-! ### R9. `exact Nat.zero_le N` · closes `0 ≤ N`, also when the `0` is a value Lean can compute
Here `dry.level i` is `0` by the definition of `dry`; `exact` unfolds it to check that. -/
example (i : Fin 3) (N : ℕ) : dry.level i ≤ N := by
  exact Nat.zero_le N

/-! ### R10. `simp only [Function.update_apply]` · goal: the value of an updated function → an `if` -/
example {α : Type} [DecidableEq α] (f : α → ℕ) (i j : α) (b : ℕ) (P : ℕ → Prop)
    (h : P (if j = i then b else f j)) : P (Function.update f i b j) := by
  simp only [Function.update_apply]
  exact h

/-! ### R11. `split_ifs with hc` · goal list: one goal for each branch of the `if`, with its condition -/
example (c : Prop) [Decidable c] (x y N : ℕ) (hx : x ≤ N) (hy : y ≤ N) :
    (if c then x else y) ≤ N := by
  split_ifs with hc
  · exact hx
  · exact hy

/-! ### R12. `Finset.sum_le_card_nsmul` · context gains: a sum of terms `≤ b` is at most count `•` b -/
example {α : Type} [Fintype α] (f : α → ℕ) (b : ℕ) (hb : ∀ i, f i ≤ b) (G : Prop)
    (g : (Finset.univ : Finset α).sum f ≤ (Finset.univ : Finset α).card • b → G) : G := by
  have h1 := Finset.sum_le_card_nsmul Finset.univ f b (fun i _ => hb i)
  exact g h1

/-! ### R13. `Finset.card_univ`, `Fintype.card_fin`, `smul_eq_mul` · goal: count `•` b → `k * b` -/
example (k b : ℕ) (P : ℕ → Prop) (h : P (k * b)) :
    P ((Finset.univ : Finset (Fin k)).card • b) := by
  rw [Finset.card_univ]
  rw [Fintype.card_fin]
  rw [smul_eq_mul]
  exact h

/-! ## Running until no step is possible -/

/-! ### R14. `induction d using Nat.strong_induction_on with | _ d ih => …` · context gains `ih` for all `m < d` -/
example (Q : ℕ → Prop) (g : ∀ d, (∀ m < d, Q m) → Q d) : ∀ d, Q d := by
  intro d
  induction d using Nat.strong_induction_on with | _ d ih => ?_
  exact g d ih

/-! ### R15. `by_cases hA : A` · goal list: the same goal twice, once with `hA : A`, once with `hA : ¬A` -/
example (A G : Prop) (g : A → G) (g' : ¬A → G) : G := by
  by_cases hA : A
  · exact g hA
  · exact g' hA

/-! ### R16. `simp only [D] at h`, then `push Not at h` · context: `¬ ∀ b, ¬ …` → `∃ b, …` -/
example (a : ℕ) (G : Prop) (h : ¬Done a) (g : (∃ b, Halve a b) → G) : G := by
  simp only [Done] at h
  push Not at h
  exact g h

/-! ### R17. `obtain ⟨x, hx⟩ := h` · context: `∃ x, Q x` → a named `x` and `hx : Q x` -/
example {α : Type} (Q : α → Prop) (G : Prop) (h : ∃ x, Q x) (g : ∀ x, Q x → G) : G := by
  obtain ⟨x, hx⟩ := h
  exact g x hx

/-! ### R18. `hr.tail hstep` and `Relation.ReflTransGen.refl` · a run and one more step; a run of zero steps -/
example {α : Type} (r : α → α → Prop) (a b c : α) (hr : Relation.ReflTransGen r a b) (hstep : r b c)
    (G : Prop) (g : Relation.ReflTransGen r a c → G) : G := by
  have hr' : Relation.ReflTransGen r a c := hr.tail hstep
  exact g hr'

example {α : Type} (r : α → α → Prop) (a : α) : Relation.ReflTransGen r a a := by
  exact .refl

/-! ### R19. `exact rfl` · closes `a = a`
When a fact asks for a number `d` and a proof of `f x = d`, choose `d` to be `f x`: the proof is `rfl`. -/
example {α : Type} (f : α → ℕ) (x : α) : f x = f x := by
  exact rfl

example {α : Type} (f : α → ℕ) (x : α) (G : Prop) (k : ∀ d, f x = d → G) : G := by
  exact k (f x) rfl

/-! # Part W · Worked combinations -/

/-! ### W1. A sum with one changed term (R3, R4, R5, R6) -/
example (f : Fin 4 → ℕ) (k : Fin 4) :
    ∑ x, Function.update f k (f k + 5) x = ∑ x, f x + 5 := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ k)]
  rw [Finset.sdiff_singleton_eq_erase]
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ k)]
  omega

/-! ### W2. One step keeps a bound on every tank (R1, R8, R10, R11) -/
example (t t' : Tanks) (h : Pour t t') (ih : ∀ i, t.level i ≤ 11) : ∀ i, t'.level i ≤ 11 := by
  cases h with | fill k hopen hlow => ?_
  intro i
  simp only [Function.update_apply]
  split_ifs with hi
  · omega
  · exact ih i

/-! ### W3. Halve until nothing is left, by strong induction (R14, R15, R16, R17, R18)
The number that drops is the state `a` itself. `ih` is applied to a smaller number `b`, and its first
argument, the proof of `b < a`, is written in place. -/
example : ∀ a, Relation.ReflTransGen Halve 100 a →
    ∃ z, Relation.ReflTransGen Halve 100 z ∧ Done z := by
  intro a
  induction a using Nat.strong_induction_on with | _ a ih => ?_
  intro ha
  by_cases hd : Done a
  · exact ⟨a, ha, hd⟩
  simp only [Done] at hd
  push Not at hd
  obtain ⟨b, hb⟩ := hd
  have hb' : Relation.ReflTransGen Halve 100 b := ha.tail hb
  have hlt : b < a := by
    cases hb with | half hpos => omega
  exact ih b hlt hb'

/-! ### W4. Strong induction on a number computed from the state (R8, R14, R6, R19)
`f x` is the number, `Q x` the claim about the state `x`. The statement speaks about every number `d` and every
`x` whose number is `d`. Only `d` is fixed before the induction, so `ih` still holds for every state. -/
example {α : Type} (f : α → ℕ) (Q : α → Prop)
    (g : ∀ x, (∀ y, f y < f x → Q y) → Q x) : ∀ d x, f x = d → Q x := by
  intro d
  induction d using Nat.strong_induction_on with | _ d ih => ?_
  intro x hx
  apply g x
  intro y hy
  exact ih (f y) (by omega) y rfl

/-- How to use such a fact: give the number of `a`, then `a`, then `rfl`. -/
example {α : Type} (f : α → ℕ) (Q : α → Prop) (key : ∀ d x, f x = d → Q x) (a : α) : Q a := by
  exact key (f a) a rfl

end M301Guide
