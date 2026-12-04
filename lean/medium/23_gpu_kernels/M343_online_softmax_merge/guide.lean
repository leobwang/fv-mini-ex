/- Guide for M343 (Merging softmax partial states (warp and CTA tree reductions)).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (two rescalings in a row, a
list of powers of 2 shifted left by `k` bits, a (max, count) warp reduction `mc`, a toy reduction
tree `Bin`, a bound on two halves of a list).
Assumed: Lean basics (E001–E033) and E175 (`Real.exp_add`, `sub_add_sub_cancel`, rescaling a sum).
-/
import Mathlib

namespace M343Guide

/-! # Part R · Reference entries -/

/-! ## Part 1: unfolding, splitting a list sum, rescaling inside it -/

/-! ### R1. `simp only [d] at h ⊢` · context and goal: the name `d` → its body, in `h` AND the goal
Without `at`, only the goal changes. `⊢` in the list means "the goal". -/
def sq (x : ℝ) : ℝ := x * x
example (x y : ℝ) (P : ℝ → Prop) (h : sq x = y) (hy : P y) : P (sq x) := by
  simp only [sq] at h ⊢
  rw [h]
  exact hy

/-! ### R2. `List.map_append` · goal: `(xs ++ ys).map f` → `xs.map f ++ ys.map f` -/
example (xs ys : List ℝ) (f : ℝ → ℝ) (P : List ℝ → Prop) (h : P (xs.map f ++ ys.map f)) :
    P ((xs ++ ys).map f) := by
  rw [List.map_append]
  exact h

/-! ### R3. `List.sum_append` · goal: `(xs ++ ys).sum` → `xs.sum + ys.sum` -/
example (xs ys : List ℝ) (P : ℝ → Prop) (h : P (xs.sum + ys.sum)) : P (xs ++ ys).sum := by
  rw [List.sum_append]
  exact h

/-! ### R4. `List.sum_map_mul_right` · `(l.map fun b => f b * r).sum = (l.map f).sum * r`
Right to left, `rw [← List.sum_map_mul_right]` moves a factor `r` INTO the sum. With two such
products in the goal, it rewrites the first one (the left one); repeat it for the second. -/
example (xs : List ℝ) (f : ℝ → ℝ) (r : ℝ) (P : ℝ → Prop) (h : P (xs.map fun b => f b * r).sum) :
    P ((xs.map f).sum * r) := by
  rw [← List.sum_map_mul_right]
  exact h

/-! ### R5. `simp only [← Real.exp_add]` · goal: `exp x * exp y` → `exp (x + y)`, also under `fun`
`rw [← Real.exp_add]` does the same outside binders, but fails inside `map (fun b => …)`. -/
example (xs : List ℝ) (c : ℝ) (P : ℝ → Prop)
    (h : P (xs.map fun b => Real.exp (b + c)).sum) :
    P (xs.map fun b => Real.exp b * Real.exp c).sum := by
  simp only [← Real.exp_add]
  exact h

/-! ### R6. `sub_add_sub_cancel` · goal: `a - b + (b - c)` → `a - c` (`b` cancels) -/
example (a b c : ℝ) (P : ℝ → Prop) (h : P (a - c)) : P (a - b + (b - c)) := by
  rw [sub_add_sub_cancel]
  exact h

/-! ## Part 2: induction on a tree -/

/-! ### R7. `induction t with` · goal list: one goal per constructor; each subtree gets a hypothesis
`Bin` is a toy binary tree: a `tip` holds one number, a `join` has two subtrees. -/
inductive Bin where
  | tip (n : ℤ)
  | join (l r : Bin)

example (P : Bin → Prop) (htip : ∀ n, P (.tip n)) (hjoin : ∀ l r, P l → P r → P (.join l r))
    (t : Bin) : P t := by
  induction t with
    | tip n => ?_
    | join l r ihl ihr => ?_
  · exact htip n
  · exact hjoin l r ihl ihr

/-! ### R8. `simp` · closes a goal about a one-element list, `exp (c - c)` included
It evaluates `[c].map f` and its sum, `c - c = 0`, `exp 0 = 1` and `∀ y ∈ [c], …` by itself. -/
example (c : ℝ) : 2 = ([c].map fun y => 2 * Real.exp (y - c)).sum ∧ ∀ y ∈ [c], y ≤ c + 1 := by
  simp

/-! ### R9. `List.mem_append` · `x ∈ xs ++ ys ↔ x ∈ xs ∨ x ∈ ys`; here in a hypothesis
`rw [List.mem_append] at hx` (or inside `simp only [...] at hx`) changes the context. -/
example (x : ℝ) (xs ys : List ℝ) (P : Prop) (hx : x ∈ xs ++ ys) (h : x ∈ xs ∨ x ∈ ys → P) : P := by
  rw [List.mem_append] at hx
  exact h hx

/-! ### R10. `rcases h with h | h` · goal list: a hypothesis `A ∨ B` → two goals, one per side
The goal stays the same; in the first goal `h : A`, in the second `h : B`. -/
example (A B P : Prop) (h : A ∨ B) (ha : A → P) (hb : B → P) : P := by
  rcases h with h | h
  · exact ha h
  · exact hb h

/-! ### R11. `le_max_of_le_left` / `le_max_of_le_right` · closes `a ≤ max b c` from a bound
`le_max_of_le_left : a ≤ b → a ≤ max b c`, `le_max_of_le_right : a ≤ c → a ≤ max b c`. -/
example (a b c : ℝ) (h : a ≤ b) : a ≤ max b c := by
  exact le_max_of_le_left h

example (a b c : ℝ) (h : a ≤ c) : a ≤ max b c := by
  exact le_max_of_le_right h

/-! ## Part 3: the merge laws -/

/-! ### R12. `refine ⟨fun a b => ?_, fun a b c => ?_⟩` · goal `(∀ …) ∧ (∀ …)` → two goals,
with the variables already introduced -/
example (P : ℤ → ℤ → Prop) (Q : ℤ → ℤ → ℤ → Prop) (hP : ∀ a b, P a b) (hQ : ∀ a b c, Q a b c) :
    (∀ a b, P a b) ∧ ∀ a b c, Q a b c := by
  refine ⟨fun a b => ?_, fun a b c => ?_⟩
  · exact hP a b
  · exact hQ a b c

/-! ### R13. `max_comm` · goal: `max a b` → `max b a`
`rw [max_comm]` picks the first `max` it finds and rewrites every copy of it. -/
example (a b : ℝ) (P : ℝ → Prop) (h : P (max b a)) : P (max a b) := by
  rw [max_comm]
  exact h

/-! ### R14. `add_comm` · goal: `a + b` → `b + a` (the first `+` found, every copy of it) -/
example (a b : ℝ) (P : ℝ → Prop) (h : P (b + a)) : P (a + b) := by
  rw [add_comm]
  exact h

/-! ### R15. `max_assoc` · goal: `max (max a b) c` → `max a (max b c)` -/
example (a b c : ℝ) (P : ℝ → Prop) (h : P (max a (max b c))) : P (max (max a b) c) := by
  rw [max_assoc]
  exact h

/-! ### R16. `add_mul` · goal: `(a + b) * c` → `a * c + b * c` -/
example (a b c : ℝ) (P : ℝ → Prop) (h : P (a * c + b * c)) : P ((a + b) * c) := by
  rw [add_mul]
  exact h

/-! ### R17. `mul_assoc` · goal: `a * b * c` → `a * (b * c)` (`*` groups to the left) -/
example (a b c : ℝ) (P : ℝ → Prop) (h : P (a * (b * c))) : P (a * b * c) := by
  rw [mul_assoc]
  exact h

/-! ### R18. `add_assoc` · goal: `a + b + c` → `a + (b + c)` -/
example (a b c : ℝ) (P : ℝ → Prop) (h : P (a + (b + c))) : P (a + b + c) := by
  rw [add_assoc]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Two rescalings in a row are one rescaling: R17, then R5 and R6 in one `simp only` -/
example (l m₁ m₂ m₃ : ℝ) :
    l * Real.exp (m₁ - m₂) * Real.exp (m₂ - m₃) = l * Real.exp (m₁ - m₃) := by
  rw [mul_assoc]
  simp only [← Real.exp_add, sub_add_sub_cancel]

/-! ### W2. Shift a sum of powers of 2 left by `k` bits: R4, then `simp only [← pow_add]` merges
the powers under the `map` (the same move as R5, with `pow_add : a ^ (m + n) = a ^ m * a ^ n`) -/
example (xs : List ℕ) (k : ℕ) :
    (xs.map fun y => (2 : ℤ) ^ y).sum * 2 ^ k = (xs.map fun y => (2 : ℤ) ^ (y + k)).sum := by
  rw [← List.sum_map_mul_right]
  simp only [← pow_add]

/-! ### W3. A (max, count) warp reduction is commutative: R1, then R13 and R14 (closes the goal)
`mc` merges two lanes' states (largest score, number of scores). -/
def mc (a b : ℤ × ℤ) : ℤ × ℤ := (max a.1 b.1, a.2 + b.2)

example (a b : ℤ × ℤ) : mc a b = mc b a := by
  simp only [mc]
  rw [max_comm]
  rw [add_comm]

/-! ### W4. … and associative: R1, R15, then R18 closes the goal (it rewrites inside the pair) -/
example (a b c : ℤ × ℤ) : mc (mc a b) c = mc a (mc b c) := by
  simp only [mc]
  rw [max_assoc]
  rw [add_assoc]

/-! ### W5. A tree reduction computes the sum of its leaves: R7 (the `tip` case by R8-style `simp`),
then in the `join` case R1, R3 and the two induction hypotheses -/
def Bin.total : Bin → ℤ
  | .tip n => n
  | .join l r => l.total + r.total

def Bin.toList : Bin → List ℤ
  | .tip n => [n]
  | .join l r => l.toList ++ r.toList

example (t : Bin) : t.total = t.toList.sum := by
  induction t with
    | tip n => simp [Bin.total, Bin.toList]
    | join l r ihl ihr => ?_
  simp only [Bin.total, Bin.toList]
  rw [List.sum_append, ihl, ihr]

/-! ### W6. A bound on both halves bounds the concatenation: intro, R9 on `hx`, R10, one `exact`
per side -/
example (xs ys : List ℝ) (h1 : ∀ y ∈ xs, 0 ≤ y) (h2 : ∀ y ∈ ys, 0 ≤ y) :
    ∀ x ∈ xs ++ ys, 0 ≤ x := by
  intro x hx
  rw [List.mem_append] at hx
  rcases hx with hx | hx
  · exact h1 x hx
  · exact h2 x hx

end M343Guide
