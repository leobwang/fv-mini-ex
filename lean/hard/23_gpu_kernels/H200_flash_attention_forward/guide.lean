/- Guide for H200 (FlashAttention forward pass equals standard attention).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a toy point `Pt`, a scaled
vector sum, a block-wise running total `blkSum`, a common factor cancelled from a weighted average,
a running min).
Assumed: Lean basics (E001–E033), E175, M342 (an online-softmax fold, induction generalizing the
state) and M343 (`Real.exp_add`, `sub_add_sub_cancel`, `List.map_append`, `List.sum_append`,
`List.sum_map_mul_right`).
-/
import Mathlib

namespace H200Guide

/-! # Part R · Reference entries -/

/-! ## Milestones 1–2: one block step -/

/-! ### R1. `obtain ⟨h1, h2⟩ := h` · context: `h : A ∧ B` → two hypotheses `h1 : A`, `h2 : B`
`h` may also be a term, e.g. a lemma applied to arguments: `obtain ⟨h1, h2⟩ := lemma x y`. -/
example (A B G : Prop) (h : A ∧ B) (g : A → B → G) : G := by
  obtain ⟨h1, h2⟩ := h
  exact g h1 h2

/-! ### R2. `simp only [d]` on a `def` that builds a structure · goal: the field of `d …` → its value
`simp only` unfolds `d`, inlines its `let`, and reads `{ x := a, y := b }.x` as `a`.
`Pt` is a toy point; `shift p c` moves it right by `2 * c`. -/
structure Pt where
  x : ℝ
  y : ℝ

def shift (p : Pt) (c : ℝ) : Pt :=
  let c2 := 2 * c
  ⟨p.x + c2, p.y⟩

example (p : Pt) (c : ℝ) (P : ℝ → Prop) (h : P (p.x + 2 * c)) : P (shift p c).x := by
  simp only [shift]
  exact h

/-! ### R3. `List.map_append` · goal: `(xs ++ ys).map f` → `xs.map f ++ ys.map f` -/
example {α : Type} (xs ys : List α) (f : α → ℝ) (P : List ℝ → Prop) (h : P (xs.map f ++ ys.map f)) :
    P ((xs ++ ys).map f) := by
  rw [List.map_append]
  exact h

/-! ### R4. `List.sum_append` · goal: `(xs ++ ys).sum` → `xs.sum + ys.sum` -/
example {M : Type} [AddMonoid M] (xs ys : List M) (P : M → Prop) (h : P (xs.sum + ys.sum)) :
    P (xs ++ ys).sum := by
  rw [List.sum_append]
  exact h

/-! ### R5. `List.sum_map_mul_right` · `(l.map fun b => f b * r).sum = (l.map f).sum * r`
Right to left, `rw [← List.sum_map_mul_right]` moves the factor `r` INTO the sum. It rewrites the
first product of the shape `(…).sum * r` that it finds. -/
example {α : Type} (xs : List α) (f : α → ℝ) (r : ℝ) (P : ℝ → Prop)
    (h : P (xs.map fun b => f b * r).sum) : P ((xs.map f).sum * r) := by
  rw [← List.sum_map_mul_right]
  exact h

/-! ### R6. `simp only [← Real.exp_add]` · goal: `exp a * exp b` → `exp (a + b)`, also under `fun`
`rw [← Real.exp_add]` does the same outside binders, but fails inside `map (fun b => …)`. -/
example {α : Type} (xs : List α) (f : α → ℝ) (c : ℝ) (P : ℝ → Prop)
    (h : P (xs.map fun b => Real.exp (f b + c)).sum) :
    P (xs.map fun b => Real.exp (f b) * Real.exp c).sum := by
  simp only [← Real.exp_add]
  exact h

/-! ### R7. `sub_add_sub_cancel` · goal: `a - b + (b - c)` → `a - c` (the middle `b` cancels) -/
example (a b c : ℝ) (P : ℝ → Prop) (h : P (a - c)) : P (a - b + (b - c)) := by
  rw [sub_add_sub_cancel]
  exact h

/-! ### R8. `List.smul_sum` · goal: `r • l.sum` → `(l.map fun x => r • x).sum` (push `r •` in)
It rewrites the first `r • (…).sum` it finds. The reverse direction only matches the exact shape
`map (fun x => r • x) l`, so to pull a scalar OUT, push it in on the other side instead. -/
example (r : ℝ) (vs : List (Fin 2 → ℝ)) (P : (Fin 2 → ℝ) → Prop)
    (h : P (vs.map fun x => r • x).sum) : P (r • vs.sum) := by
  rw [List.smul_sum]
  exact h

/-! ### R9. `List.map_map` · goal: `(l.map f).map g` → `l.map (g ∘ f)` (two maps → one) -/
example {α β γ : Type} (l : List α) (f : α → β) (g : β → γ) (P : List γ → Prop)
    (h : P (l.map (g ∘ f))) : P ((l.map f).map g) := by
  rw [List.map_map]
  exact h

/-! ### R10. `simp only [Function.comp_def]` · goal: `g ∘ f` → `fun x => g (f x)` -/
example {α β γ : Type} (l : List α) (f : α → β) (g : β → γ) (P : List γ → Prop)
    (h : P (l.map fun x => g (f x))) : P (l.map (g ∘ f)) := by
  simp only [Function.comp_def]
  exact h

/-! ### R11. `smul_smul` · goal: `a • b • v` → `(a * b) • v` (two scalings → one) -/
example (a b : ℝ) (v : Fin 2 → ℝ) (P : (Fin 2 → ℝ) → Prop) (h : P ((a * b) • v)) :
    P (a • b • v) := by
  rw [smul_smul]
  exact h

/-! ### R12. `sub_add_sub_cancel'` · goal: `a - b + (c - a)` → `c - b` (`a` cancels across) -/
example (a b c : ℝ) (P : ℝ → Prop) (h : P (c - b)) : P (a - b + (c - a)) := by
  rw [sub_add_sub_cancel']
  exact h

/-! ## Milestone 3: induction over the blocks -/

/-! ### R13. `induction xs generalizing a with` · goal list: `nil` and `cons`; `ih` is for EVERY `a`
Without `generalizing a`, `ih` only speaks about the original `a`. -/
example (P : ℤ → List ℤ → Prop) (hnil : ∀ a, P a [])
    (hcons : ∀ y ys a, (∀ b, P b ys) → P a (y :: ys)) (xs : List ℤ) (a : ℤ) : P a xs := by
  induction xs generalizing a with
    | nil => ?_
    | cons y ys ih => ?_
  · exact hnil a
  · exact hcons y ys a ih

/-! ### R14. `simpa using h` · closes the goal: `simp` simplifies both the goal and `h`, then `h` fits -/
example {α : Type} (P : List α → Prop) (xs : List α) (h : P xs) : P (xs ++ []) := by
  simpa using h

/-! ### R15. `List.foldl_cons` · goal: `(x :: l).foldl f b` → `l.foldl f (f b x)` (run one step) -/
example (f : ℤ → ℤ → ℤ) (b x : ℤ) (l : List ℤ) (P : ℤ → Prop) (h : P (l.foldl f (f b x))) :
    P ((x :: l).foldl f b) := by
  rw [List.foldl_cons]
  exact h

/-! ### R16. `List.flatten_cons` · goal: `(l :: ls).flatten` → `l ++ ls.flatten` -/
example {α : Type} (l : List α) (ls : List (List α)) (P : List α → Prop) (h : P (l ++ ls.flatten)) :
    P (l :: ls).flatten := by
  rw [List.flatten_cons]
  exact h

/-! ### R17. `List.append_assoc` · `a ++ b ++ c = a ++ (b ++ c)`; `rw [← …]` regroups to the left -/
example {α : Type} (a b c : List α) (P : List α → Prop) (h : P (a ++ b ++ c)) : P (a ++ (b ++ c)) := by
  rw [← List.append_assoc]
  exact h

/-! ## Milestone 4: the epilogue -/

/-! ### R18. `List.sum_map_mul_left` · `(l.map fun b => r * f b).sum = r * (l.map f).sum`
`rw [← List.sum_map_mul_left]` moves the factor `r` on the LEFT into the sum. -/
example {α : Type} (xs : List α) (f : α → ℝ) (r : ℝ) (P : ℝ → Prop)
    (h : P (xs.map fun b => r * f b).sum) : P (r * (xs.map f).sum) := by
  rw [← List.sum_map_mul_left]
  exact h

/-! ### R19. `neg_add_eq_sub` · goal: `-a + b` → `b - a` -/
example (a b : ℝ) (P : ℝ → Prop) (h : P (b - a)) : P (-a + b) := by
  rw [neg_add_eq_sub]
  exact h

/-! ### R20. `one_div_mul_eq_div` · goal: `1 / a * b` → `b / a` -/
example (a b : ℝ) (P : ℝ → Prop) (h : P (b / a)) : P (1 / a * b) := by
  rw [one_div_mul_eq_div]
  exact h

/-! ### R21. `div_mul_cancel_left₀` · `a ≠ 0 → a / (a * b) = b⁻¹` · goal; `b = 0` is allowed -/
example (a b : ℝ) (ha : a ≠ 0) (P : ℝ → Prop) (h : P b⁻¹) : P (a / (a * b)) := by
  rw [div_mul_cancel_left₀ ha]
  exact h

/-! ### R22. `(Real.exp_pos x).ne'` · a term: `Real.exp_pos x : 0 < exp x`, and `.ne'` turns
`0 < y` into `y ≠ 0`. Pass it where a lemma asks for `exp x ≠ 0`. -/
example (x : ℝ) : Real.exp x ≠ 0 := (Real.exp_pos x).ne'

/-! ### R23. `one_div` · goal: `1 / a` → `a⁻¹` -/
example (a : ℝ) (P : ℝ → Prop) (h : P a⁻¹) : P (1 / a) := by
  rw [one_div]
  exact h

/-! ## The main theorem -/

/-! ### R24. `rw [List.nil_append] at h1 h2` · context: `[] ++ l` → `l` in `h1` and `h2` -/
example {α : Type} (l : List α) (P Q : List α → Prop) (h1 : P ([] ++ l)) (h2 : Q ([] ++ l)) :
    P l ∧ Q l := by
  rw [List.nil_append] at h1 h2
  exact ⟨h1, h2⟩

/-! ### R25. `by simp [d]` · closes a fact about sums over `[]` once `d` is unfolded
`simp` knows `[].map f = []` and `[].sum = 0`. Write it in place, `lemma x (by simp [d])`, to
prove the lemma's hypothesis there. `tot` is a toy: `t` is the sum of `exp` over `xs`. -/
def tot (t : ℝ) (xs : List ℝ) : Prop := t = (xs.map fun x => Real.exp x).sum

example : tot 0 [] := by simp [tot]

/-! ## Milestone 5 and the exponents -/

/-! ### R26. `grind` · closes a goal that follows from the hypotheses by order facts (`max`
included), `foldl` on `y :: ys`, membership in `y :: ys`, and universal hypotheses such as `ih` -/
example (a b c : ℝ) (h : max a b ≤ c) : a ≤ c ∧ b ≤ c := by
  grind

/-! ### R27. `sub_nonpos` · `a - b ≤ 0 ↔ a ≤ b`; `simp only [sub_nonpos]` rewrites every such `≤` -/
example (a b : ℝ) (P : Prop → Prop) (h : P (a ≤ b)) : P (a - b ≤ 0) := by
  simp only [sub_nonpos]
  exact h

/-! ### R28. `List.mem_map_of_mem` · a term: from `hp : p ∈ l`, `List.mem_map_of_mem hp : f p ∈ l.map f` -/
example {α β : Type} (f : α → β) (l : List α) (p : α) (hp : p ∈ l) : f p ∈ l.map f :=
  List.mem_map_of_mem hp

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Scale a vector sum and merge the scalars into each term: R8, R9, R10, R11, R6 -/
example (xs : List ℝ) (v : ℝ → Fin 2 → ℝ) (a : ℝ) :
    Real.exp a • (xs.map fun x => Real.exp x • v x).sum =
      (xs.map fun x => Real.exp (a + x) • v x).sum := by
  rw [List.smul_sum]
  rw [List.map_map]
  simp only [Function.comp_def]
  simp only [smul_smul]
  simp only [← Real.exp_add]

/-! ### W2. A fold over blocks keeps a running total; the invariant moves with the state and the
seen list: R13, R14, R15, R16, R17. `blkSum t blk` adds one block to the total `t`. -/
def blkSum (t : ℤ) (blk : List ℤ) : ℤ := t + blk.sum

example (bs : List (List ℤ)) (t : ℤ) (seen : List ℤ) (h : t = seen.sum) :
    bs.foldl blkSum t = (seen ++ bs.flatten).sum := by
  induction bs generalizing t seen with
    | nil => simpa using h
    | cons blk rest ih => ?_
  rw [List.foldl_cons, List.flatten_cons, ← List.append_assoc]
  exact ih _ _ (by rw [blkSum, h, List.sum_append])

/-! ### W3. A common factor `c ≠ 0` cancels from a weighted average: R11, R20, R21, R23 -/
example (S c : ℝ) (hc : c ≠ 0) (v : Fin 2 → ℝ) : (1 / (c * S)) • c • v = (1 / S) • v := by
  rw [smul_smul]
  rw [one_div_mul_eq_div]
  rw [div_mul_cancel_left₀ hc]
  rw [one_div]

/-! ### W4. A running min never exceeds its start: R13, then R26 (it uses `ih` at `min m y`) -/
example (xs : List ℝ) (m : ℝ) : xs.foldl min m ≤ m := by
  induction xs generalizing m with
    | nil => simp
    | cons y ys ih => ?_
  grind

end H200Guide
