/- Guide for H199 (Welford and Chan: one-pass and parallel variance equal the two-pass formula).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's: a shifted sum
`∑ (x + c)`, the plain average `avg xs = xs.sum / xs.length`, and a (count, total) accumulator `Acc`
run by a fold.
Assumed: Lean basics (E001–E033), and M342 for a fold whose start state is kept general.
-/
import Mathlib

namespace H199Guide

/-! # Part R · Reference entries -/

/-! ## Induction on a list -/

/-! ### R1. `induction xs with | nil => ?_ | cons y ys ih => ?_` · goal → two goals
The `cons` goal is about `y :: ys` and has `ih`, the statement for `ys`. The `?_` arms leave both
cases as goals, so the infoview shows them. -/
example (P : List ℝ → Prop) (h0 : P []) (hs : ∀ y ys, P ys → P (y :: ys)) (xs : List ℝ) : P xs := by
  induction xs with | nil => ?_ | cons y ys ih => ?_
  · exact h0
  · exact hs y ys ih

/-! ### R2. `simp only [List.map_cons, List.sum_cons, List.length_cons]` · goal: one element out
`map f (y :: ys) = f y :: map f ys`, `(y :: l).sum = y + l.sum`, `(y :: l).length = l.length + 1`.
Add `ih` to the list and it rewrites the `ys` part too, even under the `map`'s `fun`. -/
example (f : ℝ → ℝ) (y : ℝ) (ys : List ℝ) (P : ℝ → ℕ → Prop)
    (h : P (f y + (ys.map f).sum) (ys.length + 1)) :
    P ((y :: ys).map f).sum (y :: ys).length := by
  simp only [List.map_cons, List.sum_cons, List.length_cons]
  exact h

/-! ### R3. `push_cast` · goal: casts moved inward, `↑(n + 1)` → `↑n + 1` -/
example (n : ℕ) (P : ℝ → Prop) (h : P ((n : ℝ) + 1)) : P ((n + 1 : ℕ) : ℝ) := by
  push_cast
  exact h

/-! ### R4. On `[]`, `simp` evaluates everything to 0 · `List.sum_nil`, `List.length_nil`, `div_zero`
`[].sum = 0` and `↑[].length = 0`, and Lean's division has `x / 0 = 0`. -/
example (P : ℝ → Prop) (h : P 0) : P (([] : List ℝ).sum / ([] : List ℝ).length) := by
  simp
  exact h

/-! ## Taking a definition apart, splitting on the empty list -/

/-! ### R5. `obtain ⟨h1, h2, h3⟩ := h` · context: `h : A ∧ B ∧ C` → three hypotheses
It looks through a definition: `h : Unit3 x` below is `0 ≤ x ∧ x ≤ 1 ∧ x ≠ 2` by definition. -/
def Unit3 (x : ℝ) : Prop := 0 ≤ x ∧ x ≤ 1 ∧ x ≠ 2
example (x : ℝ) (h : Unit3 x) : x ≤ 1 := by
  obtain ⟨h1, h2, h3⟩ := h
  exact h2

/-! ### R6. `by_cases hne : xs = []` · goal list: one goal → two, with `hne : xs = []` / `hne : ¬xs = []` -/
example (xs : List ℝ) (P : List ℝ → Prop) (h0 : P []) (h1 : xs ≠ [] → P xs) : P xs := by
  by_cases hne : xs = []
  · rw [hne]
    exact h0
  · exact h1 hne

/-! ### R7. `subst hne` · context and goal: `hne : xs = []` is used up, `xs` becomes `[]` everywhere -/
example (xs : List ℝ) (a : ℝ) (P : List ℝ → ℝ → Prop) (ha : a = xs.sum) (h : ∀ b, b = [].sum → P [] b)
    (hne : xs = []) : P xs a := by
  subst hne
  exact h a ha

/-! ### R8. `have hl : (xs.length : ℝ) ≠ 0 := by simpa using hne` · context gains `hl`
`simpa` simplifies the goal `¬↑xs.length = 0` (`Nat.cast_eq_zero`, `List.length_eq_zero_iff`) to
`¬xs = []`, which is `hne`. `field_simp` (R11) needs `hl` in this form, as a real number. -/
example (xs : List ℝ) (hne : ¬xs = []) (P : Prop) (h : (xs.length : ℝ) ≠ 0 → P) : P := by
  have hl : (xs.length : ℝ) ≠ 0 := by simpa using hne
  exact h hl

/-! ## What `simp` does by itself on these goals -/

/-! ### R9. `simp [d]` on a structure built with `⟨…⟩` · goal: `(⟨a, b⟩ : S).f` → `a`
Unfold `d`, then read each field of the anonymous constructor. With `@[ext]` (R18) the structure also
gets `Acc.ext`. -/
@[ext] structure Acc where
  cnt : ℕ
  tot : ℝ

def bump (s : Acc) (x : ℝ) : Acc := ⟨s.cnt + 1, s.tot + x⟩

example (s : Acc) (x : ℝ) (P : ℕ → ℝ → Prop) (h : P (s.cnt + 1) (s.tot + x)) :
    P (bump s x).cnt (bump s x).tot := by
  simp [bump]
  exact h

/-! ### R10. `List.length_append`, `List.sum_append`, `List.map_append` · goal: `xs ++ [x]` split
`simp` uses them by itself, together with `List.length_singleton`, `List.sum_singleton` and the casts
`Nat.cast_add`, `Nat.cast_one`. -/
example (xs : List ℝ) (x : ℝ) (P : ℝ → ℝ → Prop) (h : P (xs.sum + x) (↑xs.length + 1)) :
    P (xs ++ [x]).sum ((xs ++ [x]).length : ℝ) := by
  simp
  exact h

/-! ### R11. `field_simp` · goal: denominators cleared, given `hl : d ≠ 0` in the context
It multiplies out every denominator it can prove nonzero (`hl`; `↑n + 1 ≠ 0` it finds itself), and
may close the goal on its own. What is left is for `ring`. -/
example (a b c d : ℝ) (hl : d ≠ 0) (h : a + d * b = c) : a / d + b = c / d := by
  field_simp
  exact h

/-! ## Folds -/

/-! ### R12. `induction xs generalizing s p with` · `ih` holds for every `s` and `p`
`generalizing` takes `s` and `p` out of the context first (with every hypothesis that mentions them;
here there is none), so `ih` starts with `∀ (s : ℕ) (p : List ℕ), …` and both come back in each case. -/
example (Q : ℕ → List ℕ → List ℕ → Prop) (h0 : ∀ s p, Q s p [])
    (hs : ∀ y ys, (∀ s p, Q s p ys) → ∀ s p, Q s p (y :: ys)) (xs : List ℕ) (s : ℕ) (p : List ℕ) :
    Q s p xs := by
  induction xs generalizing s p with | nil => ?_ | cons y ys ih => ?_
  · exact h0 s p
  · exact hs y ys ih s p

/-! ### R13. `List.foldl_nil`, `List.foldl_cons` · goal: run zero steps, or the first step
`foldl f b [] = b` and `foldl f b (a :: l) = foldl f (f b a) l`. -/
example {α β : Type} (f : β → α → β) (b : β) (a : α) (l : List α) (P : β → β → Prop)
    (h : P b (l.foldl f (f b a))) : P ([].foldl f b) ((a :: l).foldl f b) := by
  rw [List.foldl_nil, List.foldl_cons]
  exact h

/-! ### R14. `List.append_nil`, `List.append_cons` · goal: regroup a prefix
`as ++ [] = as`, `as ++ b :: bs = as ++ [b] ++ bs`. -/
example {α : Type} (as bs : List α) (b : α) (P : List α → List α → Prop)
    (h : P as (as ++ [b] ++ bs)) : P (as ++ []) (as ++ b :: bs) := by
  rw [List.append_nil, List.append_cons]
  exact h

/-! ### R15. `exact h` up to unfolding · closes the goal
`total xs` is `xs.foldl (· + ·) 0` by definition, and `[] ++ xs` computes to `xs`, so `exact` accepts
`h` as it is: no `rw` is needed first. -/
def total (xs : List ℕ) : ℕ := xs.foldl (· + ·) 0
example (xs : List ℕ) (Q : ℕ → List ℕ → Prop) (h : Q (xs.foldl (· + ·) 0) ([] ++ xs)) :
    Q (total xs) xs := by
  exact h

/-! ## Deciding an `if`, equal structures, rewriting one sum -/

/-! ### R16. `simp [hx]` decides an `if` · goal: `if c then a else b` → `b` once `c` simplifies to `False`
Here `xs.length + ys.length = 0` becomes `xs = [] ∧ ys = []` (`Nat.add_eq_zero`,
`List.length_eq_zero_iff`), and `hx : ¬xs = []` makes it `False`. -/
example (xs ys : List ℝ) (a b : ℝ) (hx : ¬xs = []) (P : ℝ → Prop) (h : P b) :
    P (if xs.length + ys.length = 0 then a else b) := by
  simp [hx]
  exact h

/-! ### R17. `rw [lemma]` whose left side is a `map` over `fun x => …` · goal: only a sum of that shape
`rw` matches the pattern `(List.map (fun x => x + ?c) ?xs).sum`; `(xs.map fun x => x * 2).sum` has another
shape, so it is left alone. W1 proves `sum_shift`. -/
theorem sum_shift (xs : List ℝ) (c : ℝ) :
    (xs.map fun x => x + c).sum = xs.sum + xs.length * c := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    push_cast
    ring

example (xs : List ℝ) (c : ℝ) (P : ℝ → ℝ → Prop) (h : P (xs.map fun x => x * 2).sum (xs.sum + xs.length * c)) :
    P (xs.map fun x => x * 2).sum (xs.map fun x => x + c).sum := by
  rw [sum_shift]
  exact h

/-! ### R18. `ext` on a structure marked `@[ext]` · goal `s = t` → one goal per field -/
example (s t : Acc) (h1 : s.cnt = t.cnt) (h2 : s.tot = t.tot) : s = t := by
  ext
  · exact h1
  · exact h2

/-! # Part W · Worked combinations -/

/-! ### W1. A sum identity by induction: R1 → R2 (with `ih`) → R3 → `ring` (the proof of `sum_shift`) -/
example (xs : List ℝ) (c : ℝ) :
    (xs.map fun x => 2 * x + c).sum = 2 * xs.sum + xs.length * c := by
  induction xs with
  | nil => simp
  | cons y ys ih => ?_
  simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
  push_cast
  ring

/-! ### W2. The average after one more value: R6 → R7, R4 | R8 → R10 → R11 → `ring`
`avg [] = 0` by `x / 0 = 0`, so the empty case is separate. -/
noncomputable def avg (xs : List ℝ) : ℝ := xs.sum / xs.length

example (xs : List ℝ) (x : ℝ) :
    (avg (xs ++ [x]) - avg xs) * (xs.length + 1) = x - avg xs := by
  by_cases hne : xs = []
  · subst hne
    simp [avg]
  have hl : (xs.length : ℝ) ≠ 0 := by simpa using hne
  simp [avg]
  field_simp
  ring

/-! ### W3. A fold that keeps a representation, from any start state: R12 → R13 → R14 → `exact ih …`
`CRep s xs` says the accumulator holds the count and total of `xs`. -/
def CRep (s : Acc) (xs : List ℝ) : Prop := s.cnt = xs.length ∧ s.tot = xs.sum

theorem bump_crep {s : Acc} {xs : List ℝ} (x : ℝ) (h : CRep s xs) : CRep (bump s x) (xs ++ [x]) := by
  obtain ⟨h1, h2⟩ := h
  simp [CRep, bump, h1, h2]

example (xs : List ℝ) (s : Acc) (p : List ℝ) (h : CRep s p) : CRep (xs.foldl bump s) (p ++ xs) := by
  induction xs generalizing s p with
  | nil =>
    rw [List.foldl_nil, List.append_nil]
    exact h
  | cons y ys ih => ?_
  rw [List.foldl_cons, List.append_cons]
  exact ih (bump s y) (p ++ [y]) (bump_crep y h)

end H199Guide
