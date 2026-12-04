/- Guide for H185 (LRU is a stack algorithm: no Belady anomaly).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
The unfolding entries use objects of their own, NOT LRU: E166's `capped` (restated over ℕ) and E168's unbounded
cache `coldMisses`.
Part W: worked combinations on objects that are NOT the exercise's.
Assumed: Lean basics (E001–E033) and E168 (cache simulators, and LRU's `lruStep`/`lruMisses`).
-/
import Mathlib

namespace H185Guide

/-- E166's placeholder `capped`, restated over ℕ (E166 has it over ℝ): `x + 1`, capped at `c`. -/
def capped (c x : ℕ) : ℕ := min c (x + 1)

/-- E168's placeholder: misses of an unbounded cache; `seen` is what it holds, `σ` the requests. -/
def coldMisses : List ℕ → List ℕ → ℕ
  | _, [] => 0
  | seen, x :: σ => (if x ∈ seen then 0 else 1) + coldMisses (x :: seen) σ

/-! # Part R · Reference entries -/

/-! ## Unfolding definitions -/

/-! ### R1. `rw [d]` (a definition with no pattern matching) · goal: the name `d` → its body -/
example (c x : ℕ) (P : ℕ → Prop) (h : P (min c (x + 1))) : P (capped c x) := by
  rw [capped]
  exact h

/-! ### R2. `rw [d]` (a definition by pattern matching) · goal: one call on `x :: σ` (or on `[]`)
→ the right-hand side of that case. Each `rw [d]` unfolds the calls that match the first one
found; a second call with other arguments needs a second `rw [d]`. -/
example (seen σ : List ℕ) (x : ℕ) (P : ℕ → Prop)
    (h : P ((if x ∈ seen then 0 else 1) + coldMisses (x :: seen) σ)) :
    P (coldMisses seen (x :: σ)) := by
  rw [coldMisses]
  exact h

/-! ## Cutting lists: `List.take` -/

/-! ### R3. `List.take_take` · goal: two cuts → one cut at `min` of the two lengths -/
example {α : Type} (i j : ℕ) (l : List α) (P : List α → Prop) (h : P (l.take (min i j))) :
    P ((l.take j).take i) := by
  rw [List.take_take]
  exact h

/-! ### R4. `Nat.min_eq_left (Nat.le_succ k)` · goal: `min k (k + 1)` → `k`
`Nat.min_eq_left : a ≤ b → min a b = a`, and `Nat.le_succ k : k ≤ k + 1` is its hypothesis. -/
example (k : ℕ) (P : ℕ → Prop) (h : P k) : P (min k (k + 1)) := by
  rw [Nat.min_eq_left (Nat.le_succ k)]
  exact h

/-! ### R5. `Nat.min_self` · goal: `min a a` → `a` -/
example (a : ℕ) (P : ℕ → Prop) (h : P a) : P (min a a) := by
  rw [Nat.min_self]
  exact h

/-! ## Induction on a list -/

/-! ### R6. `induction l generalizing k with | nil => ?_ | cons y l ih => ?_` · goal list and
context: a goal about `l` → one for `[]` and one for `y :: l`. `generalizing k` makes the
hypothesis `ih` hold for EVERY `k`, not only the `k` of the goal. -/
example {α : Type} (P : List α → ℕ → Prop) (h0 : ∀ k, P [] k)
    (hs : ∀ y l, (∀ k, P l k) → ∀ k, P (y :: l) k) (l : List α) (k : ℕ) : P l k := by
  induction l generalizing k with | nil => ?_ | cons y l ih => ?_
  · exact h0 k
  exact hs y l ih k

/-! ### R7. `List.take_succ_cons` · goal: `(a :: as).take (i + 1)` → `a :: as.take i`
The length must be written `i + 1`: a plain `k` does not match (split it with R12 first). -/
example {α : Type} (a : α) (as : List α) (i : ℕ) (P : List α → Prop) (h : P (a :: as.take i)) :
    P ((a :: as).take (i + 1)) := by
  rw [List.take_succ_cons]
  exact h

/-! ## Case splits and erasing (`List.erase` removes the first copy) -/

/-! ### R8. `by_cases h : y = x` · goal list: one goal with `h : y = x`, one with `h : ¬y = x` -/
example {α : Type} (x y : α) (P : Prop) (hp : y = x → P) (hn : ¬y = x → P) : P := by
  by_cases h : y = x
  · exact hp h
  · exact hn h

/-! ### R9. `subst h` · context: `h : y = x` is used up, and `x` is replaced by `y` everywhere -/
example {α : Type} (x y : α) (P : α → α → Prop) (hp : ∀ a, P a a) (h : y = x) : P x y := by
  subst h
  exact hp y

/-! ### R10. `List.erase_cons_head` · goal: `(a :: l).erase a` → `l` -/
example {α : Type} [DecidableEq α] (a : α) (l : List α) (P : List α → Prop) (h : P l) :
    P ((a :: l).erase a) := by
  rw [List.erase_cons_head]
  exact h

/-! ### R11. `List.erase_cons_tail (by simpa using hy)` · goal: `(b :: l).erase a` → `b :: l.erase a`
Its hypothesis is `¬(b == a) = true` (Boolean equality); `simpa using hy` turns `hy : ¬b = a` into it. -/
example {α : Type} [DecidableEq α] (a b : α) (l : List α) (hy : ¬b = a) (P : List α → Prop)
    (h : P (b :: l.erase a)) : P ((b :: l).erase a) := by
  rw [List.erase_cons_tail (by simpa using hy)]
  exact h

/-! ### R12. `cases k with | zero => ?_ | succ k => ?_` · goal list: a goal about `k : ℕ` → one for
`0` and one for `k + 1`, with no hypothesis (unlike R6). -/
example (P : ℕ → Prop) (h0 : P 0) (hs : ∀ k, P (k + 1)) (k : ℕ) : P k := by
  cases k with | zero => ?_ | succ k => ?_
  · exact h0
  exact hs k

/-! ## Using hypotheses, `if`, and counts -/

/-! ### R13. `have h := ih t` · context: a `∀` hypothesis (or a proved lemma) used at one value `t` -/
example {α : Type} (Q : List α → Prop) (ih : ∀ d, Q d) (t : List α) (G : Prop) (hg : Q t → G) :
    G := by
  have h := ih t
  exact hg h

/-! ### R14. `rw [if_pos hx]`, `rw [if_neg hx]` · goal: an `if` whose condition is `hx` (or `¬`) →
its branch -/
example {α : Type} [DecidableEq α] (x : α) (l : List α) (hx : x ∈ l) (P : ℕ → Prop) (h : P 0) :
    P (if x ∈ l then 0 else 1) := by
  rw [if_pos hx]
  exact h

example {α : Type} [DecidableEq α] (x : α) (l : List α) (hx : x ∉ l) (P : ℕ → Prop) (h : P 1) :
    P (if x ∈ l then 0 else 1) := by
  rw [if_neg hx]
  exact h

/-! ### R15. `List.mem_of_mem_take` · `a ∈ l.take i → a ∈ l`: a page in a prefix is in the list -/
example {α : Type} (a : α) (i : ℕ) (l : List α) (hx : a ∈ l.take i) : a ∈ l := by
  exact List.mem_of_mem_take hx

/-! ### R16. `split_ifs` · goal list: one goal per branch of the `if`s in the goal; the condition
(or its negation) is added as an unnamed `h✝` -/
example {α : Type} [DecidableEq α] (x : α) (l : List α) (P : ℕ → Prop) (h0 : P 0) (h1 : P 1) :
    P (if x ∈ l then 0 else 1) := by
  split_ifs
  · exact h0
  · exact h1

/-! ### R17. `omega` · closes linear arithmetic over `ℕ`. A term it does not understand, such as
`f a`, is an atom: one unknown number, the same every time it appears. -/
example (f : ℕ → ℕ) (a b : ℕ) (h1 : f a ≤ f b) : 0 + f a ≤ 1 + f b := by
  omega

/-! ### R18. `rw [List.take_nil] at h` · context: `[].take i` → `[]` inside `h` -/
example {α : Type} (i : ℕ) (Q : List α → Prop) (h : Q (([] : List α).take i)) : Q [] := by
  rw [List.take_nil] at h
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Cut, map, cut: induction generalizing the length (R6, R7, R2 on `List.map`, R12) -/
example {α β : Type} (f : α → β) (d : List α) (k : ℕ) :
    ((d.take (k + 1)).map f).take k = (d.map f).take k := by
  induction d generalizing k with | nil => ?_ | cons y d ih => ?_
  · rfl
  rw [List.take_succ_cons, List.map, List.map]
  cases k with | zero => ?_ | succ k => ?_
  · rfl
  rw [List.take_succ_cons, List.take_succ_cons, ih]

/-! ### W2. A cut cache never misses less: induction generalizing the start state and the length
(R6, R2, R13, R18's `at h`, R8, R14, R15, R16, R17) -/
example (c σ : List ℕ) (k : ℕ) : coldMisses c σ ≤ coldMisses (c.take k) σ := by
  induction σ generalizing c k with | nil => ?_ | cons x σ ih => ?_
  · rw [coldMisses, coldMisses]
  rw [coldMisses, coldMisses]
  have h1 := ih (x :: c) (k + 1)
  rw [List.take_succ_cons] at h1
  by_cases hx : x ∈ c.take k
  · rw [if_pos hx, if_pos (List.mem_of_mem_take hx)]
    omega
  rw [if_neg hx]
  split_ifs
  all_goals omega

end H185Guide
