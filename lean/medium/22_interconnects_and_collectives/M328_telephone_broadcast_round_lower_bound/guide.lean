/- Guide for M328 (Broadcast in the telephone model needs ⌈log₂ n⌉ rounds, and 3 suffice for 8 nodes).
Part R: one reference entry per tactic, command or library name the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (one node joining per round, a
6-node set, base 3).
Assumed: Lean basics.
-/
import Mathlib

namespace M328Guide

/-! # Part R · Reference entries -/

/-! ## Induction over a list of rounds -/

/-! ### R1. `induction l generalizing s with | nil => … | cons x l ih => …` · goal list: one goal per
constructor of `List`; `ih` holds for EVERY `s`
`generalizing s` takes `s` out of the context before inducting, so the IH starts with `∀ s`. -/
example {α β : Type} (P : List α → β → Prop) (l : List α) (s : β)
    (H0 : ∀ s, P [] s) (H1 : ∀ x l s, (∀ s', P l s') → P (x :: l) s) : P l s := by
  induction l generalizing s with
    | nil => ?_
    | cons x l ih => ?_
  exact H0 s
  exact H1 x l s ih

/-! ### R2. `rw [D]` · goal: a defined name → its body
For a definition by pattern matching, `rw` uses the equation of the pattern that matches: here the
`[]` equation in the first example and the `f :: fs` equation in the second. -/
def walk : List (Fin 6 → Fin 6) → Fin 6 → Fin 6
  | [], v => v
  | f :: fs, v => walk fs (f v)

example (v : Fin 6) (P : Fin 6 → Prop) (h : P v) : P (walk [] v) := by
  rw [walk]
  exact h

example (f : Fin 6 → Fin 6) (fs : List (Fin 6 → Fin 6)) (v : Fin 6) (P : Fin 6 → Prop)
    (h : P (walk fs (f v))) : P (walk (f :: fs) v) := by
  rw [walk]
  exact h

/-! ## Counting a finite set -/

/-! ### R3. `Finset.card_union_le s t` · `(s ∪ t).card ≤ s.card + t.card` · context, with `have` -/
example {α : Type} [DecidableEq α] (s t : Finset α) (G : Prop) (g : (s ∪ t).card ≤ s.card + t.card → G) :
    G := by
  have hu := Finset.card_union_le s t
  exact g hu

/-! ### R4. `Finset.card_image_le` · `(s.image f).card ≤ s.card` · context, with `have`
Its arguments are implicit (in `{…}`), so name them: `(s := …) (f := …)`. -/
example {α β : Type} [DecidableEq β] (s : Finset α) (f : α → β) (G : Prop)
    (g : (Finset.image f s).card ≤ s.card → G) : G := by
  have hi := Finset.card_image_le (s := s) (f := f)
  exact g hi

/-! ### R5. `omega` · closes linear arithmetic over `ℕ`, treating each `.card` as an unknown
The unknowns must be written the same way in the goal and in the hypotheses. -/
example {α : Type} [DecidableEq α] (A B : Finset α) (h1 : (A ∪ B).card ≤ A.card + B.card)
    (h2 : B.card ≤ A.card) : (A ∪ B).card ≤ 2 * A.card := by
  omega

/-! ## Chaining inequalities -/

/-! ### R6. `calc` · goal `a ≤ d` → one goal per step; `=` and `≤` steps mix
Each step is `_ ≤ e := proof` (or `=`), where `_` is the previous right side. -/
example (a b c d : ℕ) (h1 : a = b) (h2 : b ≤ c) (h3 : c ≤ d) : a ≤ d := by
  calc a = b := h1
    _ ≤ c := h2
    _ ≤ d := h3

/-! ### R7. `Nat.mul_le_mul_left k` · `m ≤ n → k * m ≤ k * n` · a term for a `calc` step -/
example (k m n : ℕ) (h : m ≤ n) : k * m ≤ k * n := by
  exact Nat.mul_le_mul_left k h

/-! ### R8. `List.length_cons` · `(x :: l).length = l.length + 1` · goal -/
example {α : Type} (x : α) (l : List α) (P : ℕ → Prop) (h : P (l.length + 1)) :
    P (x :: l).length := by
  rw [List.length_cons]
  exact h

/-! ## Ceiling logarithm and cardinalities -/

/-! ### R9. `Nat.clog_le_iff_le_pow` · `1 < b → (Nat.clog b x ≤ y ↔ x ≤ b ^ y)` · goal
`Nat.clog b x` is the least `k` with `x ≤ b ^ k`, that is ⌈log_b x⌉. Prove `1 < b` with `(by norm_num)`. -/
example (x y : ℕ) (h : x ≤ 2 ^ y) : Nat.clog 2 x ≤ y := by
  rw [Nat.clog_le_iff_le_pow (by norm_num)]
  exact h

/-! ### R10. `rw [h] at hb` · context: rewrites inside the hypothesis `hb` instead of the goal -/
example {α : Type} (s t : Finset α) (n : ℕ) (h : s = t) (hb : s.card ≤ n) : t.card ≤ n := by
  rw [h] at hb
  exact hb

/-! ### R11. `Finset.card_univ` · `Finset.univ.card = Fintype.card α` · goal or context
`Fintype.card α` is the number of elements of the finite type `α`. -/
example {α : Type} [Fintype α] (P : ℕ → Prop) (h : P (Fintype.card α)) :
    P (Finset.univ : Finset α).card := by
  rw [Finset.card_univ]
  exact h

/-! ### R12. `Finset.card_singleton`, then `mul_one` · `({a} : Finset α).card = 1`, `k * 1 = k` -/
example {α : Type} (a : α) (k : ℕ) (P : ℕ → Prop) (h : P k) : P (k * ({a} : Finset α).card) := by
  rw [Finset.card_singleton]
  rw [mul_one]
  exact h

/-! ## Concrete sets -/

/-! ### R13. `#eval e` · no goal: Lean prints the value of `e` (hover over `#eval`)
A `Finset` prints its elements in no fixed order: the first line prints `{0, 3, 1}`. `l.take k` is the
first `k` entries of `l`, so mapping it over `List.range 4` lists the prefixes of a 3-entry list: use it
to print the state after each step. -/
#eval (({0, 3} : Finset (Fin 6)) ∪ {1})
#eval (List.range 4).map fun k => ([5, 1, 4] : List ℕ).take k

/-! ### R14. `decide` · closes an equation between concrete finite sets of `Fin n`
Lean evaluates both sides, including `Finset.image` and functions defined by pattern matching. -/
example : (({0, 3} : Finset (Fin 6)) ∪ ({0, 3} : Finset (Fin 6)).image (· + 1)) = {0, 1, 3, 4} := by
  decide

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. One new node per round: the set grows by at most one per round
R1; `simp` with the name for `[]`; R2 and R8 for `a :: as`, the one-step fact with `Finset.card_insert_le`
(`(insert a s).card ≤ s.card + 1`), the IH at the NEW set, and R5. -/
def joinAll {α : Type} [DecidableEq α] : List α → Finset α → Finset α
  | [], A => A
  | a :: as, A => joinAll as (insert a A)

example {α : Type} [DecidableEq α] (as : List α) (A : Finset α) :
    (joinAll as A).card ≤ A.card + as.length := by
  induction as generalizing A with
    | nil => ?_
    | cons a as ih => ?_
  simp [joinAll]
  rw [joinAll, List.length_cons]
  have h1 := Finset.card_insert_le a A
  have h2 := ih (insert a A)
  omega

/-! ### W2. The logarithm step in base 3: R9, then R12's `mul_one` used `at h` (the R10 form) -/
example (n k : ℕ) (h : n ≤ 3 ^ k * 1) : Nat.clog 3 n ≤ k := by
  rw [Nat.clog_le_iff_le_pow (by norm_num)]
  rw [mul_one] at h
  exact h

end M328Guide
