/- Guide for M193 (A DFA that computes a binary number mod 3).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a DFA that counts letters mod 4,
a sum written with `foldl`).
Assumed: Lean basics.
-/
import Mathlib.Computability.DFA
import Mathlib.Tactic

namespace M193Guide

/-- Counts the letters read, mod 4: the state goes 0 → 1 → 2 → 3 → 0 → …, whatever the letter is. -/
def len4 : DFA Bool (Fin 4) where
  step s _ := ⟨(s.val + 1) % 4, Nat.mod_lt _ (by decide)⟩
  start := 0
  accept := {0}

/-- The words whose length is a multiple of 4. -/
def fourfold : Language Bool := {w | w.length % 4 = 0}

/-- The sum of a list, read from the left with a running total that starts at 0. -/
def total (w : List ℕ) : ℕ := w.foldl (fun n d => n + d) 0

/-! # Part R · Reference entries -/

/-! ## Induction on the last letter -/

/-! ### R1. `intro w` · context gains `w`; goal `∀ w, Q w` → `Q w` -/
example {α : Type} (Q : List α → Prop) (h : ∀ w, Q w) : ∀ w, Q w := by
  intro w
  exact h w

/-! ### R2. `induction w using List.reverseRecOn` · goal list: one goal → two goals
Case `nil`: the empty word. Case `append_singleton`: a word `w ++ [a]` with last letter `a`, and
`ih : Q w` for the word without it. The entry writes `=> ?_` so that both cases show up as goals; in
the exercise you may put the tactics right after each `=>` instead. -/
example {α : Type} (Q : List α → Prop) (h0 : Q []) (h1 : ∀ w a, Q w → Q (w ++ [a])) (w : List α) :
    Q w := by
  induction w using List.reverseRecOn with | nil => ?_ | append_singleton w a ih => ?_
  · exact h0
  · exact h1 w a ih

/-! ## One more letter: the DFA -/

/-! ### R3. `DFA.eval_append_singleton` · goal: state after `w ++ [a]` → one `step` from the state after `w` -/
example {α σ : Type} (M : DFA α σ) (w : List α) (a : α) (P : σ → Prop) (h : P (M.step (M.eval w) a)) :
    P (M.eval (w ++ [a])) := by
  rw [DFA.eval_append_singleton]
  exact h

/-! ### R4. `rfl` · closes an equation whose two sides compute to the same thing
Lean unfolds the definition `len4` to find its `step` and `start`. -/
example (s : Fin 4) (b : Bool) : (len4.step s b).val = (s.val + 1) % 4 := by
  rfl

example : (len4.eval []).val = ([] : List Bool).length % 4 := by
  rfl

/-! ## One more letter: a `foldl` -/

/-! ### R5. `unfold f` · goal: the name `f` → its body, everywhere in the goal -/
example (w : List ℕ) (P : ℕ → Prop) (h : P (w.foldl (fun n d => n + d) 0)) : P (total w) := by
  unfold total
  exact h

/-! ### R6. `List.foldl_append` · goal: fold over `u ++ v` → fold over `v`, starting from the fold over `u` -/
example {α β : Type} (f : β → α → β) (c : β) (u v : List α) (P : β → Prop)
    (h : P (List.foldl f (List.foldl f c u) v)) : P (List.foldl f c (u ++ v)) := by
  rw [List.foldl_append]
  exact h

/-! ### R7. `List.foldl_cons`, then `List.foldl_nil` · goal: fold over `[a]` → one application of `f` -/
example {α β : Type} (f : β → α → β) (c : β) (a : α) (P : β → Prop) (h : P (f c a)) :
    P (List.foldl f c [a]) := by
  rw [List.foldl_cons]
  rw [List.foldl_nil]
  exact h

/-! ## Arithmetic with `%` -/

/-! ### R8. `omega` · closes linear arithmetic over `ℕ`, with `%` by a numeral
It uses the equations in the context by itself, here `hr`. An `if … then … else …` over `ℕ` counts as one unknown
number. That is enough here, because the same `if` stands on both sides. -/
example (a r : ℕ) (b : Bool) (hr : r = a % 5) :
    (3 * r + if b then 2 else 0) % 5 = (3 * a + if b then 2 else 0) % 5 := by
  omega

/-! ## From languages to states -/

/-! ### R9. `ext w` · goal `L = K` (languages) → context gains the word `w`, goal is an `↔` -/
example {α : Type} (L K : Language α) (h : ∀ w, w ∈ L ↔ w ∈ K) : L = K := by
  ext w
  exact h w

/-! ### R10. `DFA.mem_accepts` · goal: `w` is accepted → the state after `w` is an accepting state -/
example {α σ : Type} (M : DFA α σ) (w : List α) (P : Prop → Prop) (h : P (M.eval w ∈ M.accept)) :
    P (w ∈ M.accepts) := by
  rw [DFA.mem_accepts]
  exact h

/-! ### R11. `change T` · goal → `T`, if the two are equal by unfolding definitions
`len4.accept` unfolds to `{0}`, membership in `{0}` to `= 0`, and `w ∈ fourfold` to its condition. -/
example (w : List Bool) (h : len4.eval w = 0 ↔ w.length % 4 = 0) :
    len4.eval w ∈ len4.accept ↔ w ∈ fourfold := by
  change len4.eval w = 0 ↔ w.length % 4 = 0
  exact h

/-! ### R12. `Fin.val_eq_zero_iff` · goal: `↑s = 0` in `ℕ` → `s = 0` in `Fin (n + 1)` -/
example {n : ℕ} (s : Fin (n + 1)) (P : Prop → Prop) (h : P (s = 0)) : P (s.val = 0) := by
  rw [Fin.val_eq_zero_iff]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. The value of a `foldl` after one more element: R5, R6, R7
`rw` closes the last goal by itself, because both sides have become the same. -/
example (w : List ℕ) (d : ℕ) : total (w ++ [d]) = total w + d := by
  unfold total
  rw [List.foldl_append]
  rw [List.foldl_cons, List.foldl_nil]

/-! ### W2. A state invariant for every word: R2, then R3 and R4 for the state, R8 for the `%` -/
theorem len4_inv (w : List Bool) : (len4.eval w).val = w.length % 4 := by
  induction w using List.reverseRecOn with | nil => ?_ | append_singleton w b ih => ?_
  · rfl
  have hs : (len4.eval (w ++ [b])).val = ((len4.eval w).val + 1) % 4 := by
    rw [DFA.eval_append_singleton]; rfl
  rw [List.length_append, List.length_singleton]
  omega

/-! ### W3. From the invariant to the language: R9, R10, R11, the invariant right to left, R12 -/
example : len4.accepts = fourfold := by
  ext w
  rw [DFA.mem_accepts]
  change len4.eval w = 0 ↔ w.length % 4 = 0
  rw [← len4_inv w]
  rw [Fin.val_eq_zero_iff]

/-! ### W4. Why not plain `induction w`? It splits off the FIRST letter
The running total has already moved to `0 + d`, but `ih` speaks only about a fold that starts at 0,
so `ih` does not apply. Here `h` stands for the missing, more general fact. -/
example (w : List ℕ) (h : ∀ (c : ℕ) (v : List ℕ), List.foldl (fun n d => n + d) c v = c + v.sum) :
    List.foldl (fun n d => n + d) 0 w = w.sum := by
  induction w with | nil => ?_ | cons d w ih => ?_
  · rfl
  rw [List.foldl_cons]
  rw [h, List.sum_cons, Nat.zero_add]

end M193Guide
