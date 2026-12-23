/- Guide for H182 (EDF meets every deadline under the processor-demand condition).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`G` stands for "the rest of your goal": the step changes only the part shown inside `G (…)`. `Q` is a
goal the step leaves alone. The hypotheses `g` and `q` are only there to finish an example.
Part W: worked combinations on objects that are NOT the exercise's (coin jars, shop prices, a water tank).
Assumed: Lean basics.
-/
import Mathlib

namespace H182Guide

/-! # Part R · Reference entries -/

/-! ## A quantity defined by recursion on time -/

/-- The water in a tank after `n` steps: it starts at `v`, and a step adds 2 when the tap is open. -/
def tank (v : ℕ) (tap : ℕ → Bool) : ℕ → ℕ
  | 0 => v
  | n + 1 => tank v tap n + (if tap n = true then 2 else 0)

/-! ### R1. `induction n with | zero => ?_ | succ n ih => ?_` · goal → a goal for `0` and one for `n + 1`
Case `succ` gains the induction hypothesis `ih`. The entry writes `=> ?_` so that both cases show up as
goals; in the exercise you may put the tactics right after each `=>` instead. -/
example (p : ℕ → Prop) (h0 : p 0) (h1 : ∀ m, p m → p (m + 1)) (n : ℕ) : p n := by
  induction n with | zero => ?_ | succ n ih => ?_
  · exact h0
  · exact h1 n ih

/-! ### R2. `rw [tank]` · goal: one step of a recursive definition is unfolded -/
example (v n : ℕ) (tap : ℕ → Bool) (G : ℕ → Prop)
    (g : G (tank v tap n + if tap n = true then 2 else 0)) : G (tank v tap (n + 1)) := by
  rw [tank]
  exact g

/-! ### R3. `omega` · closes linear goals in `ℕ` and `ℤ`, with truncated `-`
A whole `if` over `ℕ` counts as one unknown number. That is enough here: `x` minus any number is at most `x`.
When the value of the `if` matters, split it first (R14). -/
example (x y : ℕ) (b : Bool) (h : x ≤ y) : (x - if b = true then 1 else 0) ≤ y := by
  omega

/-! ### R4. `unfold cost at h ⊢` · context and goal: the name of a definition → its body -/
def cost (x y : ℕ) : ℕ := 3 * x + y
example (x y : ℕ) (G : ℕ → Prop) (h : cost x y = 5) (g : 3 * x + y = 5 → G (3 * x + y)) :
    G (cost x y) := by
  unfold cost at h ⊢
  exact g h

/-! ## Sums over the elements that satisfy a condition -/

/-! ### R5. `Finset.mem_filter_univ` · goal: membership in a filtered set → the condition -/
example {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] (x : α) (h : p x) :
    x ∈ Finset.univ.filter (fun y => p y) := by
  rw [Finset.mem_filter_univ]
  exact h

/-! ### R6. `rw [← Finset.add_sum_erase s f hx]` · goal: a sum → the term of `x` plus the other terms -/
example {α : Type} [DecidableEq α] (s : Finset α) (f : α → ℕ) (x : α) (hx : x ∈ s) (G : ℕ → Prop)
    (g : G (f x + ∑ y ∈ s.erase x, f y)) : G (∑ y ∈ s, f y) := by
  rw [← Finset.add_sum_erase s f hx]
  exact g

/-! ### R7. `apply Finset.sum_congr rfl` · goal: two sums over one set are equal → their terms are -/
example {α : Type} (s : Finset α) (f g : α → ℕ) (h : ∀ x ∈ s, f x = g x) :
    ∑ x ∈ s, f x = ∑ x ∈ s, g x := by
  apply Finset.sum_congr rfl
  intro x hx
  exact h x hx

/-! ### R8. `Finset.ne_of_mem_erase h` · context: from `h : x ∈ s.erase y`, the fact `x ≠ y` -/
example {α : Type} [DecidableEq α] (s : Finset α) (x y : α) (Q : Prop) (h : x ∈ s.erase y)
    (q : x ≠ y → Q) : Q := by
  have h' : x ≠ y := Finset.ne_of_mem_erase h
  exact q h'

/-! ### R9. `Option.some.inj h` · context: from `h : some x = some y`, the fact `x = y` -/
example {α : Type} (x y : α) (Q : Prop) (h : some x = some y) (q : x = y → Q) : Q := by
  have h' : x = y := Option.some.inj h
  exact q h'

/-! ### R10. `rw [if_pos h]`, `rw [if_neg h]` · goal: an `if` whose condition is decided → one branch -/
example (p : Prop) [Decidable p] (x y : ℕ) (G : ℕ → Prop) (h : p) (g : G x) :
    G (if p then x else y) := by
  rw [if_pos h]
  exact g
example (p : Prop) [Decidable p] (x y : ℕ) (G : ℕ → Prop) (h : ¬p) (g : G y) :
    G (if p then x else y) := by
  rw [if_neg h]
  exact g

/-! ### R11. `refine le_trans ?_ h` · goal: `x ≤ z` → `x ≤ y`, for `h : y ≤ z` -/
example (x y z : ℕ) (h : y ≤ z) (g : x ≤ y) : x ≤ z := by
  refine le_trans ?_ h
  exact g

/-! ### R12. `rw [Finset.sum_filter]` · goal: a sum with a condition → a sum over everything with an `if` -/
example {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] (f : α → ℕ) (G : ℕ → Prop)
    (g : G (∑ x, if p x then f x else 0)) : G (∑ x with p x, f x) := by
  rw [Finset.sum_filter]
  exact g

/-! ### R13. `apply Finset.sum_le_sum` · goal: `≤` between two sums over one set → `≤` for each term -/
example {α : Type} (s : Finset α) (f g : α → ℕ) (h : ∀ x ∈ s, f x ≤ g x) :
    ∑ x ∈ s, f x ≤ ∑ x ∈ s, g x := by
  apply Finset.sum_le_sum
  intro x hx
  exact h x hx

/-! ### R14. `split_ifs with h` · goal list: one goal per branch, with the condition in the context -/
example (p : Prop) [Decidable p] (x y : ℕ) (G : ℕ → Prop) (g1 : p → G x) (g2 : ¬p → G y) :
    G (if p then x else y) := by
  split_ifs with h
  · exact g1 h
  · exact g2 h

/-! ## Reading a policy, slot by slot -/

/-! ### R15. `obtain ⟨h1, h2⟩ := h n` · context: `h : ∀ n, p n ∧ q n` used at one `n` and split -/
example (p q : ℕ → Prop) (Q : Prop) (h : ∀ n, p n ∧ q n) (n : ℕ) (k : p n → q n → Q) : Q := by
  obtain ⟨h1, h2⟩ := h n
  exact k h1 h2

/-! ### R16. `rcases e : f n with _ | x` · goal list: the option `f n` is `none`, or it is `some x` -/
example {α : Type} (f : ℕ → Option α) (n : ℕ) (Q : Prop) (q0 : f n = none → Q)
    (q1 : ∀ x, f n = some x → Q) : Q := by
  rcases e : f n with _ | x
  · exact q0 e
  · exact q1 x e

/-! ### R17. `exact absurd h hn` · closes any goal from `h : p` and `hn : ¬p` -/
example (p Q : Prop) (h : p) (hn : ¬p) : Q := by
  exact absurd h hn

/-! ### R18. `by_cases h : x ≤ y` · goal list: the same goal twice, with `h : x ≤ y` and with `h : ¬x ≤ y` -/
example (x y : ℕ) (Q : Prop) (q1 : x ≤ y → Q) (q2 : ¬x ≤ y → Q) : Q := by
  by_cases h : x ≤ y
  · exact q1 h
  · exact q2 h

/-! ### R19. `have h' := h m n hmn` · context: a `∀` statement used at chosen values
The proof of a condition can be a term: `Nat.zero_le n : 0 ≤ n`, `le_rfl : n ≤ n`, `by omega`. -/
example (f : ℕ → ℕ → ℕ) (n : ℕ) (Q : Prop) (h : ∀ x y, x ≤ y → f x y ≤ 7) (q : f 0 n ≤ 7 → Q) : Q := by
  have h' := h 0 n (Nat.zero_le n)
  exact q h'

/-! ### R20. `simpa [cost] using h` · closes the goal when it and `h` simplify to the same statement -/
example (x z : ℕ) (h : cost x 0 ≤ z - 0) : 3 * x ≤ z := by
  simpa [cost] using h

/-! ## A sum that is 0 -/

/-! ### R21. `rw [Finset.sum_eq_zero_iff] at h` · context: a sum in `ℕ` is 0 → every term is 0 -/
example {α : Type} (s : Finset α) (f : α → ℕ) (Q : Prop) (h : ∑ x ∈ s, f x = 0)
    (q : (∀ x ∈ s, f x = 0) → Q) : Q := by
  rw [Finset.sum_eq_zero_iff] at h
  exact q h

/-! ### R22. `refine h x ?_` · goal: `f x = 0` → `x ∈ s`, for `h : ∀ x ∈ s, f x = 0` -/
example {α : Type} (s : Finset α) (f : α → ℕ) (x : α) (h : ∀ x ∈ s, f x = 0) (hx : x ∈ s) :
    f x = 0 := by
  refine h x ?_
  exact hx

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. One term of a sum changes (R6, R7, R8, R10, R3)
`after x` is the number of coins in jar `x` when 5 coins were put into jar `z`. -/
example {α : Type} [DecidableEq α] (s : Finset α) (before after : α → ℕ) (z : α) (hz : z ∈ s)
    (h : ∀ x, after x = before x + if x = z then 5 else 0) :
    ∑ x ∈ s, after x = ∑ x ∈ s, before x + 5 := by
  rw [← Finset.add_sum_erase _ _ hz, ← Finset.add_sum_erase _ _ hz]
  have hoth : ∑ x ∈ s.erase z, after x = ∑ x ∈ s.erase z, before x := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [h, if_neg (Finset.ne_of_mem_erase hx), Nat.add_zero]
  have hz' : after z = before z + 5 := by
    rw [h, if_pos rfl]
  rw [hoth, hz']
  omega

/-! ### W2. Sums over two different sets of elements (R12, R13, R14, R3)
Sale prices of the goods that are cheap in the sale, against list prices of the goods on the list `p`. -/
example {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] (sale list : α → ℕ)
    (h1 : ∀ x, sale x ≤ list x) (h2 : ∀ x, 0 < sale x → sale x ≤ 9 → p x) :
    ∑ x with sale x ≤ 9, sale x ≤ ∑ x with p x, list x := by
  rw [Finset.sum_filter, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro x _
  have h1' := h1 x
  have h2' := h2 x
  split_ifs with ha hb
  · exact h1'
  · by_contra hc
    exact hb (h2' (by omega) ha)
  · omega
  · omega

/-! ### W3. A fact about one moment, from a stronger fact about every moment (R1, R2, R19, R3)
The claim speaks only about step `v`. The induction needs a statement about every step `n`. -/
example (v : ℕ) (tap : ℕ → Bool) : tank v tap v ≤ 3 * v := by
  have hinv : ∀ n, tank v tap n ≤ v + 2 * n := by
    intro n
    induction n with
    | zero => rw [tank]; omega
    | succ n ih =>
      rw [tank]
      split_ifs <;> omega
  have h := hinv v
  omega

end H182Guide
