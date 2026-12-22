/- Guide for H116 (Moore's partition refinement computes state equivalence).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a predicate defined by recursion,
sums of lists, sequences with finitely many values).
Assumed: Lean basics.
-/
import Mathlib.Computability.DFA
import Mathlib.Data.Finite.Prod
import Mathlib.Tactic

namespace H116Guide

/-- `Big f k`: the first `k` values of `f` satisfy `i < f i`. Defined by recursion on `k`. -/
def Big (f : ℕ → ℕ) : ℕ → Prop
  | 0 => True
  | k + 1 => Big f k ∧ k < f k

/-! # Part R · Reference entries -/

/-! ## Statements defined by recursion -/

/-! ### R1. `induction k generalizing x with | zero | succ k ih` · goal list: one goal → two goals
`generalizing x` puts a `∀ x` into `ih`, so that you can use it for another `x`. -/
example {σ : Type} (Q : ℕ → σ → Prop) (h0 : ∀ x, Q 0 x) (h1 : ∀ k, (∀ x, Q k x) → ∀ x, Q (k + 1) x)
    (k : ℕ) (x : σ) : Q k x := by
  induction k generalizing x with | zero => ?_ | succ k ih => ?_
  · exact h0 x
  · exact h1 k ih x

/-! ### R2. `constructor` on an `↔` · goal list: one goal → two implications -/
example (A B : Prop) (h1 : A → B) (h2 : B → A) : A ↔ B := by
  constructor
  · exact h1
  · exact h2

/-! ### R3. `obtain ⟨h1, h2⟩ := h` · context: one step of a recursive definition → its two parts
`Big f (k + 1)` is `Big f k ∧ k < f k` by definition. Lean unfolds it here by itself. -/
example (f : ℕ → ℕ) (k : ℕ) (G : Prop) (hG : Big f k → k < f k → G) (h : Big f (k + 1)) : G := by
  obtain ⟨h1, h2⟩ := h
  exact hG h1 h2

/-! ### R4. `h.1`, `h.2` · the two parts of such an `h`, without naming them first -/
example (f : ℕ → ℕ) (k : ℕ) (h : Big f (k + 1)) : k < f k := by
  exact h.2

/-! ### R5. `refine ⟨?_, ?_⟩` · goal list: one step of a recursive definition → one goal per part -/
example (f : ℕ → ℕ) (k : ℕ) (h1 : Big f k) (h2 : k < f k) : Big f (k + 1) := by
  refine ⟨?_, ?_⟩
  · exact h1
  · exact h2

/-! ## Words and runs -/

/-! ### R6. `cases w with | nil | cons a w` · goal list: empty word, or first letter `a` and rest `w` -/
example {α : Type} (Q : List α → Prop) (h0 : Q []) (h1 : ∀ a w, Q (a :: w)) (w : List α) : Q w := by
  cases w with | nil => ?_ | cons a w => ?_
  · exact h0
  · exact h1 a w

/-! ### R7. `exact h` · closes the goal also when `h` equals it only after computing
The run over the empty word computes to `s`: no `rw` is needed. -/
example {α σ : Type} (M : DFA α σ) (s : σ) (h : s ∈ M.accept) : M.evalFrom s [] ∈ M.accept := by
  exact h

/-! ### R8. `simp at h` · closes the goal when `h` is impossible: a nonempty word has positive length -/
example {α : Type} (a : α) (w : List α) (G : Prop) (h : (a :: w).length ≤ 0) : G := by
  simp at h

/-! ### R9. `DFA.evalFrom_cons` · goal: run over `a :: w` from `s` → run over `w` from `M.step s a` -/
example {α σ : Type} (M : DFA α σ) (s : σ) (a : α) (w : List α) (P : σ → Prop)
    (h : P (M.evalFrom (M.step s a) w)) : P (M.evalFrom s (a :: w)) := by
  rw [DFA.evalFrom_cons]
  exact h

/-! ### R10. `rw [List.length_cons] at h` · context: `(a :: w).length` in `h` → `w.length + 1`
After that `omega` can compare lengths. It does not know `List.length_cons` by itself. -/
example {α : Type} (a : α) (w : List α) (n : ℕ) (h : (a :: w).length ≤ n + 1) : w.length ≤ n := by
  rw [List.length_cons] at h
  omega

/-! ## Using facts with `∀` and `↔` -/

/-! ### R11. `(h x).mp hx`, `(h x).mpr hx` · an `↔` under a `∀`, used at one `x`: left to right, or back -/
example {σ : Type} (A B : σ → Prop) (h : ∀ x, A x ↔ B x) (x : σ) (G : Prop) (hG : B x → G)
    (hx : A x) : G := by
  have hb := (h x).mp hx
  exact hG hb

/-! ### R12. `rw [h]` with `h : ∀ x, A x ↔ B x` · goal: `A x` → `B x`; Lean finds the `x` -/
example {σ : Type} (A B : σ → Prop) (h : ∀ x, A x ↔ B x) (x : σ) (hx : B x) : A x := by
  rw [h]
  exact hx

/-! ### R13. `have hx := h x (by tac)` · context gains `h` at the `x` you choose
`(by tac)` proves the condition. Here `x` is `n + 1`. -/
example (Q : ℕ → Prop) (n k : ℕ) (G : Prop) (hG : Q (n + 1) → G) (h : ∀ m, m ≤ k + 1 → Q m)
    (hn : n ≤ k) : G := by
  have hx := h (n + 1) (by omega)
  exact hG hx

/-! ### R14. `Nat.zero_le k` · a proof of `0 ≤ k`, to use a fact that wants some `i ≤ k` at `i = 0`
The length of `[]` computes to `0`, so it also proves `[].length ≤ k`. -/
example (A : ℕ → Prop) (h : ∀ i j, i ≤ j → A j → A i) (k : ℕ) (hk : A k) : A 0 := by
  exact h 0 k (Nat.zero_le k) hk

/-! ## From one round to all rounds -/

/-! ### R15. `induction h with | refl | step hm ih` · goal list; induction on a proof of `i ≤ j`
Two cases: `j` is `i`, or `j` is `m + 1` with `i ≤ m`. A hypothesis about `j` goes into `ih`. -/
example (A : ℕ → Prop) (hA : ∀ m, A (m + 1) → A m) (i j : ℕ) (h : i ≤ j) (hj : A j) : A i := by
  induction h with | refl => ?_ | step hm ih => ?_
  · exact hj
  · exact ih (hA _ hj)

/-! ### R16. `induction w generalizing n with | nil | cons a w ih` · the same as R1, on a word
A hypothesis about `n` (here `hn`) is generalized together with `n`: it becomes a premise of `ih`. -/
example {α σ : Type} (A : σ → Prop) (Q : List α → σ → Prop) (h0 : ∀ n, A n → Q [] n)
    (h1 : ∀ a w, (∀ n, A n → Q w n) → ∀ n, A n → Q (a :: w) n) (w : List α) (n : σ) (hn : A n) :
    Q w n := by
  induction w generalizing n with | nil => ?_ | cons a w ih => ?_
  · exact h0 n hn
  · exact h1 a w ih n hn

/-! ## Languages of states -/

/-! ### R17. `ext w` · goal `L = K` (languages) → context gains the word `w`, goal is an `↔` -/
example {α : Type} (L K : Language α) (h : ∀ w, w ∈ L ↔ w ∈ K) : L = K := by
  ext w
  exact h w

/-! ### R18. `DFA.mem_acceptsFrom` · goal: `w ∈ M.acceptsFrom s` → the state reached from `s` is accepting -/
example {α σ : Type} (M : DFA α σ) (s : σ) (w : List α) (P : Prop → Prop)
    (h : P (M.evalFrom s w ∈ M.accept)) : P (w ∈ M.acceptsFrom s) := by
  rw [DFA.mem_acceptsFrom]
  exact h

/-! ### R19. `← DFA.mem_acceptsFrom` · goal: the same lemma from right to left -/
example {α σ : Type} (M : DFA α σ) (s : σ) (w : List α) (P : Prop → Prop)
    (h : P (w ∈ M.acceptsFrom s)) : P (M.evalFrom s w ∈ M.accept) := by
  rw [← DFA.mem_acceptsFrom]
  exact h

/-! ## Finitely many relations -/

/-! ### R20. `rw [h] at hs` with `h : R = S` (relations) · context: `hs : R s t` → `hs : S s t` -/
example {σ : Type} (R S : σ → σ → Prop) (s t : σ) (G : Prop) (hG : S s t → G) (h : R = S)
    (hs : R s t) : G := by
  rw [h] at hs
  exact hG hs

/-! ### R21. `i < j` is by definition `i + 1 ≤ j` · `exact` accepts one for the other -/
example (i j : ℕ) (h : i < j) : i + 1 ≤ j := by
  exact h

/-! ### R22. `Finite.exists_ne_map_eq_of_infinite f` · context gains two arguments with the same value
Pigeonhole: `f` goes from an infinite type (here `ℕ`) to a finite one (`[Finite β]`). -/
example {β : Type} [Finite β] (f : ℕ → β) (G : Prop) (hG : ∀ i j, i ≠ j → f i = f j → G) : G := by
  obtain ⟨i, j, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite f
  exact hG i j hne heq

/-! ### R23. `rcases Nat.lt_or_gt_of_ne h with h | h` · goal list: `i ≠ j` → case `i < j`, case `i > j` -/
example (i j : ℕ) (G : Prop) (h1 : i < j → G) (h2 : j < i → G) (hne : i ≠ j) : G := by
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact h1 h
  · exact h2 h

/-! ### R24. `exact ⟨j, i, h, heq.symm⟩` · closes an `∃` with several parts; `heq.symm` swaps an equation -/
example {β : Type} (f : ℕ → β) (i j : ℕ) (h : j < i) (heq : f i = f j) :
    ∃ a b, a < b ∧ f a = f b := by
  exact ⟨j, i, h, heq.symm⟩

/-! ### R25. `obtain ⟨k, hk⟩ := h` · context: an `∃` → the number and its property -/
example (Q : ℕ → Prop) (G : Prop) (hG : ∀ k, Q k → G) (h : ∃ k, Q k) : G := by
  obtain ⟨k, hk⟩ := h
  exact hG k hk

/-! ### R26. `exact h n` · closes a `∀`: `h` without its last argument is a proof for every `x`
`h n x` would prove the statement for one `x`. The goal asks for all of them, so leave `x` out. -/
example {σ : Type} (Q : ℕ → σ → Prop) (h : ∀ n x, Q n x) (n : ℕ) : ∀ x, Q n x := by
  exact h n

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. What a recursive definition says, as one `∀`: R1, R2, R3, R5, with `ih` used by R11 and R12
`Big` has no second argument, so nothing is generalized here. `trivial : True` is the proof of `True`. -/
example (f : ℕ → ℕ) (k : ℕ) : Big f k ↔ ∀ i, i < k → i < f i := by
  induction k with | zero => ?_ | succ k ih => ?_
  · constructor
    · intro h i hi
      omega
    · intro h
      -- `Big f 0` computes to `True`.
      exact trivial
  constructor
  · intro h i hi
    obtain ⟨h1, h2⟩ := h
    have hc : i < k ∨ i = k := by omega
    -- One goal for each side of the `∨`.
    rcases hc with hlt | heq
    · exact ih.mp h1 i hlt
    · rw [heq]
      exact h2
  · intro h
    refine ⟨?_, ?_⟩
    · rw [ih]
      intro i hi
      exact h i (by omega)
    · exact h k (by omega)

/-! ### W2. A hypothesis that has to move along with the induction: R16
Adding the numbers of `w` to `n` one by one never goes below `m`, if `n` is at least `m`. In the case
`a :: w` the sum goes on from `n + a`, so `ih` is needed at `n + a`, with its premise. The lemma
`List.foldl_cons` is that first step: `(a :: w).foldl f n = w.foldl f (f n a)`. -/
example (w : List ℕ) (m n : ℕ) (hn : m ≤ n) : m ≤ w.foldl (fun x y => x + y) n := by
  induction w generalizing n with | nil => ?_ | cons a w ih => ?_
  · exact hn
  rw [List.foldl_cons]
  have ha : m ≤ n + a := by omega
  exact ih (n + a) ha

/-! ### W3. A repeated value, and what follows from it: R22, R23, R24
The values are functions here. Lean finds `Finite (Fin 5 → Bool)` by itself. -/
example (f : ℕ → Fin 5 → Bool) : ∃ i d, 0 < d ∧ f (i + d) = f i := by
  obtain ⟨i, j, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite f
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have hj : i + (j - i) = j := by omega
    exact ⟨i, j - i, by omega, by rw [hj, heq]⟩
  · have hi : j + (i - j) = i := by omega
    exact ⟨j, i - j, by omega, by rw [hi, heq]⟩

/-! ### W4. An equation of two languages, word by word: R17, R18, R6, R7, R9 -/
example {α σ : Type} (M : DFA α σ) (s t : σ) (h0 : s ∈ M.accept ↔ t ∈ M.accept)
    (h : ∀ a, M.step s a = M.step t a) : M.acceptsFrom s = M.acceptsFrom t := by
  ext w
  rw [DFA.mem_acceptsFrom, DFA.mem_acceptsFrom]
  cases w with | nil => ?_ | cons a w => ?_
  · exact h0
  rw [DFA.evalFrom_cons, DFA.evalFrom_cons, h]

end H116Guide
