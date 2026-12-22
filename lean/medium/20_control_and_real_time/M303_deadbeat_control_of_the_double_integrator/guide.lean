/- Guide for M303 (Deadbeat control of the double integrator).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`G` stands for "the rest of your goal": the step changes only the part shown inside `G (…)`. A
hypothesis `h` or `t` in an entry is often only there to finish the example.
Part W: worked combinations on objects that are NOT the exercise's (other matrices, other vectors).
Assumed: Lean basics.
-/
import Mathlib

open Matrix

namespace M303Guide

/-! # Part R · Reference entries -/

/-! ## Writing a vector, and proving a vector equation -/

/-! ### R1. `![a, b]` · a term of type `Fin 2 → ℝ`; its entries are read off by `simp` · goal -/
def g : Fin 2 → ℝ := ![3, 5]
example (G : ℝ → ℝ → Prop) (h : G 3 5) : G (g 0) (g 1) := by
  simp [g]
  exact h

/-! ### R2. `ext i` on vectors · context gains `i`; goal `v = w` → `v i = w i` -/
example (v w : Fin 2 → ℝ) (h : ∀ i, v i = w i) : v = w := by
  ext i
  exact h i

/-! ### R3. `fin_cases i` · context loses `i : Fin 2`; goal → one goal per value of `i`
`(fun i => i) ⟨0, ⋯⟩` is how Lean prints the index `0`. -/
example (v w : Fin 2 → ℝ) (h0 : v 0 = w 0) (h1 : v 1 = w 1) (i : Fin 2) : v i = w i := by
  fin_cases i
  · exact h0
  · exact h1

/-! ## From matrices and vectors to numbers
One `simp` call does all of it. Name your definitions (R4) and the two names in R7; `simp` does the rest itself. -/

/-! ### R4. Unfold a definition: `simp only [D]` · goal: the name `D` → its body -/
def D : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 1]
example (G : Matrix (Fin 2) (Fin 2) ℝ → Prop) (h : G !![1, 1; 1, 1]) : G D := by
  simp only [D]
  exact h

/-! ### R5. `dotProduct` · goal: `v ⬝ᵥ w` → a sum of products
R5 and R6 show what a dot product is. Plain `simp` does both steps by itself, so W1 and W2 do not name them. -/
example (v w : Fin 2 → ℝ) (G : ℝ → Prop) (h : G (∑ i, v i * w i)) : G (v ⬝ᵥ w) := by
  simp only [dotProduct]
  exact h

/-! ### R6. `Fin.sum_univ_two` · goal: a sum over `Fin 2` → two terms -/
example (f : Fin 2 → ℝ) (G : ℝ → Prop) (h : G (f 0 + f 1)) : G (∑ i, f i) := by
  simp only [Fin.sum_univ_two]
  exact h

/-! ### R7. `Matrix.vecHead`, `Matrix.vecTail` · goal: first entry, rest of a vector → `v 0`, `v 1` -/
example (v : Fin 2 → ℝ) (G : ℝ → ℝ → Prop) (h : G (v 0) (v 1)) :
    G (vecHead v) (vecHead (vecTail v)) := by
  simp [Matrix.vecHead, Matrix.vecTail]
  exact h

/-! ### R8. `Pi.sub_apply` · goal: an entry of `v - w` → the difference of the entries -/
example (v w : Fin 2 → ℝ) (i : Fin 2) (G : ℝ → Prop) (h : G (v i - w i)) : G ((v - w) i) := by
  simp only [Pi.sub_apply]
  exact h

/-! ### R9. `Pi.smul_apply`, `smul_eq_mul` · goal: an entry of `r • v` → `r * (entry of v)` -/
example (r : ℝ) (v : Fin 2 → ℝ) (i : Fin 2) (G : ℝ → Prop) (h : G (r * v i)) : G ((r • v) i) := by
  simp only [Pi.smul_apply]
  simp only [smul_eq_mul]
  exact h

/-! ### R10. Entries of literals and of the zero vector · goal: the entry itself -/
example (a b : ℝ) (G : ℝ → ℝ → Prop) (h : G b 0) : G (![a, b] 1) ((0 : Fin 2 → ℝ) 1) := by
  simp
  exact h

/-! ### R11. `ring` · closes an identity between polynomials -/
example (a b : ℝ) : a - 3 * (a - b) - (b - 2 * (a - b)) = 0 := by
  ring

/-! ## Getting numbers out of a statement about all vectors -/

/-! ### R12. `have h0 := h ![a, b]` · context gains the statement `h` for that one vector -/
example (f : (Fin 2 → ℝ) → Fin 2 → ℝ) (a b : ℝ) (h : ∀ x, f x = 0) (T : Prop)
    (t : f ![a, b] = 0 → T) : T := by
  have h0 := h ![a, b]
  exact t h0

/-! ### R13. `have h0 := congrFun h i` · context gains entry `i` of a vector equation `h` -/
example (v w : Fin 2 → ℝ) (h : v = w) (T : Prop) (t : v 0 = w 0 → T) : T := by
  have h0 := congrFun h 0
  exact t h0

/-! ### R14. `simp [names] at h` · the hypothesis `h` is rewritten; the goal stays -/
example (a : ℝ) (h : ![a, 7] 0 - 4 = (0 : Fin 2 → ℝ) 0) (T : Prop) (t : a - 4 = 0 → T) : T := by
  simp at h
  exact t h

/-! ### R15. `linarith` · closes a linear equation or inequality that follows from the context -/
example (a : ℝ) (h : 5 - (a + 1) = 0) : a = 4 := by
  linarith

/-! ## Finding a vector, and `v ≠ 0` -/

/-! ### R16. `refine ⟨![a, b], ?_⟩` · goal: `∃ x, …` → the same statement about the vector you chose -/
example (G : (Fin 2 → ℝ) → Prop) (a b : ℝ) (h : G ![a, b]) : ∃ x, G x := by
  refine ⟨![a, b], ?_⟩
  exact h

/-! ### R17. `simp` on `![a, b] ≠ 0` · goal → "if the first entry is 0, the second is not" -/
example (a b : ℝ) (h : a = 0 → ¬b = 0) : ![a, b] ≠ 0 := by
  simp
  exact h

/-! ### R18. `intro h` on `v ≠ 0` · context gains `h : v = 0`; goal → `False` -/
example (v : Fin 2 → ℝ) (f : v = 0 → False) : v ≠ 0 := by
  intro h
  exact f h

/-! # Part W · Worked combinations (not the exercise's objects) -/

def s : Fin 2 → ℝ := ![1, 1]
def N : Matrix (Fin 2) (Fin 2) ℝ := !![6, 4; 0, 0]
def c : Fin 2 → ℝ := ![2, 0]
def w : Fin 2 → ℝ := ![3, 2]

/-! ### W1. A vector equation: coordinates, one `simp`, `ring` (R2–R11) -/
example (x : Fin 2 → ℝ) : D *ᵥ (D *ᵥ x) - (2 * (s ⬝ᵥ x)) • s = 0 := by
  ext i
  fin_cases i
  all_goals simp [D, s, Matrix.vecHead, Matrix.vecTail]
  all_goals ring

/-! ### W2. Finding an unknown vector `v` from a statement about all `x` (R12–R15)
`N *ᵥ x` is `(6 x₀ + 4 x₁, 0)` and `c` is `(2, 0)`, so `v` must be `(3, 2)`. -/
example (v : Fin 2 → ℝ) (h : ∀ x, N *ᵥ x - (v ⬝ᵥ x) • c = 0) : v = w := by
  have h0 := congrFun (h ![1, 0]) 0
  have h1 := congrFun (h ![0, 1]) 0
  simp [N, c, Matrix.vecHead, Matrix.vecTail] at h0 h1
  ext i
  fin_cases i
  all_goals simp [w]
  all_goals linarith

/-! ### W3. At a vector of numbers, `simp` without R7 stops at `vecHead (vecHead ∘ …)`; R7 repairs it -/
example : (D *ᵥ (D *ᵥ ![0, 1])) 0 = 2 := by
  simp [D]
  simp [Matrix.vecHead, Matrix.vecTail]
  norm_num

/-! ### W4. A vector that stays away from 0 whatever the number `r` is: its second entry is 1 -/
example (r : ℝ) : ∃ x, D *ᵥ x - r • c ≠ 0 := by
  refine ⟨![1, 0], ?_⟩
  simp [D, c, Matrix.vecHead, Matrix.vecTail]

/-! ### W5. A bad choice: `simp` leaves a condition on `r`, and nothing in the context proves it
(the hypothesis `h` is here only to finish the example) -/
example (r : ℝ) (h : ¬r = 0) : ∃ x, D *ᵥ x - r • c ≠ 0 := by
  refine ⟨![1, -1], ?_⟩
  simp [D, c, Matrix.vecHead, Matrix.vecTail]
  exact h

/-! ### W6. W4 by hand: assume the vector is 0, take one entry, find a contradiction (R18, R13, R14)
Here entry 1 is the one that does not depend on `r`. -/
example (r : ℝ) : ∃ x, D *ᵥ x - r • c ≠ 0 := by
  refine ⟨![1, 0], ?_⟩
  intro h
  have h1 := congrFun h 1
  simp [D, c, Matrix.vecHead] at h1

end M303Guide
