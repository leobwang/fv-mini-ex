/- Guide for M337 (Trap: float addition is not associative, so atomics are order-dependent).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's: a 2-bit rounding `g` known only
through a hypothesis `hb` (its rounding rule, as `hfl` is in the exercise), and a running average
`ema` (a reduction with no rounding).
Assumed: Lean basics.
-/
import Mathlib

namespace M337Guide

/-! # Part R · Reference entries -/

/-! ## A negation, and using a `∀` fact -/

/-! ### R1. `intro hp` on `¬ P` · goal `¬ P` → context gains `hp : P`, goal `False`
`¬ P` is defined as `P → False`, so `intro` works on it as on any implication. -/
example (P : Prop) (h : P → False) : ¬ P := by
  intro hp
  exact h hp

/-! ### R2. `have h1 := h a b` · context gains the instance `h1` of the `∀` fact `h` -/
example (Q : ℚ → ℚ → Prop) (h : ∀ x y : ℚ, Q x y) (P : Prop) (hP : Q 2 (1/3) → P) : P := by
  have h1 := h 2 (1/3)
  exact hP h1

/-! ## Evaluating one rounded value -/

/-! ### R3. `rw [hb e x]` with a conditional equation · goal rewritten, plus one side goal per hypothesis
`hb : OnGrid g` plays `hfl`: `g y` equals a rounding formula once `y` is in the binade of `k`.
`OnGrid g` is a `def` whose body is a `∀`, so `hb 0 (3/2)` applies it directly.
Write `rw [hb 0 _ (by norm_num) (by norm_num)]` to close both side goals on the spot (R4). -/
def OnGrid (g : ℚ → ℚ) : Prop :=
  ∀ (k : ℤ) (y : ℚ), 2 ^ k ≤ |y| → |y| < 2 ^ (k + 1) → g y = round (y / 2 ^ k) * 2 ^ k

example (g : ℚ → ℚ) (hb : OnGrid g)
    (P : ℚ → Prop) (h : P (round ((3/2 : ℚ) / 2 ^ (0 : ℤ)) * 2 ^ (0 : ℤ)))
    (h1 : (2 : ℚ) ^ (0 : ℤ) ≤ |3/2|) (h2 : |(3/2 : ℚ)| < 2 ^ ((0 : ℤ) + 1)) : P (g (3/2)) := by
  rw [hb 0 (3/2)]
  exact h
  exact h1
  exact h2

/-! ### R4. `norm_num` · closes a binade bound: integer powers `2 ^ e` (`e : ℤ`, negative too) and `|q|` -/
example : (2 : ℚ) ^ (-3 : ℤ) ≤ |(3/16 : ℚ)| := by
  norm_num

example : |(3/16 : ℚ)| < (2 : ℚ) ^ ((-3 : ℤ) + 1) := by
  norm_num

/-! ### R5. `norm_num` · goal: `round q` of a numeral → its value; a tie goes UP
Mathlib's `round_eq : round x = ⌊x + 1 / 2⌋` is the reason: `round (7/2) = ⌊4⌋ = 4`. -/
example (P : ℤ → Prop) (h : P 4) : P (round (7/2 : ℚ)) := by
  norm_num
  exact h

/-! ### R6. `norm_num` · closes a numeral equation with `round`, casts `↑`, and `2 ^ e` for `e : ℤ` -/
example : ((round (7/2 : ℚ) : ℤ) : ℚ) * 2 ^ ((-1 : ℤ) - (2 : ℕ) + 1) = 1 := by
  norm_num

/-! ## Using the values -/

/-! ### R7. `norm_num [h₁, h₂] at h` · hypothesis `h` evaluated inside out; a false `h` closes the goal
`norm_num` first turns `1 + 1/2` into `3/2`, then rewrites with `h₁`, then evaluates the next sum, … -/
example (g : ℚ → ℚ) (h₁ : g (3/2) = 2) (h₂ : g (5/2) = 3) (h : g (g (1 + 1/2) + 1/2) = 2) :
    False := by
  norm_num [h₁] at h
  norm_num [h₂] at h

/-! ## Witnesses, vectors, lists -/

/-! ### R8. `refine ⟨x, n, ?_, ?_⟩` · goal `∃ x n, A x n ∧ B x n` → two goals, with the witnesses filled in -/
example (A B : ℚ → ℕ → Prop) (ha : A (1/2) 3) (hb : B (1/2) 3) :
    ∃ (x : ℚ) (n : ℕ), A x n ∧ B x n := by
  refine ⟨1/2, 3, ?_, ?_⟩
  exact ha
  exact hb

/-! ### R9. `simp` reads an entry of a vector `![a, b, c]` (lemmas `Matrix.cons_val_…`) · goal -/
example (a b c : ℚ) (P : ℚ → Prop) (h : P c) : P (![a, b, c] 2) := by
  simp
  exact h

/-! ### R10. `decide` · closes `l.Perm l'` for explicit lists over `Fin n` -/
example : ([2, 0, 1] : List (Fin 3)).Perm (List.finRange 3) := by
  decide

/-! ### R11. `simp [List.finRange_succ]` · goal: `List.finRange 3` → the explicit list `[0, 1, 2]` -/
example (P : List (Fin 3) → Prop) (h : P [0, 1, 2]) : P (List.finRange 3) := by
  simp [List.finRange_succ]
  exact h

/-! ### R12. `List.foldl_cons`, `List.foldl_nil` · goal: a fold over an explicit list → nested calls
`l.foldl f x` starts from `x` and applies `f acc s` for each `s` of `l` from the left. -/
example (f : ℚ → ℕ → ℚ) (x : ℚ) (P : ℚ → Prop) (h : P (f (f x 1) 2)) :
    P ([1, 2].foldl f x) := by
  simp only [List.foldl_cons, List.foldl_nil]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. One value of a 2-bit rounding: R3 (side goals inline, R4) → R5, R6 (one `norm_num`)
In the binade [1, 2) the 2-bit floats are 1 and 3/2 (spacing 2^(0-1) = 1/2): 5/4 is a tie. -/
example (g : ℚ → ℚ)
    (hb : ∀ (k : ℤ) (y : ℚ), 2 ^ k ≤ |y| → |y| < 2 ^ (k + 1) →
      g y = round (y / 2 ^ (k - 1)) * 2 ^ (k - 1)) :
    g (5/4) = 3/2 := by
  rw [hb 0 _ (by norm_num) (by norm_num)]
  norm_num

/-! ### W2. A counterexample to a `∀`: R1 → R2 → R7 (rounding does not distribute over `+`) -/
example (g : ℚ → ℚ) (h₁ : g 1 = 1) (h₂ : g (1/4) = 1/4) (h₃ : g (5/4) = 3/2) :
    ¬ ∀ x y : ℚ, g (x + y) = g x + g y := by
  intro h
  have h1 := h 1 (1/4)
  norm_num [h₁, h₂, h₃] at h1

/-! ### W3. A value lemma stated at `1 + 1/2` would never fire: `norm_num` turns every `1 + 1/2`
into `3/2` before it tries the lemma. Normalize the lemma too (`at h h₁`), then use it. -/
example (g : ℚ → ℚ) (h₁ : g (1 + 1/2) = 2) (h₂ : g (5/2) = 3) (h : g (g (1 + 1/2) + 1/2) = 2) :
    False := by
  norm_num at h h₁
  norm_num [h₁, h₂] at h

/-! ### W4. Arrival order matters without any rounding: a running average over 3 CTAs
R8 → R10 → R11, R12, R9 (`simp` does all three), then the numbers. -/
def ema (v : Fin 3 → ℚ) (order : List (Fin 3)) : ℚ :=
  order.foldl (fun acc s => (acc + v s) / 2) 0

example : ∃ order : List (Fin 3),
    order.Perm (List.finRange 3) ∧ ema ![1, 2, 4] order ≠ ema ![1, 2, 4] (List.finRange 3) := by
  refine ⟨[2, 0, 1], ?_, ?_⟩
  decide
  simp [ema, List.finRange_succ]
  norm_num

end M337Guide
