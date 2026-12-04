/- Guide for H158 (Gradient descent on a convex smooth loss: an O(1/k) rate).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal" (or of a hypothesis): the step changes only the part shown
inside `P (…)`. A hypothesis `h` in an entry is only there to finish the example; it shows what the
goal became. `V` is any real inner product space (it plays `E`), `u v w : V` are vectors, `r a b : ℝ`
are numbers. `descend a k` (below) is a recursive sequence that plays the role of `gd g L x0 k`.
Part W: worked combinations on objects that are NOT the exercise's (a step of size 2, the sequence
`descend`, an abstract sequence `u : ℕ → ℝ`).
Assumed: Lean basics; `positivity` (E037) and `linarith` (E035).
-/
import Mathlib

open Finset
open scoped InnerProductSpace

namespace H158Guide

/-- A recursive sequence: start at `a`, then each step subtracts the square of the current value. -/
noncomputable def descend (a : ℝ) : ℕ → ℝ
  | 0 => a
  | k + 1 => descend a k - descend a k ^ 2

/-! # Part R · Reference entries -/

/-! ## Using a hypothesis that starts with `∀` -/

/-! ### R1. `have h := hQ a b` · context gains `h`, the `∀` hypothesis at the points `a b` -/
example {V : Type} (Q : V → V → Prop) (hQ : ∀ x y, Q x y) (a b : V) (G : Prop) (g : Q a b → G) :
    G := by
  have h := hQ a b
  exact g h

/-! ## Vector algebra inside a hypothesis: `rw [lemma] at h` -/

/-! ### R2. `sub_sub_cancel_left` · `a - b - a = -b` · hypothesis `h` rewritten -/
example {V : Type} [NormedAddCommGroup V] (u v : V) (P : V → Prop) (h : P (u - v - u)) :
    P (-v) := by
  rw [sub_sub_cancel_left] at h
  exact h

/-! ### R3. `inner_neg_right` · `⟪u, -v⟫_ℝ = -⟪u, v⟫_ℝ` -/
example {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (u v : V) (P : ℝ → Prop)
    (h : P ⟪u, -v⟫_ℝ) : P (-⟪u, v⟫_ℝ) := by
  rw [inner_neg_right] at h
  exact h

/-! ### R4. `real_inner_smul_right` · `⟪u, r • v⟫_ℝ = r * ⟪u, v⟫_ℝ` -/
example {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (u v : V) (r : ℝ)
    (P : ℝ → Prop) (h : P ⟪u, r • v⟫_ℝ) : P (r * ⟪u, v⟫_ℝ) := by
  rw [real_inner_smul_right] at h
  exact h

/-! ### R5. `real_inner_self_eq_norm_sq` · `⟪u, u⟫_ℝ = ‖u‖ ^ 2` -/
example {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (u : V) (P : ℝ → Prop)
    (h : P ⟪u, u⟫_ℝ) : P (‖u‖ ^ 2) := by
  rw [real_inner_self_eq_norm_sq] at h
  exact h

/-! ### R6. `norm_neg` · `‖-v‖ = ‖v‖` -/
example {V : Type} [NormedAddCommGroup V] (v : V) (P : ℝ → Prop) (h : P ‖-v‖) : P ‖v‖ := by
  rw [norm_neg] at h
  exact h

/-! ### R7. `norm_smul` · `‖r • v‖ = ‖r‖ * ‖v‖` (`‖r‖` is the norm of the number `r`) -/
example {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (v : V) (r : ℝ)
    (P : ℝ → Prop) (h : P ‖r • v‖) : P (‖r‖ * ‖v‖) := by
  rw [norm_smul] at h
  exact h

/-! ## Signs and numbers -/

/-! ### R8. `Real.norm_eq_abs` · `‖r‖ = |r|` for a real number `r` -/
example (r : ℝ) (P : ℝ → Prop) (h : P ‖r‖) : P |r| := by
  rw [Real.norm_eq_abs] at h
  exact h

/-! ### R9. `abs_of_pos` · `0 < a → |a| = a` · write `abs_of_pos (by positivity)` (R10) -/
example (a : ℝ) (ha : 0 < a) (P : ℝ → Prop) (h : P |a|) : P a := by
  rw [abs_of_pos ha] at h
  exact h

/-! ### R10. `positivity` · closes `0 < e` or `0 ≤ e`; it reads hypotheses `0 < x` about the letters
in `e` (here `hL`, `hk`) -/
example (L : ℝ) (hL : 0 < L) : 0 < 1 / L := by
  positivity

example (L a : ℝ) (hL : 0 < L) : 0 ≤ a ^ 2 / (2 * L) := by
  positivity

example (k : ℕ) (hk : 0 < k) : (0 : ℝ) < 2 * k := by
  positivity

/-! ### R11. `field_simp` · goal: an equation with denominators → one without; it uses `0 < L`
from the context to know `L ≠ 0`. Finish with `ring` -/
example (a L : ℝ) (hL : 0 < L) : a / L + a / (2 * L) = 3 * a / (2 * L) := by
  field_simp
  ring

example (a L : ℝ) (hL : 0 < L) : a / L * L = a := by
  field_simp

/-! ### R12. `linarith` · closes a goal that is a sum of multiples of hypotheses; a product such as
`p * q` is one unknown, and `q * p` is the same unknown -/
example (x y p q : ℝ) (h1 : y ≤ x + -(p * q)) (h2 : 2 ≤ q * p) : y ≤ x - 2 := by
  linarith

/-! ## Rearranging differences and squares -/

/-! ### R13. `rw [← neg_sub] at h` · `neg_sub : -(a - b) = b - a`; right to left, `b - a` → `-(a - b)` -/
example {V : Type} [NormedAddCommGroup V] (u v : V) (P : V → Prop) (h : P (v - u)) :
    P (-(u - v)) := by
  rw [← neg_sub] at h
  exact h

/-! ### R14. `real_inner_comm` · `⟪v, u⟫_ℝ = ⟪u, v⟫_ℝ` · rewrites the first inner product it finds -/
example {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (u v : V) (P : ℝ → Prop)
    (h : P ⟪v, u⟫_ℝ) : P ⟪u, v⟫_ℝ := by
  rw [real_inner_comm] at h
  exact h

/-! ### R15. `sub_right_comm` · `a - b - c = a - c - b` · goal: swap the two subtracted terms -/
example {V : Type} [NormedAddCommGroup V] (u v w : V) (P : V → Prop) (h : P (u - w - v)) :
    P (u - v - w) := by
  rw [sub_right_comm]
  exact h

/-! ### R16. `norm_sub_sq_real w` · `‖w - v‖ ^ 2 = ‖w‖ ^ 2 - 2 * ⟪w, v⟫_ℝ + ‖v‖ ^ 2`
Naming `w` picks which square to expand; without it `rw` expands the first `‖_ - _‖ ^ 2` it meets. -/
example {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (u v w : V) (P : ℝ → ℝ → Prop)
    (h : P (‖u - v‖ ^ 2) (‖w‖ ^ 2 - 2 * ⟪w, v⟫_ℝ + ‖v‖ ^ 2)) :
    P (‖u - v‖ ^ 2) (‖w - v‖ ^ 2) := by
  rw [norm_sub_sq_real w]
  exact h

/-! ## Sums over `range k` and induction -/

/-! ### R17. `induction k with` · goal list: the case `0` and the case `k + 1` with `ih` -/
example (P : ℕ → Prop) (h0 : P 0) (hs : ∀ k, P k → P (k + 1)) (k : ℕ) : P k := by
  induction k with
  | zero => ?_
  | succ k ih => ?_
  · exact h0
  · exact hs k ih

/-! ### R18. `simp [descend]` · closes the case `0`: `descend a 0` → `a`, the empty sum → `0` -/
example (u : ℕ → ℝ) (c a : ℝ) : ∑ i ∈ range 0, u i ≤ c * (a - descend a 0) := by
  simp [descend]

/-! ### R19. `Finset.sum_range_succ` · `∑ x ∈ range (n + 1), f x = ∑ x ∈ range n, f x + f n` -/
example (f : ℕ → ℝ) (n : ℕ) (P : ℝ → Prop) (h : P (∑ x ∈ range n, f x + f n)) :
    P (∑ x ∈ range (n + 1), f x) := by
  rw [sum_range_succ]
  exact h

/-! ### R20. `have h : T := e` where `e`'s type is `T` with a definition unfolded · context gains
`h : T`. Lean accepts `e` because `descend a (k + 1)` unfolds to `descend a k - descend a k ^ 2`. -/
example (a : ℝ) (k : ℕ) (P : ℝ → Prop) (hP : ∀ x, P (x - x ^ 2)) : P (descend a (k + 1)) := by
  have h : P (descend a (k + 1)) := hP (descend a k)
  exact h

/-! ## Monotone sequences and averages -/

/-! ### R21. `apply antitone_nat_of_succ_le` · goal: `Antitone u` → one step `u (n + 1) ≤ u n` -/
example (u : ℕ → ℝ) (h : ∀ n, u (n + 1) ≤ u n) : Antitone u := by
  apply antitone_nat_of_succ_le
  exact h

/-! ### R22. `rw [Finset.mem_range] at hi` · `i ∈ range k ↔ i < k` -/
example (i k : ℕ) (hi : i ∈ range k) (G : Prop) (g : i < k → G) : G := by
  rw [mem_range] at hi
  exact g hi

/-! ### R23. `have h : u k ≤ u (i + 1) := hanti hi` · `Antitone u` applied to `hi : i < k`:
on ℕ, `i < k` means `i + 1 ≤ k`. The written type is for readability only: a bare
`have h := hanti hi` prints `u i.succ`, and `linarith` still matches that with `u (i + 1)` -/
example (u : ℕ → ℝ) (hanti : Antitone u) (i k : ℕ) (hi : i < k) (G : Prop)
    (g : u k ≤ u (i + 1) → G) : G := by
  have h : u k ≤ u (i + 1) := hanti hi
  exact g h

-- The bare form: `h : u k ≤ u i.succ`, and `linarith` still closes a goal stated with `i + 1`.
example (u : ℕ → ℝ) (hanti : Antitone u) (i k : ℕ) (hi : i < k) (c : ℝ) :
    u k - c ≤ u (i + 1) - c := by
  have h := hanti hi
  linarith

/-! ### R24. `Finset.card_nsmul_le_sum` · every term `≥ c` ⇒ `#s • c ≤ ∑ i ∈ s, f i`
`#s` is the number of elements of `s`; `n • c` is `c` added `n` times. -/
example (u : ℕ → ℝ) (k : ℕ) (c : ℝ) (hc : ∀ i ∈ range k, c ≤ u i) (G : Prop)
    (g : #(range k) • c ≤ ∑ i ∈ range k, u i → G) : G := by
  have h := card_nsmul_le_sum (range k) (fun i => u i) c hc
  exact g h

/-! ### R25. `rw [Finset.card_range, nsmul_eq_mul] at h` · `#(range k)` → `k`, then `k • c` → `↑k * c` -/
example (k : ℕ) (c s : ℝ) (h : #(range k) • c ≤ s) : (k : ℝ) * c ≤ s := by
  rw [card_range, nsmul_eq_mul] at h
  exact h

/-! ### R26. `le_div_iff₀` · `0 < c → (a ≤ b / c ↔ a * c ≤ b)` · goal: clear a positive denominator -/
example (a b c : ℝ) (hc : 0 < c) (h : a * c ≤ b) : a ≤ b / c := by
  rw [le_div_iff₀ hc]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A gradient step of size 2 inside the smoothness inequality: R2–R7 in one `rw … at h`, then R8 and R9 -/
example {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (u v : V) (φ y : ℝ)
    (h : y ≤ φ + ⟪v, u - (2 : ℝ) • v - u⟫_ℝ + ‖u - (2 : ℝ) • v - u‖ ^ 2) :
    y ≤ φ + 2 * ‖v‖ ^ 2 := by
  rw [sub_sub_cancel_left, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_neg, norm_smul] at h
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)] at h
  have e : ((2 : ℝ) * ‖v‖) ^ 2 = 4 * ‖v‖ ^ 2 := by ring
  linarith

/-! ### W2. A scalar identity with `L` in denominators: R11, then `ring` -/
example (a L : ℝ) (hL : 0 < L) : L / 4 * (2 / L * a) ^ 2 = a ^ 2 / L := by
  field_simp
  ring

/-! ### W3. Telescoping by induction: R17, R18-style base case, R19, then R12 -/
example (u d : ℕ → ℝ) (k : ℕ) (hstep : ∀ i, d i ≤ u i - u (i + 1)) :
    ∑ i ∈ range k, d i ≤ u 0 - u k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    have h := hstep k
    linarith

/-! ### W4. `descend` is antitone: R21, `intro`, R20, R10, R12 -/
example (a : ℝ) : Antitone (fun i => descend a i) := by
  apply antitone_nat_of_succ_le
  intro i
  have h : descend a (i + 1) ≤ descend a i - descend a i ^ 2 := le_refl (descend a (i + 1))
  have h0 : 0 ≤ descend a i ^ 2 := by positivity
  linarith

/-! ### W5. The last value of an antitone sequence is at most the average of the first `k`
(indices `0 … k - 1` here): R22, R23, R24, R25 -/
example (u : ℕ → ℝ) (hanti : Antitone u) (k : ℕ) : (k : ℝ) * u k ≤ ∑ i ∈ range k, u i := by
  have hterm : ∀ i ∈ range k, u k ≤ u i := by
    intro i hi
    rw [mem_range] at hi
    exact hanti hi.le
  have h := card_nsmul_le_sum (range k) (fun i => u i) (u k) hterm
  rw [card_range, nsmul_eq_mul] at h
  exact h

end H158Guide
