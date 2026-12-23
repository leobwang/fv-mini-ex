/- Guide for H227 (Finite-horizon scalar LQR: the Riccati recursion is the optimal cost).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P (…)` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`, and a
plain `G : Prop` is a goal the step leaves alone. A hypothesis `h` or `g` in an entry is only there to finish
the example; it shows what the goal became. (`P` has nothing to do with the exercise's weights `Pk`.)
Part W: worked combinations on objects that are NOT the exercise's.
Assumed: Lean basics.
-/
import Mathlib

namespace H227Guide

/-! # Part R · Reference entries -/

/-! ## Formulas with fractions -/

/-- a function with a denominator, for R1 -/
noncomputable def share (m n : ℝ) : ℝ := m / (m + n)

/-! ### R1. `unfold f` · goal: every `f …` → its body -/
example (m n : ℝ) (P : ℝ → Prop) (h : P (m / (m + n))) : P (share m n) := by
  unfold share
  exact h

/-! ### R2. `field_simp` · goal: an equation with `/ d` → one without; needs `d ≠ 0` -/
example (y z w d : ℝ) (hd : 0 < d) (h : y * d - z ^ 2 = d * w) : y - z ^ 2 / d = w := by
  field_simp
  exact h

/-! ### R3. `ring` · closes an equation between polynomials; anything else, such as a `∑`, is an unknown -/
example (y z d : ℝ) : (y * d + z) ^ 2 = d * (y ^ 2 * d + 2 * y * z) + z ^ 2 := by
  ring

/-! ## Functions defined by recursion on a number -/

/-- the savings after `n` months: start with `s`, then double and add 1 every month -/
noncomputable def save (s : ℝ) : ℕ → ℝ
  | 0 => s
  | n + 1 => 2 * save s n + 1

/-! ### R4. `induction n with` · goal → the goal at `0`, and the goal at `n + 1` with `ih` at `n` -/
example (Q : ℕ → Prop) (h0 : Q 0) (hs : ∀ n, Q n → Q (n + 1)) (n : ℕ) : Q n := by
  induction n with
  | zero => exact h0
  | succ n ih =>
    exact hs n ih

/-! The two goals side by side. The word `induction'` belongs to the same tactic. -/
example (Q : ℕ → Prop) (h0 : Q 0) (hs : ∀ n, Q n → Q (n + 1)) (n : ℕ) : Q n := by
  induction' n with n ih
  · exact h0
  · exact hs n ih

/-! ### R5. `exact h` up to a definition · closes the goal: `save s 0` is `s` by definition -/
example (s : ℝ) (h : 0 ≤ s) : 0 ≤ save s 0 := by
  exact h

/-! ### R6. `rw [f]` for a recursive `f` · goal: one step of the recursion -/
example (s : ℝ) (n : ℕ) (P : ℝ → Prop) (h : P (2 * save s n + 1)) : P (save s (n + 1)) := by
  rw [save]
  exact h

example (s : ℝ) (P : ℝ → Prop) (h : P s) : P (save s 0) := by
  rw [save]
  exact h

/-! ### R7. `positivity` · closes `0 ≤ e` or `0 < e`, reading the sign off the shape of `e`
It finds `0 ≤ save s n` in the context, and knows that an even power is `≥ 0`. -/
example (s m t : ℝ) (n : ℕ) (hm : 0 < m) (hn : 0 ≤ save s n) : 0 ≤ (m + t ^ 2 * save s n) * t ^ 2 := by
  positivity

/-! ### R8. `rfl` · closes an equation whose two sides compute to the same thing -/
example (s : ℝ) (n : ℕ) : 2 * save s n + 1 = save s (n + 1) := by
  rfl

/-! ## Sums over `0, …, n - 1` -/

/-! ### R9. `Finset.sum_range_succ'` · goal: the term for `0` leaves the sum, the others shift down by one -/
example (f : ℕ → ℝ) (n : ℕ) (P : ℝ → Prop) (h : P (∑ k ∈ Finset.range n, f (k + 1) + f 0)) :
    P (∑ k ∈ Finset.range (n + 1), f k) := by
  rw [Finset.sum_range_succ']
  exact h

/-! ### R10. `simp only [T]` · goal: rewrites with `T` everywhere, also under `∑` for every `k` -/
example (f g : ℕ → ℝ) (T : ∀ k, f (k + 1) = g k) (n : ℕ) (P : ℝ → Prop)
    (h : P (∑ k ∈ Finset.range n, g k ^ 2)) : P (∑ k ∈ Finset.range n, f (k + 1) ^ 2) := by
  simp only [T]
  exact h

/-! ## A function given by cases -/

/-! ### R11. `| 0 => …` and `| k + 1 => …` · defines a function on `ℕ` by its value at `0` and at `k + 1` -/
/-- first `7`, then the numbers `w 0, w 1, …`, each doubled -/
noncomputable def bump (w : ℕ → ℝ) : ℕ → ℝ
  | 0 => 7
  | k + 1 => 2 * w k

/-! ## Induction when an argument changes -/

/-! ### R12. `induction n generalizing x with` · as R4, but `ih` holds for every `x` -/
example (Q : ℕ → ℝ → Prop) (h0 : ∀ x, Q 0 x) (hs : ∀ n x, Q n (x + 1) → Q (n + 1) x) (n : ℕ) (x : ℝ) :
    Q n x := by
  induction n generalizing x with
  | zero => exact h0 x
  | succ n ih =>
    exact hs n x (ih (x + 1))

example (Q : ℕ → ℝ → Prop) (h0 : ∀ x, Q 0 x) (hs : ∀ n x, Q n (x + 1) → Q (n + 1) x) (n : ℕ) (x : ℝ) :
    Q n x := by
  induction' n with n ih generalizing x
  · exact h0 x
  · exact hs n x (ih (x + 1))

/-! ### R13. `simp [f, g]` · opens the definitions and closes the goal; `∑` over `range 0` becomes `0` -/
example (f : ℕ → ℝ) (s : ℝ) : ∑ k ∈ Finset.range 0, f k + save s 0 = s := by
  simp [save]

/-! ### R14. `rw [T]` · goal: the left side of a proved equation `T` → its right side
Lean finds the arguments of `T` by matching the goal. -/
theorem save_step (s : ℝ) (n : ℕ) : save s (n + 1) = save (2 * s + 1) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [save, ih]
    rfl

example (s : ℝ) (n : ℕ) (P : ℝ → Prop) (h : P (save (2 * s + 1) n)) : P (save s (n + 1)) := by
  rw [save_step]
  exact h

/-! ### R15. `have h := ih a w` · context gains a `∀` fact at the values you choose -/
example (Q : ℝ → (ℕ → ℝ) → Prop) (ih : ∀ (x : ℝ) (w : ℕ → ℝ), Q x w) (y : ℝ) (w : ℕ → ℝ) (G : Prop)
    (g : Q (y + w 0) (fun j => w (j + 1)) → G) : G := by
  have h := ih (y + w 0) (fun j => w (j + 1))
  exact g h

/-! ### R16. `linarith` · closes a linear goal from the hypotheses; a product of variables is one unknown -/
example (e c m t y : ℝ) (h1 : m * y ^ 2 ≤ c) (h2 : e + m * y ^ 2 = t + m * t ^ 2) (h3 : 0 ≤ m * t ^ 2) :
    t ≤ e + c := by
  linarith

/-! ## Building a witness -/

/-! ### R17. `refine ⟨w, ?_, ?_⟩` · goal `∃ w, A w ∧ B w` → the two goals for the `w` you give -/
example (A B : (ℕ → ℝ) → Prop) (w : ℕ → ℝ) (ha : A w) (hb : B w) : ∃ v, A v ∧ B v := by
  refine ⟨w, ?_, ?_⟩
  exacts [ha, hb]

/-! ### R18. `intro k hk` · goal `∀ k < n, …` → context gains `k` and `hk` -/
example (Q : ℕ → Prop) (n : ℕ) (h : ∀ k, k < n → Q k) : ∀ k < n, Q k := by
  intro k hk
  exact h k hk

/-! ### R19. `omega` · closes goals about `ℕ` with `+`, `-`, `<`, `=`; also any goal if the context is impossible -/
example (n k : ℕ) : n + 2 - 1 - (k + 1) = n - k := by
  omega

example (G : Prop) (k : ℕ) (hk : k < 0) : G := by
  omega

/-! ### R20. `obtain ⟨w, hw, hc⟩ := h` · context: an `∃ … ∧ …` → the object and its two properties -/
example (A B : (ℕ → ℝ) → Prop) (G : Prop) (h : ∃ v, A v ∧ B v) (g : ∀ v, A v → B v → G) : G := by
  obtain ⟨w, hw, hc⟩ := h
  exact g w hw hc

/-! ### R21. `cases k with` · goal → the goal at `0` and the goal at `k + 1`; there is no `ih` -/
example (Q : ℕ → Prop) (n : ℕ) (h0 : Q 0) (hs : ∀ k, k + 1 < n → Q (k + 1)) (k : ℕ) (hk : k < n) :
    Q k := by
  cases k with
  | zero => exact h0
  | succ k =>
    exact hs k hk

example (Q : ℕ → Prop) (n : ℕ) (h0 : Q 0) (hs : ∀ k, k + 1 < n → Q (k + 1)) (k : ℕ) (hk : k < n) :
    Q k := by
  rcases k with _ | k
  · exact h0
  · exact hs k hk

/-! ### R22. `simp only [f]` for an `f` given by cases · goal: `f` at `0` and at `k + 1` → its values
It reaches both places at once, also under `fun j =>`. -/
example (w : ℕ → ℝ) (P : ℝ → (ℕ → ℝ) → Prop) (h : P 7 (fun j => 2 * w j)) :
    P (bump w 0) (fun j => bump w (j + 1)) := by
  simp only [bump]
  exact h

/-! ### R23. `exact hv k (by omega)` · closes the goal with `hv : ∀ k < n, …`; `omega` proves the bound -/
example (Q : ℕ → Prop) (n k : ℕ) (hv : ∀ k < n, Q k) (hk : k + 1 < n + 1) : Q k := by
  exact hv k (by omega)

/-! ### R24. `rw [T hm hn]` · as R14, for a `T` with hypotheses: you give their proofs -/
theorem share_eq {m n : ℝ} (hm : 0 < m) (hn : 0 ≤ n) (y : ℝ) :
    share m n * y = y - n * y / (m + n) := by
  unfold share
  field_simp
  ring

example (m n z : ℝ) (hm : 0 < m) (hn : 0 ≤ n) (P : ℝ → Prop) (h : P (z - n * z / (m + n))) :
    P (share m n * z) := by
  rw [share_eq hm hn]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. The sign of a difference: write it without `-` first (R2, R3), then R7 -/
example (m n : ℝ) (hm : 0 < m) (hn : 0 ≤ n) : 0 ≤ m - m ^ 2 / (m + n) := by
  have hform : m - m ^ 2 / (m + n) = m * n / (m + n) := by
    field_simp
    ring
  rw [hform]
  positivity

/-! ### W2. The first term of a sum, and a rule for the others: R9, R10, R3 -/
example (f g : ℕ → ℝ) (T : ∀ k, f (k + 1) = g k) (n : ℕ) (z : ℝ) :
    ∑ k ∈ Finset.range (n + 1), f k ^ 2 + z = f 0 ^ 2 + (∑ k ∈ Finset.range n, g k ^ 2 + z) := by
  rw [Finset.sum_range_succ']
  simp only [T]
  ring

/-- how far a cart drives that starts at `x`, makes the moves `w 0, w 1, …` (`n` of them), then returns to `0` -/
noncomputable def drive : ℕ → ℝ → (ℕ → ℝ) → ℝ
  | 0, x, _ => |x|
  | n + 1, x, w => |w 0| + drive n (x + w 0) (fun j => w (j + 1))

/-! ### W3. A lower bound by induction where the start and the moves change: R12, R13, R6, R15, R16
`abs_add_le` is the triangle inequality `|y + z| ≤ |y| + |z|`. -/
example (n : ℕ) (x : ℝ) (w : ℕ → ℝ) : |x| ≤ drive n x w := by
  induction' n with n ih generalizing x w
  · simp [drive]
  rw [drive]
  have hnext := ih (x + w 0) (fun j => w (j + 1))
  have hstep : |x| ≤ |x + w 0| + |w 0| := by
    have h := abs_add_le (x + w 0) (-w 0)
    simpa using h
  linarith

/-! ### W4. A sequence built from the front: R20, R17, R18, R21, R22, R23
`bump w` (R11) puts `7` in front of the doubled `w`. (Here `fun k => 7 * 2 ^ k` would also do.) -/
example (n : ℕ) : ∃ w : ℕ → ℝ, w 0 = 7 ∧ ∀ k < n + 1, w k = 7 * 2 ^ k := by
  induction' n with n ih
  · refine ⟨fun _ => 7, rfl, ?_⟩
    intro k hk
    have hk0 : k = 0 := by omega
    rw [hk0]
    norm_num
  obtain ⟨w, hw0, hw⟩ := ih
  refine ⟨bump w, rfl, ?_⟩
  intro k hk
  rcases k with _ | k
  · norm_num [bump]
  simp only [bump]
  rw [hw k (by omega)]
  ring

end H227Guide
