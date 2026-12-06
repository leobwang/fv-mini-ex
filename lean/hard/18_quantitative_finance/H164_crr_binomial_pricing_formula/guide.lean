/- Guide for H164 (The Cox-Ross-Rubinstein formula).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
The guide's own objects, which are NOT the exercise's:
  `grow a f n x`   double `x` at each of `n` steps, then apply `f`; divide by `1 + a` once per step
                   (a recursion on `n` like the exercise's, without branching);
  `F`, `G`         any functions `ℕ → ℝ` (for sums), `f : ℝ → ℝ` (for a payoff-like function).
Part W: worked combinations on these objects.
Assumed: Lean basics (E001–E033), E155 (`q`, the binomial conventions) and M282 (the one-step
risk-neutral price).
-/
import Mathlib

namespace H164Guide

/-- Double the argument at each of `n` steps, then apply `f`; divide by `1 + a` once per step. -/
noncomputable def grow (a : ℝ) (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, x => f x
  | n + 1, x => grow a f n (2 * x) / (1 + a)

/-! # Part R · Reference entries -/

/-! ## Natural-number exponents (`-` on `ℕ` stops at 0) -/

/-! ### R1. `Nat.add_sub_add_right` · goal: `n + k - (m + k)` → `n - m`
The same `+ k` on both sides of a natural-number `-` cancels, with no hypothesis. -/
example (n m k : ℕ) (P : ℕ → Prop) (h : P (n - m)) : P (n + k - (m + k)) := by
  rw [Nat.add_sub_add_right]
  exact h

/-! ### R2. `Nat.sub_add_comm` · `k ≤ n → n + m - k = n - k + m` · goal: `n + m - k` → `n - k + m`
Needs `k ≤ n`: otherwise `n - k` is cut off at `0`. Write `rw [Nat.sub_add_comm hk]`. -/
example (n m k : ℕ) (hk : k ≤ n) (P : ℕ → Prop) (h : P (n - k + m)) : P (n + m - k) := by
  rw [Nat.sub_add_comm hk]
  exact h

/-! ### R3. `ring` · closes identities with a symbolic exponent: `a ^ (n + 1) = a ^ n * a`
It treats `a ^ n` as an unknown, and an exponent such as `n - k` as one block. -/
example (a b : ℝ) (n : ℕ) : a ^ n * (a * b) = a ^ (n + 1) * b := by
  ring

/-! ## Binomial coefficients -/

/-! ### R4. `Nat.choose_succ_succ'` · goal: `(n + 1).choose (k + 1)` → `n.choose k + n.choose (k + 1)`
Pascal's rule. `n.choose k` is "n choose k", a natural number. -/
example (n k : ℕ) (P : ℕ → Prop) (h : P (n.choose k + n.choose (k + 1))) :
    P ((n + 1).choose (k + 1)) := by
  rw [Nat.choose_succ_succ']
  exact h

/-! ### R5. `Nat.cast_add` · goal: `↑(a + b)` → `↑a + ↑b` (the cast `ℕ → ℝ` moves inside a sum) -/
example (a b : ℕ) (P : ℝ → Prop) (h : P ((a : ℝ) + (b : ℝ))) : P ((a + b : ℕ) : ℝ) := by
  rw [Nat.cast_add]
  exact h

/-! ### R6. `rcases Nat.lt_or_ge a b with h | h` · goal list: one goal with `h : a < b`, one with `h : a ≥ b` -/
example (a b : ℕ) (G : Prop) (h1 : a < b → G) (h2 : a ≥ b → G) : G := by
  rcases Nat.lt_or_ge a b with h | h
  exact h1 h
  exact h2 h

/-! ### R7. `rw [show x = y by omega]` · goal: `x` → `y`, for a fact about `ℕ` proved on the spot
`omega` proves linear facts about natural numbers from the hypotheses, `-` included: it knows
that `n - k` is `0` when `k > n`. -/
example (n k : ℕ) (hk : k < n) (P : ℕ → Prop) (h : P (n - (k + 1) + 1)) : P (n - k) := by
  rw [show n - k = n - (k + 1) + 1 by omega]
  exact h

/-! ### R8. `Nat.choose_eq_zero_of_lt` · `n < k → n.choose k = 0` · goal: `n.choose k` → `0`
There is no way to choose more than `n` things out of `n`. -/
example (n k : ℕ) (hk : n < k) (P : ℕ → Prop) (h : P 0) : P (n.choose k) := by
  rw [Nat.choose_eq_zero_of_lt hk]
  exact h

/-! ### R9. `Nat.cast_zero` · goal: `((0 : ℕ) : ℝ)` → `0` -/
example (P : ℝ → Prop) (h : P 0) : P ((0 : ℕ) : ℝ) := by
  rw [Nat.cast_zero]
  exact h

/-! ## Sums over `Finset.range` -/

/-! ### R10. `Finset.sum_range_succ'` · goal: split off the FIRST term, shift the index up by one
`∑ i ∈ range (n + 1), F i = ∑ i ∈ range n, F (i + 1) + F 0`. -/
example (F : ℕ → ℝ) (n : ℕ) (P : ℝ → Prop) (h : P (∑ i ∈ Finset.range n, F (i + 1) + F 0)) :
    P (∑ i ∈ Finset.range (n + 1), F i) := by
  rw [Finset.sum_range_succ']
  exact h

/-! ### R11. `Finset.sum_range_succ` · goal: split off the LAST term
`∑ i ∈ range (n + 1), F i = ∑ i ∈ range n, F i + F n`. -/
example (F : ℕ → ℝ) (n : ℕ) (P : ℝ → Prop) (h : P (∑ i ∈ Finset.range n, F i + F n)) :
    P (∑ i ∈ Finset.range (n + 1), F i) := by
  rw [Finset.sum_range_succ]
  exact h

/-! ### R12. `rw [l _ n]` · rewrites the FIRST sum that matches; the explicit `n` restricts the match
`rw` takes the first sum (reading left to right) that fits the pattern, and rewrites only it (and
identical copies). `Finset.sum_range_succ' _ (n + 1)` only fits a sum over `range (n + 1 + 1)`. -/
example (F G : ℕ → ℝ) (n : ℕ) (P : ℝ → ℝ → Prop)
    (h : P (∑ i ∈ Finset.range (n + 1), F i) (∑ i ∈ Finset.range (n + 1), G (i + 1) + G 0)) :
    P (∑ i ∈ Finset.range (n + 1), F i) (∑ i ∈ Finset.range (n + 1 + 1), G i) := by
  rw [Finset.sum_range_succ' _ (n + 1)]
  exact h

/-! ### R13. `simp only [h]` · rewrites INSIDE a sum, where the index is a bound variable
`rw [h]` fails here: `h j` mentions the summation index `j`, which `rw` cannot reach. -/
example (F G H : ℕ → ℝ) (n : ℕ) (hF : ∀ j, F j = G j + H j) (P : ℝ → Prop)
    (h : P (∑ j ∈ Finset.range n, (G j + H j))) : P (∑ j ∈ Finset.range n, F j) := by
  simp only [hF]
  exact h

/-! ### R14. `add_mul`, `Finset.sum_add_distrib` · goal: `∑ (a + b) * c` → `∑ a * c + ∑ b * c` -/
example (F G H : ℕ → ℝ) (n : ℕ) (P : ℝ → Prop)
    (h : P (∑ j ∈ Finset.range n, F j * H j + ∑ j ∈ Finset.range n, G j * H j)) :
    P (∑ j ∈ Finset.range n, (F j + G j) * H j) := by
  simp only [add_mul, Finset.sum_add_distrib]
  exact h

/-! ### R15. `mul_add`, `Finset.mul_sum` · goal: `a * (∑ F + b)` → `∑ a * F + a * b`
`Finset.mul_sum : a * ∑ i ∈ s, F i = ∑ i ∈ s, a * F i` moves a factor into the sum. -/
example (F : ℕ → ℝ) (a b : ℝ) (n : ℕ) (P : ℝ → Prop)
    (h : P (∑ i ∈ Finset.range n, a * F i + a * b)) :
    P (a * (∑ i ∈ Finset.range n, F i + b)) := by
  rw [mul_add, Finset.mul_sum]
  exact h

/-! ### R16. `simp only [mul_assoc]` · goal: every product bracketed to the right, inside sums too
Two sums that differ only in the brackets of their terms become the same expression. -/
example (F G : ℕ → ℝ) (a : ℝ) (n : ℕ) (P : ℝ → Prop)
    (h : P (∑ i ∈ Finset.range n, a * (F i * G i))) :
    P (∑ i ∈ Finset.range n, a * F i * G i) := by
  simp only [mul_assoc]
  exact h

/-! ### R17. `Nat.choose_succ_self` · goal: `n.choose (n + 1)` → `0` -/
example (n : ℕ) (P : ℕ → Prop) (h : P 0) : P (n.choose (n + 1)) := by
  rw [Nat.choose_succ_self]
  exact h

/-! ### R18. `simp` · cleans the edge terms: `n.choose n`, `n.choose 0`, `n - n`, `n - 0`, `x ^ 0`, `↑0`
(`Nat.choose_self`, `Nat.choose_zero_right`, `Nat.sub_self`, `Nat.sub_zero`, `pow_zero`, casts),
and then `0 * x`, `1 * x`, `x + 0`. -/
example (n : ℕ) (x y : ℝ) (P : ℝ → Prop) (h : P (x + y ^ n)) :
    P ((n.choose n : ℝ) * x ^ (n - n) * x + ((0 : ℕ) : ℝ) * x + (n.choose 0 : ℝ) * x ^ 0 * y ^ (n - 0)) := by
  simp
  exact h

/-! ### R19. `ring` · treats each `∑ …` as one unknown
Its strict first pass (`ring1`) closes the goal when the sums on the two sides are written identically
(R16 helps); otherwise `ring` falls back to `ring_nf`, which also normalizes inside sums. -/
example (F : ℕ → ℝ) (a b : ℝ) (n : ℕ) :
    a * b + ∑ i ∈ Finset.range n, F i = ∑ i ∈ Finset.range n, F i + b * a := by
  ring

/-! ## Induction on the number of periods -/

/-! ### R20. `induction n generalizing x with | zero => … | succ n ih => …` · goal list: case `0`, case `n + 1` with `ih`
`generalizing x` makes the hypothesis `ih` hold for EVERY `x`, so you can use it at `2 * x`.
Arms `?_` leave both cases as goals, so the infoview shows them. -/
example (A : ℕ → ℝ → Prop) (h0 : ∀ x, A 0 x) (hs : ∀ n, (∀ x, A n x) → ∀ x, A (n + 1) x)
    (n : ℕ) (x : ℝ) : A n x := by
  induction n generalizing x with | zero => ?_ | succ n ih => ?_
  · exact h0 x
  · exact hs n ih x

/-! ### R21. `rw [d]` · goal: one step of a recursive `def` at `n + 1` → its right-hand side -/
example (a : ℝ) (f : ℝ → ℝ) (n : ℕ) (x : ℝ) (P : ℝ → Prop)
    (h : P (grow a f n (2 * x) / (1 + a))) : P (grow a f (n + 1) x) := by
  rw [grow]
  exact h

/-! ### R22. `rw [ih]` with `ih : ∀ x, A x = B x` · goal: the first `A _` → `B _`
Each `rw [ih]` picks the first match and its `x`; write `rw [ih, ih]` for two different `x`. -/
example (A B : ℝ → ℝ) (ih : ∀ x, A x = B x) (x y : ℝ) (P : ℝ → ℝ → Prop)
    (h : P (B x) (B y)) : P (A x) (A y) := by
  rw [ih, ih]
  exact h

/-! ### R23. `apply Finset.sum_congr rfl` · goal: two sums over the same range → equal terms
The new goal is `∀ x ∈ range n, F x = G x`: you may use that the index lies in the range. -/
example (F G : ℕ → ℝ) (n : ℕ) (h : ∀ x ∈ Finset.range n, F x = G x) :
    ∑ j ∈ Finset.range n, F j = ∑ j ∈ Finset.range n, G j := by
  apply Finset.sum_congr rfl
  exact h

/-! ### R24. `rw [Finset.mem_range] at hj` · context: `hj : j ∈ range n` → `hj : j < n` -/
example (j n : ℕ) (hj : j ∈ Finset.range n) : j < n := by
  rw [Finset.mem_range] at hj
  exact hj

/-! ### R25. `rw [← thm a (fun j => …)]` · rewrites with an instance of a theorem whose argument is a function
Lean substitutes the `fun` and simplifies `(fun j => e) j` to `e`, so the pattern is the written-out sum. -/
example (hT : ∀ G : ℕ → ℝ, G 0 + G 1 = ∑ j ∈ Finset.range 2, G j) (F : ℕ → ℝ)
    (P : ℝ → Prop) (h : P (F (2 * 0) + F (2 * 1))) :
    P (∑ j ∈ Finset.range 2, F (2 * j)) := by
  rw [← hT (fun j => F (2 * j))]
  exact h

/-! ### R26. `pow_succ` · goal: `a ^ (n + 1)` → `a ^ n * a` -/
example (a : ℝ) (n : ℕ) (P : ℝ → Prop) (h : P (a ^ n * a)) : P (a ^ (n + 1)) := by
  rw [pow_succ]
  exact h

/-! ### R27. `div_div` · `a / b / c = a / (b * c)`; right to left: `rw [← div_div]`
After R26, `x / (D * c)` becomes `x / D / c`: one division per period. -/
example (x D c : ℝ) (P : ℝ → Prop) (h : P (x / D / c)) : P (x / (D * c)) := by
  rw [← div_div]
  exact h

/-! ### R28. `ring` after R26 and R27 · closes `(… / (1 + a) ^ n …) / (1 + a) = … / (1 + a) ^ n / (1 + a)`
`ring` alone fails on `/ (1 + a) ^ (n + 1)`: it expands the power of the sum `1 + a` and can no
longer match it with `(1 + a) ^ n`. Split the power and the division first. -/
example (b c y z : ℝ) (n : ℕ) :
    (b * (y / (1 + c) ^ n) + (1 - b) * (z / (1 + c) ^ n)) / (1 + c) =
      (b * y + (1 - b) * z) / (1 + c) ^ n / (1 + c) := by
  ring

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A coefficient that vanishes past the top: R6, R7, R8, R9, R3 -/
example (n k : ℕ) (a : ℝ) :
    (n.choose (k + 2) : ℝ) * a ^ (n - k) = (n.choose (k + 2) : ℝ) * a ^ 2 * a ^ (n - (k + 2)) := by
  rcases Nat.lt_or_ge (k + 1) n with h | h
  · rw [show n - k = n - (k + 2) + 2 by omega]
    ring
  · rw [Nat.choose_eq_zero_of_lt (by omega : n < k + 2), Nat.cast_zero]
    ring

/-! ### W2. Shift one sum down, the other up: R11, R10 (in that order, by R12), R19 -/
example (F : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), F (j + 1) + F 0 = ∑ j ∈ Finset.range (n + 1), F j + F (n + 1) := by
  rw [Finset.sum_range_succ _ n, Finset.sum_range_succ' _ n]
  ring

/-! ### W3. Terms that agree only on the range: R23, R24, R2 -/
example (F : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), F (n - j + 1) = ∑ j ∈ Finset.range (n + 1), F (n + 1 - j) := by
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  rw [Nat.sub_add_comm (by omega : j ≤ n)]

/-! ### W4. A closed form by induction: R20, R21, R22 (one `ih` only), `rw [show … by ring]`, R26, R27 -/
example (a : ℝ) (f : ℝ → ℝ) (n : ℕ) (x : ℝ) : grow a f n x = f (2 ^ n * x) / (1 + a) ^ n := by
  induction n generalizing x with | zero => simp [grow] | succ n ih => ?_
  rw [grow, ih]
  rw [show (2 : ℝ) ^ n * (2 * x) = 2 ^ (n + 1) * x by ring]
  rw [pow_succ (1 + a), ← div_div]

end H164Guide
