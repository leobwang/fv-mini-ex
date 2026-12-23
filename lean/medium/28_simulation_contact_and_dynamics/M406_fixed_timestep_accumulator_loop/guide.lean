/- Guide for M406 (Fix your timestep: the accumulator loop is frame-rate independent).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (repeated halving, a bank account).
Assumed: Lean basics.
-/
import Mathlib

namespace M406Guide

/-! # Part R · Reference entries -/

/-! ## A loop written as a recursion -/

/-- How often `n` can be halved before it drops to 1 or 0. The recursive call is on `n / 2`. -/
def halvings (n : ℕ) : ℕ :=
  if 1 < n then halvings (n / 2) + 1 else 0
termination_by n
decreasing_by omega

/-! ### R1. `induction n using Nat.strong_induction_on with` · context gains `ih`, for every `m < n`
There is one case only, and no separate case for 0. Its name is `_`. Usually you write the proof after `=>`;
here and in R8, W1 and W2, `?_` postpones it, so that each step stands on its own line. -/
example (Q : ℕ → Prop) (hs : ∀ n, (∀ m < n, Q m) → Q n) (n : ℕ) : Q n := by
  induction n using Nat.strong_induction_on with
    | _ n ih => ?_
  exact hs n ih

/-! ### R2. `rw [halvings]` for a recursive function · goal: one call → its body, once -/
example (n : ℕ) (P : ℕ → Prop) (h : P (if 1 < n then halvings (n / 2) + 1 else 0)) :
    P (halvings n) := by
  rw [halvings]
  exact h

/-! ### R3. `split_ifs with hc` · goal list: one goal per branch of the `if`; context gains `hc` -/
example (A : Prop) [Decidable A] (x y : ℕ) (P : ℕ → Prop) (h1 : A → P x) (h2 : ¬A → P y) :
    P (if A then x else y) := by
  split_ifs with hc
  · exact h1 hc
  · exact h2 hc

/-! ### R4. `rw [ih m (by omega)]` · goal: use a hypothesis that holds below a bound
`omega` proves `n - k < n` from `hc`. It reads `∧`, `¬`, `≤` and `<` in the context. -/
example (g u : ℕ → ℕ) (n k : ℕ) (ih : ∀ m < n, g m = u m) (hc : 0 < k ∧ k ≤ n) (P : ℕ → Prop)
    (h : P (u (n - k))) : P (g (n - k)) := by
  rw [ih (n - k) (by omega)]
  exact h

/-! ## Division and remainder of natural numbers -/

/-! ### R5. `Nat.div_eq_sub_div hk hkn` · `n / k = (n - k) / k + 1` when `0 < k` and `k ≤ n` · goal -/
example (n k : ℕ) (hk : 0 < k) (hkn : k ≤ n) (P : ℕ → Prop) (h : P ((n - k) / k + 1)) :
    P (n / k) := by
  rw [Nat.div_eq_sub_div hk hkn]
  exact h

/-! ### R6. `Nat.mod_eq_sub_mod hkn` · `n % k = (n - k) % k` when `k ≤ n` · goal -/
example (n k : ℕ) (hkn : k ≤ n) (P : ℕ → Prop) (h : P ((n - k) % k)) : P (n % k) := by
  rw [Nat.mod_eq_sub_mod hkn]
  exact h

/-! ### R7. `Nat.div_eq_of_lt hn`, `Nat.mod_eq_of_lt hn` · `n / k = 0`, `n % k = n` when `n < k` · goal -/
example (n k : ℕ) (hn : n < k) (P : ℕ → ℕ → Prop) (h : P 0 n) : P (n / k) (n % k) := by
  rw [Nat.div_eq_of_lt hn]
  rw [Nat.mod_eq_of_lt hn]
  exact h

/-! ## Induction over a list, and folds -/

/-! ### R8. `induction xs generalizing b with` · goal list: `[]` and `x :: xs`; `ih` holds for EVERY `b`
Here `?_` postpones both proofs, so that you see the two goals together. -/
example (Q : ℕ → List ℕ → Prop) (h0 : ∀ b, Q b []) (hs : ∀ b x xs, (∀ b, Q b xs) → Q b (x :: xs))
    (b : ℕ) (xs : List ℕ) : Q b xs := by
  induction xs generalizing b with
    | nil => ?_
    | cons x xs ih => ?_
  · exact h0 b
  · exact hs b x xs ih

/-- The balance of an account that starts at `b`, after the payments `xs`. -/
def balance (b : ℕ) (xs : List ℕ) : ℕ := xs.foldl (fun a x => a + x) b

/-! ### R9. `rw [balance, List.foldl_cons, ← balance]` · goal: do the first element of a fold
Unfold the name, take out one element, fold the name back. For `[]` the lemma is `List.foldl_nil`. -/
example (b x : ℕ) (xs : List ℕ) (P : ℕ → Prop) (h : P (balance (b + x) xs)) :
    P (balance b (x :: xs)) := by
  rw [balance]
  rw [List.foldl_cons]
  rw [← balance]
  exact h
example (b : ℕ) (P : ℕ → Prop) (h : P b) : P (balance b []) := by
  rw [balance]
  rw [List.foldl_nil]
  exact h

/-- A function on pairs that is defined with a `let`. -/
def move (g : ℕ → ℕ × ℕ) (p : ℕ × ℕ) (d : ℕ) : ℕ × ℕ :=
  let r := g (p.2 + d)
  (p.1 + r.1, r.2)

/-! ### R10. `simp only [move, hg]` · goal: definition → body, with the equation `hg` used inside
It also substitutes the `let` and computes `.1` and `.2` of a pair. -/
example (g : ℕ → ℕ × ℕ) (hg : ∀ n, g n = (2 * n, 5)) (a b d : ℕ) (P : ℕ × ℕ → Prop)
    (h : P (a + 2 * (b + d), 5)) : P (move g (a, b) d) := by
  simp only [move, hg]
  exact h

/-! ## Iterates and sums -/

/-! ### R11. `Function.iterate_add_apply` · `g^[m + n] x = g^[m] (g^[n] x)`; right to left it merges · goal -/
example {α : Type} (g : α → α) (m n : ℕ) (x : α) (P : α → Prop) (h : P (g^[m + n] x)) :
    P (g^[m] (g^[n] x)) := by
  rw [← Function.iterate_add_apply]
  exact h

/-! Zero applications change nothing, and `rfl` knows it. -/
example {α : Type} (g : α → α) (x : α) : x = g^[0] x := by
  rfl

/-! ### R12. `List.sum_cons`, `List.sum_nil` · goal: the sum of `x :: xs` and of `[]` -/
example (x : ℕ) (xs : List ℕ) (P : ℕ → Prop) (h : P (x + xs.sum)) : P (x :: xs).sum := by
  rw [List.sum_cons]
  exact h
example (P : ℕ → Prop) (h : P 0) : P ([] : List ℕ).sum := by
  rw [List.sum_nil]
  exact h

/-! ## Taking a multiple out of `/` and `%` -/

/-! ### R13. `have e := Nat.mod_add_div n k` · context gains the division equation -/
example (n k : ℕ) (G : Prop) (h : n % k + k * (n / k) = n → G) : G := by
  have e := Nat.mod_add_div n k
  exact h e

/-! ### R14. `omega` · closes linear goals; `n % k` and `k * (n / k)` count as unknown numbers -/
example (n k x : ℕ) (e : n % k + k * (n / k) = n) : x + n = k * (n / k) + (n % k + x) := by
  omega

/-! ### R15. `Nat.add_mul_div_left m q hk`, `Nat.add_mul_mod_self_left` · goal: `m + k * q` under `/` and `%`
`(m + k * q) / k = m / k + q` needs `hk : 0 < k`. `(m + k * q) % k = m % k` needs nothing. -/
example (m k q : ℕ) (hk : 0 < k) (P : ℕ → ℕ → Prop) (h : P (m / k + q) (m % k)) :
    P ((m + k * q) / k) ((m + k * q) % k) := by
  rw [Nat.add_mul_div_left _ _ hk]
  rw [Nat.add_mul_mod_self_left]
  exact h

/-! ### R16. `Nat.mod_lt n hk` · closes `n % k < k`; as an argument it fills a hypothesis of that form -/
example (n k : ℕ) (hk : 0 < k) : n % k < k := by
  exact Nat.mod_lt n hk

/-! ### R17. `Nat.zero_add`, `Nat.add_zero` · goal: `0 + n` and `n + 0` → `n` -/
example (n m : ℕ) (P : ℕ → ℕ → Prop) (h : P n m) : P (0 + n) (m + 0) := by
  rw [Nat.zero_add]
  rw [Nat.add_zero]
  exact h

/-! ### R18. `rw [e]` twice with a general equation `e` · goal: each `rw` fixes one value of `x` -/
example (g u : ℕ → ℕ) (e : ∀ x, g x = u x) (a b : ℕ) (P : ℕ → ℕ → Prop) (h : P (u a) (u b)) :
    P (g a) (g b) := by
  rw [e]
  rw [e]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A bound on a loop count: R1–R4. Here `ih` has a second hypothesis, `0 < m` -/
example (n : ℕ) (hn : 0 < n) : 2 ^ halvings n ≤ n := by
  induction n using Nat.strong_induction_on with
    | _ n ih => ?_
  rw [halvings]
  split_ifs with hc
  -- first goal: `hc : 1 < n`
  rw [pow_succ]
  have h2 := ih (n / 2) (by omega) (by omega)
  omega
  -- second goal: `hc : ¬1 < n`
  rw [pow_zero]
  omega

/-! ### W2. A fold with a changing start value: R8, R9, R12 -/
example (b : ℕ) (xs : List ℕ) : balance b xs = b + xs.sum := by
  induction xs generalizing b with
    | nil => rfl
    | cons x xs ih => ?_
  rw [balance, List.foldl_cons, ← balance]
  rw [ih]
  rw [List.sum_cons]
  omega

/-! ### W3. From the quotient and the remainder back to the number: R13, R14 -/
example (n k q : ℕ) (hq : n / k = q) (hr : n % k = 3) : n + 1 = k * q + 4 := by
  have e := Nat.mod_add_div n k
  rw [hq, hr] at e
  omega

end M406Guide
