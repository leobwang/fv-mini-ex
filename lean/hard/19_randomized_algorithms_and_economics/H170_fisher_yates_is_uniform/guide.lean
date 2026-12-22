/- Guide for H170 (Fisher–Yates produces a uniform permutation).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (coins, `Bool`, fixed permutations).
Assumed: Lean basics.
-/
import Mathlib

namespace H170Guide

/-! # Part R · Reference entries -/

/-! ## Permutations of `Fin (n + 1)` -/

/-! ### R1. `refine Equiv.ext fun x => ?_` · goal `σ = τ` → context gains `x`, goal is one position -/
example {α : Type} (σ τ : Equiv.Perm α) (h : ∀ x, σ x = τ x) : σ = τ := by
  refine Equiv.ext fun x => ?_
  exact h x

/-! ### R2. `rw [Equiv.Perm.mul_apply]` · goal: a product applied to `x` → `τ` first, then `σ` -/
example {α : Type} (σ τ : Equiv.Perm α) (x : α) (P : α → Prop) (h : P (σ (τ x))) :
    P ((σ * τ) x) := by
  rw [Equiv.Perm.mul_apply]
  exact h

/-! ### R3. `rw [d]` · goal: a defined name (with its arguments) → its body -/
def twice {α : Type} (τ : Equiv.Perm α) : Equiv.Perm α := τ * τ
example {α : Type} (τ : Equiv.Perm α) (P : Equiv.Perm α → Prop) (h : P (τ * τ)) : P (twice τ) := by
  rw [twice]
  exact h

/-! ### R4. `cases i using Fin.cases with | zero => ?_ | succ j => ?_` · goal list: one goal for
position `0`, one for position `j.succ` (that is, `j + 1`) with `j : Fin n` -/
example {n : ℕ} (P : Fin (n + 1) → Prop) (h0 : P 0) (hs : ∀ j : Fin n, P j.succ) (i : Fin (n + 1)) :
    P i := by
  cases i using Fin.cases with | zero => ?_ | succ j => ?_
  · exact h0
  · exact hs j

/-! ### R5. `rw [Equiv.Perm.decomposeFin_symm_apply_zero]` · goal: the value at position `0` → `p` -/
example {n : ℕ} (p : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) (P : Fin (n + 1) → Prop) (h : P p) :
    P (Equiv.Perm.decomposeFin.symm (p, σ) 0) := by
  rw [Equiv.Perm.decomposeFin_symm_apply_zero]
  exact h

/-! ### R6. `rw [Equiv.Perm.decomposeFin_symm_apply_succ]` · goal: the value at `j.succ` → a swap of `(σ j).succ` -/
example {n : ℕ} (p : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) (j : Fin n) (P : Fin (n + 1) → Prop)
    (h : P (Equiv.swap 0 p (σ j).succ)) : P (Equiv.Perm.decomposeFin.symm (p, σ) j.succ) := by
  rw [Equiv.Perm.decomposeFin_symm_apply_succ]
  exact h

/-! ### R7. `rw [Equiv.swap_apply_left]` · goal: `swap a b` applied to `a` → `b` -/
example {α : Type} [DecidableEq α] (a b : α) (P : α → Prop) (h : P b) : P (Equiv.swap a b a) := by
  rw [Equiv.swap_apply_left]
  exact h

/-! ### R8. `rw [Equiv.swap_self, Equiv.refl_apply]` · goal: `swap a a` applied to `x` → `x` -/
example {α : Type} [DecidableEq α] (a x : α) (P : α → Prop) (h : P x) : P (Equiv.swap a a x) := by
  rw [Equiv.swap_self]
  rw [Equiv.refl_apply]
  exact h

/-! ## A probability as a finite sum -/

/-! ### R9. `ext b` · goal: equal distributions → context gains `b`, goal is equal probabilities at `b` -/
example {β : Type} (p q : PMF β) (h : ∀ b, p b = q b) : p = q := by
  ext b
  exact h b

/-! ### R10. `rw [PMF.map_apply]` · goal: probability of `b` under `p.map f` → sum over all inputs -/
open Classical in
example {α β : Type} (f : α → β) (p : PMF α) (b : β) (P : ENNReal → Prop)
    (h : P (∑' a, if b = f a then p a else 0)) : P ((p.map f) b) := by
  rw [PMF.map_apply]
  exact h

/-! ### R11. `rw [tsum_fintype]` · goal: infinite sum `∑'` over a finite type → finite sum `∑` -/
example {α : Type} [Fintype α] (f : α → ENNReal) (P : ENNReal → Prop) (h : P (∑ a, f a)) :
    P (∑' a, f a) := by
  rw [tsum_fintype]
  exact h

/-! ### R12. `simp only [PMF.uniformOfFintype_apply]` · goal: uniform probability → `1 / (number of values)`
`simp only`, not `rw`, when the probability sits under `∑ a`, where `rw` cannot go. -/
example {α : Type} [Fintype α] [Nonempty α] (P : ENNReal → Prop) (s : α → Prop) [DecidablePred s]
    (h : P (∑ a, if s a then (↑(Fintype.card α))⁻¹ else 0)) :
    P (∑ a, if s a then PMF.uniformOfFintype α a else 0) := by
  simp only [PMF.uniformOfFintype_apply]
  exact h

/-! ## A sum with one nonzero term -/

/-! ### R13. `rw [Fintype.sum_eq_single x]` · goal list: the sum → its term at `x`, plus the goal
"every other term is 0" -/
example {α : Type} [Fintype α] (f : α → ENNReal) (x : α) (P : ENNReal → Prop) (h : P (f x))
    (hz : ∀ a, a ≠ x → f a = 0) : P (∑ a, f a) := by
  rw [Fintype.sum_eq_single x]
  · exact h
  · exact hz

/-! ### R14. `rw [if_pos hc]` / `rw [if_neg]` · goal: an `if` → its first / second branch
`if_neg` without an argument adds the side goal `¬c`; `intro` works on it, since `¬c` is `c → False`. -/
example {α : Type} (c : Prop) [Decidable c] (hc : c) (x y : α) (P : α → Prop) (h : P x) :
    P (if c then x else y) := by
  rw [if_pos hc]
  exact h

example {α : Type} (c : Prop) [Decidable c] (hc : c → False) (x y : α) (P : α → Prop) (h : P y) :
    P (if c then x else y) := by
  rw [if_neg]
  · exact h
  · intro hb
    exact hc hb

/-! ### R15. `apply ha` with `ha : a ≠ x` · goal `False` → goal `a = x` -/
example {α : Type} (a x : α) (ha : a ≠ x) (h : a = x) : False := by
  apply ha
  exact h

/-! ### R16. `rw [e.apply_symm_apply]`, `rw [e.symm_apply_apply]` · goal: a bijection and its inverse cancel -/
example {α β : Type} (e : α ≃ β) (b : β) (P : β → Prop) (h : P b) : P (e (e.symm b)) := by
  rw [e.apply_symm_apply]
  exact h

example {α β : Type} (e : α ≃ β) (a : α) (P : α → Prop) (h : P a) : P (e.symm (e a)) := by
  rw [e.symm_apply_apply]
  exact h

/-! ### R17. `rw [Fintype.card_congr e]` · goal: size of `α` → size of `β`, given a bijection `e : α ≃ β` -/
example {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (P : ℕ → Prop) (h : P (Fintype.card β)) :
    P (Fintype.card α) := by
  rw [Fintype.card_congr e]
  exact h

/-! ## Two draws in a row -/

/-! ### R18. `rw [PMF.bind_apply]` · goal: probability of `b` under `p.bind k` → sum over the first draw -/
example {α β : Type} (p : PMF α) (k : α → PMF β) (b : β) (P : ENNReal → Prop)
    (h : P (∑' a, p a * k a b)) : P ((p.bind k) b) := by
  rw [PMF.bind_apply]
  exact h

/-! ### R19. `rw [Fintype.sum_prod_type_right]` · goal: sum over pairs → nested sums, second component outside -/
example {α β : Type} [Fintype α] [Fintype β] (f : α × β → ENNReal) (P : ENNReal → Prop)
    (h : P (∑ y, ∑ x, f (x, y))) : P (∑ z, f z) := by
  rw [Fintype.sum_prod_type_right]
  exact h

/-! ### R20. `refine Finset.sum_congr rfl fun a _ => ?_` · goal: equal sums → context gains `a`, goal is
equal terms at `a` -/
example {α : Type} [Fintype α] (f g : α → ENNReal) (h : ∀ a, f a = g a) : ∑ a, f a = ∑ a, g a := by
  refine Finset.sum_congr rfl fun a _ => ?_
  exact h a

/-! ### R21. `rw [Finset.mul_sum]` · goal: a factor in front of a sum moves inside -/
example {α : Type} [Fintype α] (r : ENNReal) (f : α → ENNReal) (P : ENNReal → Prop)
    (h : P (∑ a, r * f a)) : P (r * ∑ a, f a) := by
  rw [Finset.mul_sum]
  exact h

/-! ### R22. `rw [mul_ite, mul_zero]` · goal: a factor in front of `if c then x else 0` moves into the `if` -/
example (c : Prop) [Decidable c] (r x : ENNReal) (P : ENNReal → Prop)
    (h : P (if c then r * x else 0)) : P (r * if c then x else 0) := by
  rw [mul_ite]
  rw [mul_zero]
  exact h

/-! ## Sizes and inverses in `ℝ≥0∞` -/

/-! ### R23. `rw [Fintype.card_prod, Nat.cast_mul]` · goal: size of a type of pairs → product of two sizes -/
example {α β : Type} [Fintype α] [Fintype β] (P : ENNReal → Prop)
    (h : P (↑(Fintype.card α) * ↑(Fintype.card β))) : P ↑(Fintype.card (α × β)) := by
  rw [Fintype.card_prod]
  rw [Nat.cast_mul]
  exact h

/-! ### R24. `rw [ENNReal.mul_inv h₁ h₂]` · goal: `(x * y)⁻¹` → `x⁻¹ * y⁻¹`
`h₁ : x ≠ 0 ∨ y ≠ ⊤` and `h₂ : x ≠ ⊤ ∨ y ≠ 0` (`⊤` is `∞`). A cast natural number is never `⊤`. -/
example (m k : ℕ) (P : ENNReal → Prop) (h : P ((↑m)⁻¹ * (↑k)⁻¹)) :
    P ((↑m * ↑k : ENNReal)⁻¹) := by
  rw [ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _))]
  exact h

/-! ### R25. `rw [mul_comm]` · goal: swaps the factors of the first product it finds
`rw` then tries `rfl`, so it closes the goal when both sides have become the same. -/
example (x y : ENNReal) (P : ENNReal → Prop) (h : P (y * x)) : P (x * y) := by
  rw [mul_comm]
  exact h

/-! ## Recursion and induction -/

/-! ### R26. `rw [d]` for a recursive `d` · goal: `d (n + 1)` → the right side of its second equation -/
noncomputable def idle : ℕ → PMF Bool
  | 0 => PMF.pure true
  | n + 1 => (idle n).bind fun b => PMF.pure (b && b)
example (n : ℕ) (P : PMF Bool → Prop) (h : P ((idle n).bind fun b => PMF.pure (b && b))) :
    P (idle (n + 1)) := by
  rw [idle]
  exact h

/-! ### R27. `simp only [h]` · goal: rewrites with `h` also under `fun x => …`, where `rw [h]` cannot -/
example {α β : Type} (f g : α → β) (hfg : ∀ x, f x = g x) (p : PMF α) (P : PMF β → Prop)
    (h : P (p.map fun x => g x)) : P (p.map fun x => f x) := by
  simp only [hfg]
  exact h

/-! ### R28. `exact l _` · closes the goal when it is the statement of `l` for some argument
Lean finds the argument `_` by comparing the statement with the goal: here `f` is `fun b => b && b`. -/
example (l : ∀ f : Bool → Bool, (PMF.pure true).map f = PMF.pure (f true)) :
    ((PMF.pure true).map fun b => b && b) = PMF.pure (true && true) := by
  exact l _

/-! ### R29. `induction n with | zero => ?_ | succ n ih => ?_` · goal list: a base goal and a step goal;
the step's context gains `ih`. Each `?_` is then proved by one `·` block. -/
example (P : ℕ → Prop) (h0 : P 0) (hs : ∀ n, P n → P (n + 1)) (n : ℕ) : P n := by
  induction n with | zero => ?_ | succ n ih => ?_
  · exact h0
  · exact hs n ih

/-! ### R30. `rw [Subsingleton.elim x y]` · goal: `x` → `y`, in a type with at most one element -/
example {α : Type} [Subsingleton α] (x y : α) (P : α → Prop) (h : P y) : P x := by
  rw [Subsingleton.elim x y]
  exact h

/-! ### R31. `rw [PMF.pure_apply]` · goal: probability of `b` when the output is always `a` → an `if` -/
open Classical in
example {α : Type} (a b : α) (P : ENNReal → Prop) (h : P (if b = a then 1 else 0)) :
    P (PMF.pure a b) := by
  rw [PMF.pure_apply]
  exact h

/-! ### R32. `rw [Fintype.card_perm, Fintype.card_fin]` · goal: number of permutations of `Fin n` → `n!` -/
example (n : ℕ) (P : ℕ → Prop) (h : P (Nat.factorial n)) :
    P (Fintype.card (Equiv.Perm (Fin n))) := by
  rw [Fintype.card_perm]
  rw [Fintype.card_fin]
  exact h

/-! ### R33. `simp` · closes a numeric goal with a small factorial -/
example : (↑(Nat.factorial 1) : ENNReal)⁻¹ = 1 := by
  simp

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A permutation computed position by position: R1 → R4 → R5, or R6 → R8 -/
example (n : ℕ) : Equiv.Perm.decomposeFin.symm (0, (1 : Equiv.Perm (Fin n))) = 1 := by
  refine Equiv.ext fun x => ?_
  rw [Equiv.Perm.one_apply]
  cases x using Fin.cases with | zero => ?_ | succ j => ?_
  · rw [Equiv.Perm.decomposeFin_symm_apply_zero]
  · rw [Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply, Equiv.Perm.one_apply]

/-! ### W2. The other terms of a sum are 0: R14 → R15, with `x = !b` as the only solution of `b = !x` -/
example (b a : Bool) (r : ENNReal) (ha : a ≠ !b) : (if b = !a then r else 0) = 0 := by
  rw [if_neg]
  intro hb
  apply ha
  rw [hb]
  rw [Bool.not_not]

/-! ### W3. A probability after two draws, as a double sum: R18 → R11 → R20 → R10 → R11 → R21 → R12
`convert h a` is `exact h a`, except that it ignores by which method the two `if`s decide their condition. -/
example (c : Bool) (F : Bool → ENNReal)
    (h : ∀ a, ∑ b, (↑(Fintype.card Bool))⁻¹ * (if c = (a && b) then PMF.uniformOfFintype Bool b else 0) = F a) :
    ((PMF.uniformOfFintype Bool).bind fun a => (PMF.uniformOfFintype Bool).map fun b => a && b) c =
      ∑ a, F a := by
  rw [PMF.bind_apply]
  rw [tsum_fintype]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [PMF.map_apply]
  rw [tsum_fintype]
  rw [Finset.mul_sum]
  rw [PMF.uniformOfFintype_apply a]
  convert h a

/-! ### W4. One over the number of pairs: R23 → R24 → R25 -/
example : (↑(Fintype.card (Bool × Fin 3)) : ENNReal)⁻¹ =
    (↑(Fintype.card (Fin 3)))⁻¹ * (↑(Fintype.card Bool))⁻¹ := by
  rw [Fintype.card_prod]
  rw [Nat.cast_mul]
  rw [ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _))]
  rw [mul_comm]

/-! ### W5. The step of an induction over a recursive distribution: R26 → `rw [ih]` → R27 → R28
`PMF.bind_pure p` says `(p.bind fun b => PMF.pure b) = p`: drawing `b` and returning it unchanged is just
drawing `b`. The exercise does not need it. -/
example (n : ℕ) (ih : idle n = PMF.pure true) : idle (n + 1) = PMF.pure true := by
  rw [idle]
  rw [ih]
  simp only [Bool.and_self]
  exact PMF.bind_pure _

end H170Guide
