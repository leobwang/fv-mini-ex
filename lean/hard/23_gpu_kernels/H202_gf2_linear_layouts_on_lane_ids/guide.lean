/- Guide for H202 (Triton linear layouts: GF(2) matrices on lane ids).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's: base-3 digits, a toy `sq`,
`twice`, a generic equivalence `e`, generic matrices `M N`, and the 2-bit swizzle `T := !![1,1;0,1]`.
Assumed: Lean basics (E001–E033), E177 (GF(2) as `ZMod 2`, `*ᵥ`, `decide` on matrices).
-/
import Mathlib

open Matrix

namespace H202Guide

/-! # Part R · Reference entries -/

/-! ## Bits of a number (Part 1) -/

/-! ### R1. `finFunctionFinEquiv_symm_apply_val` · digit `b` of `a` in base `m` is `a / m ^ b % m`
`finFunctionFinEquiv.symm a : Fin n → Fin m` lists the `n` base-`m` digits of `a : Fin (m ^ n)`. -/
example (a : Fin (3 ^ 4)) (b : Fin 4) (P : ℕ → Prop) (h : P (a.val / 3 ^ b.val % 3)) :
    P (finFunctionFinEquiv.symm a b).val := by
  rw [finFunctionFinEquiv_symm_apply_val]
  exact h

/-! ### R2. `exact t` up to unfolding · `(x : ZMod 2).val` IS the `Fin 2` value `↑x`
`ZMod 2` is defined to be `Fin 2`, and `ZMod.val` on it is defined to be `Fin.val`. So a proof about
the `Fin` value proves the same fact about `x.val`: `exact` unfolds both sides before comparing. -/
example (x : ZMod 2) (h : Fin.val (n := 2) x = 1) : x.val = 1 := by
  exact h

/-! ### R3. `apply ZMod.val_injective` · goal `x = y` in `ZMod n` → `x.val = y.val`
`ZMod.val_injective n : Function.Injective ZMod.val`: equal values give equal elements. -/
example (x y : ZMod 2) (h : x.val = y.val) : x = y := by
  apply ZMod.val_injective
  exact h

/-! ### R4. `Pi.add_apply` · goal: `(f + g) i` → `f i + g i` (vectors add entrywise) -/
example {ι β : Type} [Add β] (f g : ι → β) (i : ι) (P : β → Prop) (h : P (f i + g i)) :
    P ((f + g) i) := by
  rw [Pi.add_apply]
  exact h

/-! ### R5. `ZMod.val_add` · goal: `(a + b).val` → `(a.val + b.val) % n` -/
example (a b : ZMod 2) (P : ℕ → Prop) (h : P ((a.val + b.val) % 2)) : P (a + b).val := by
  rw [ZMod.val_add]
  exact h

/-! ### R6. `rw [f]` with an argument left open · rewrites the FIRST match only
`rw` fixes the open arguments at the first match (reading the goal left to right), then rewrites
that instance and its identical copies. Two different instances need two `rw`s. -/
def sq (x : ℕ) : ℕ := x * x
example (a b : ℕ) (P : ℕ → Prop) (h : P (a * a + b * b)) : P (sq a + sq b) := by
  rw [sq]
  rw [sq]
  exact h

/-! ### R7. `Nat.xor_div_two_pow` · goal: `(a ^^^ b) / 2 ^ i` → `a / 2 ^ i ^^^ b / 2 ^ i`
`^^^` is bitwise XOR; dividing by `2 ^ i` shifts both sides right by `i` bits. -/
example (a b i : ℕ) (P : ℕ → Prop) (h : P (a / 2 ^ i ^^^ b / 2 ^ i)) : P ((a ^^^ b) / 2 ^ i) := by
  rw [Nat.xor_div_two_pow]
  exact h
-- The same rewrite matches through `↑⟨x, ⋯⟩` (the number of an id built from `x`), which is `x`:
example (a b k i : ℕ) (hk : a ^^^ b < k) (P : ℕ → Prop) (h : P (a / 2 ^ i ^^^ b / 2 ^ i)) :
    P ((⟨a ^^^ b, hk⟩ : Fin k).val / 2 ^ i) := by
  rw [Nat.xor_div_two_pow]
  exact h

/-! ### R8. `Nat.xor_mod_two_eq` · goal: `(a ^^^ b) % 2` → `(a + b) % 2` (the last bit of XOR) -/
example (a b : ℕ) (P : ℕ → Prop) (h : P ((a + b) % 2)) : P ((a ^^^ b) % 2) := by
  rw [Nat.xor_mod_two_eq]
  exact h

/-! ### R9. `Nat.add_mod` · goal: `(a + b) % n` → `(a % n + b % n) % n` -/
example (a b n : ℕ) (P : ℕ → Prop) (h : P ((a % n + b % n) % n)) : P ((a + b) % n) := by
  rw [Nat.add_mod]
  exact h

/-! ## Equivalences and vectors (Part 1) -/

/-! ### R10. `obtain ⟨a, rfl⟩ := e.surjective u` · context: `u` is replaced by `e a` everywhere
`e.surjective u : ∃ a, e a = u`. The pattern `rfl` substitutes, so the goal talks about `e a`. -/
example {α β : Type} (e : α ≃ β) (u : β) (P : β → Prop) (h : ∀ a, P (e a)) : P u := by
  obtain ⟨a, rfl⟩ := e.surjective u
  exact h a

/-! ### R11. `Equiv.symm_apply_apply` · goal: `e.symm (e x)` → `x` -/
example {α β : Type} (e : α ≃ β) (x : α) (P : α → Prop) (h : P x) : P (e.symm (e x)) := by
  rw [Equiv.symm_apply_apply]
  exact h

/-! ### R12. `Matrix.mulVec_add` · goal: `M *ᵥ (x + y)` → `M *ᵥ x + M *ᵥ y` -/
example {m : Type} [Fintype m] (M : Matrix m m (ZMod 2)) (x y : m → ZMod 2)
    (P : (m → ZMod 2) → Prop) (h : P (M *ᵥ x + M *ᵥ y)) : P (M *ᵥ (x + y)) := by
  rw [Matrix.mulVec_add]
  exact h

/-! ## Bijective ↔ invertible (Part 2) -/

/-! ### R13. `rw [← Finite.injective_iff_bijective]` · goal: `Bijective f` → `Injective f`
For `f : α → α` on a finite type, one-to-one already means onto. -/
example {α : Type} [Finite α] (f : α → α) (Q : Prop) (h : Function.Injective f ↔ Q) :
    Function.Bijective f ↔ Q := by
  rw [← Finite.injective_iff_bijective]
  exact h

/-! ### R14. `Matrix.mulVec_injective_iff_isUnit` · goal: `Injective M.mulVec` → `IsUnit M`
Over a field `K` (`ZMod 2`, `ℚ`, `ℝ`): `v ↦ M *ᵥ v` is one-to-one iff `M` has an inverse. -/
example {K m : Type} [Field K] [Fintype m] [DecidableEq m] (M : Matrix m m K) (Q : Prop)
    (h : IsUnit M ↔ Q) : Function.Injective M.mulVec ↔ Q := by
  rw [Matrix.mulVec_injective_iff_isUnit]
  exact h

/-! ### R15. `Matrix.isUnit_iff_isUnit_det` · goal: `IsUnit M` → `IsUnit M.det` -/
example {K m : Type} [Field K] [Fintype m] [DecidableEq m] (M : Matrix m m K) (Q : Prop)
    (h : IsUnit M.det ↔ Q) : IsUnit M ↔ Q := by
  rw [Matrix.isUnit_iff_isUnit_det]
  exact h

/-! ### R16. `have e : f = g ∘ k := rfl` · context gains `f` written as a composition
When `f x` is defined as `g (k x)`, the function `f` IS `g ∘ k` by definition, so `rfl` proves it.
`rw [e]` then puts the composition into the goal. -/
def twice (x : ℕ) : ℕ := Nat.succ (Nat.succ x)
example (P : (ℕ → ℕ) → Prop) (h : P (Nat.succ ∘ Nat.succ)) : P twice := by
  have e : twice = Nat.succ ∘ Nat.succ := rfl
  rw [e]
  exact h

/-! ### R17. `Equiv.comp_bijective` · goal: `Bijective (e ∘ f)` → `Bijective f`
An equivalence on the OUTSIDE of a composition can be dropped. `e ∘ f ∘ g` is `e ∘ (f ∘ g)`. -/
example {α β γ : Type} (f : α → β) (e : β ≃ γ) (Q : Prop) (h : Function.Bijective f ↔ Q) :
    Function.Bijective (e ∘ f) ↔ Q := by
  rw [Equiv.comp_bijective]
  exact h

/-! ### R18. `Equiv.bijective_comp` · goal: `Bijective (f ∘ e)` → `Bijective f`
An equivalence on the INSIDE (applied first) can be dropped. -/
example {α β γ : Type} (e : α ≃ β) (f : β → γ) (Q : Prop) (h : Function.Bijective f ↔ Q) :
    Function.Bijective (f ∘ e) ↔ Q := by
  rw [Equiv.bijective_comp]
  exact h

/-! ## Composition and conversion (Part 3) -/

/-! ### R19. `Matrix.mulVec_mulVec` · goal: `M *ᵥ (N *ᵥ v)` → `(M * N) *ᵥ v`
Lean prints `M *ᵥ (N *ᵥ v)` as `M *ᵥ N *ᵥ v` (`*ᵥ` groups to the right). `simp` uses it by itself. -/
example {m : Type} [Fintype m] (M N : Matrix m m (ZMod 2)) (v : m → ZMod 2)
    (P : (m → ZMod 2) → Prop) (h : P ((M * N) *ᵥ v)) : P (M *ᵥ (N *ᵥ v)) := by
  rw [Matrix.mulVec_mulVec]
  exact h

/-! ### R20. `Equiv.apply_symm_apply` · goal: `e (e.symm y)` → `y` (the other order) -/
example {α β : Type} (e : α ≃ β) (y : β) (P : β → Prop) (h : P y) : P (e (e.symm y)) := by
  rw [Equiv.apply_symm_apply]
  exact h

/-! ### R21. `constructor` on `↔` · goal `A ↔ B` → two goals `A → B` and `B → A` -/
example (A B : Prop) (h1 : A → B) (h2 : B → A) : A ↔ B := by
  constructor
  · exact h1
  · exact h2

/-! ### R22. `apply Matrix.ext_of_mulVec_single` · goal `M = N` → equal on every basis vector
`Pi.single i 1` is the vector with `1` at index `i` and `0` elsewhere; `M *ᵥ Pi.single i 1` is
column `i` of `M`. Matrices with the same columns are equal. -/
example {m : Type} [Fintype m] [DecidableEq m] (M N : Matrix m m (ZMod 2))
    (h : ∀ v, M *ᵥ v = N *ᵥ v) : M = N := by
  apply Matrix.ext_of_mulVec_single
  intro i
  exact h (Pi.single i 1)

/-! ### R23. `rw [← Function.comp_apply (f := g)] at h` · hypothesis: `g (k x)` → `(g ∘ k) x`
`Function.comp_apply : (f ∘ g) x = f (g x)`. Read right to left, its pattern `?f (?g ?x)` matches
almost any application, so pin the outer function with `(f := g)`. -/
example (g k : ℕ → ℕ) (x y : ℕ) (h : g (k x) = y) : (g ∘ k) x = y := by
  rw [← Function.comp_apply (f := g)] at h
  exact h

/-! ### R24. `exact e.injective h` · from `h : e x = e y` conclude `x = y` -/
example {α β : Type} (e : α ≃ β) (x y : α) (h : e x = e y) : x = y := by
  exact e.injective h

/-! ### R25. `rw [← Matrix.mul_assoc]` · goal: `A * (B * C)` → `A * B * C` (`*` groups left) -/
example {m : Type} [Fintype m] (A B C : Matrix m m (ZMod 2)) (P : Matrix m m (ZMod 2) → Prop)
    (h : P (A * B * C)) : P (A * (B * C)) := by
  rw [← Matrix.mul_assoc]
  exact h

/-! ### R26. `Matrix.nonsing_inv_mul` · `IsUnit A.det → A⁻¹ * A = 1`
Write `rw [Matrix.nonsing_inv_mul _ hA]`: `_` is `A` (found from the goal), `hA` the hypothesis. -/
example {m : Type} [Fintype m] [DecidableEq m] (A : Matrix m m (ZMod 2)) (hA : IsUnit A.det)
    (P : Matrix m m (ZMod 2) → Prop) (h : P 1) : P (A⁻¹ * A) := by
  rw [Matrix.nonsing_inv_mul _ hA]
  exact h

/-! ### R27. `Matrix.mul_nonsing_inv` · `IsUnit A.det → A * A⁻¹ = 1` (the other side) -/
example {m : Type} [Fintype m] [DecidableEq m] (A : Matrix m m (ZMod 2)) (hA : IsUnit A.det)
    (P : Matrix m m (ZMod 2) → Prop) (h : P 1) : P (A * A⁻¹) := by
  rw [Matrix.mul_nonsing_inv _ hA]
  exact h

/-! ### R28. `Matrix.one_mul`, `Matrix.mul_one` · goal: `1 * A` → `A`, `A * 1` → `A` -/
example {m : Type} [Fintype m] [DecidableEq m] (A : Matrix m m (ZMod 2))
    (P : Matrix m m (ZMod 2) → Prop) (h : P A) : P (1 * A * 1) := by
  rw [Matrix.one_mul]
  rw [Matrix.mul_one]
  exact h

/-! ### R29. `rintro rfl h` · goal `C = t → ∀ h, Q C h` → `Q t h`: `C` is replaced by the term `t`
`rfl` as a pattern substitutes the variable `C` everywhere, then `h` is introduced. -/
example (a : ℕ) (Q : ℕ → ℕ → Prop) (hq : ∀ h, Q (a + 1) h) (C : ℕ) : C = a + 1 → ∀ h, Q C h := by
  rintro rfl h
  exact hq h

/-! ## A concrete layout (Part 4) -/

/-! ### R30. `decide` · closes an equation between CONCRETE `ZMod 2` matrices
It evaluates every entry. It works on products such as `T * T = 1` and on small determinants
such as `T.det = 1`, but a 5 × 5 determinant (`S.det` in the problem) hits the recursion limit, and
it cannot handle a variable matrix. -/
def T : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![1, 1; 0, 1]
example : T * T = 1 := by decide
example : T.det = 1 := by decide

/-! ### R31. `Matrix.isUnit_det_of_left_inverse` · `B * A = 1 → IsUnit A.det` -/
example {m : Type} [Fintype m] [DecidableEq m] (A B : Matrix m m (ZMod 2)) (hBA : B * A = 1) :
    IsUnit A.det := by
  exact Matrix.isUnit_det_of_left_inverse hBA

/-! ### R32. `Matrix.one_mulVec` · goal: `1 *ᵥ v` → `v` (`simp` uses it by itself) -/
example {m : Type} [Fintype m] [DecidableEq m] (v : m → ZMod 2) (P : (m → ZMod 2) → Prop)
    (h : P v) : P ((1 : Matrix m m (ZMod 2)) *ᵥ v) := by
  rw [Matrix.one_mulVec]
  exact h

/-! ### R33. `simp only [h1] at hc` · rewrites inside a hypothesis, even under `∀`
`rw` cannot rewrite a term that mentions the bound variable (`f x` under `∀ x`); `simp only` can. -/
example (f g : ℕ → ℕ) (h1 : ∀ x, f x = x) (Q : Prop) (hc : (∀ x, g x = f x) ↔ Q) :
    (∀ x, g x = x) ↔ Q := by
  simp only [h1] at hc
  exact hc

/-! ### R34. `rw [hc]` with `hc : A ↔ B` · goal: the proposition `A` → `B` -/
example (A B Q : Prop) (hc : A ↔ B) (h : B ↔ Q) : A ↔ Q := by
  rw [hc]
  exact h

/-! ### R35. `Matrix.inv_eq_left_inv` · `B * A = 1 → A⁻¹ = B` · goal: `A⁻¹` → `B` -/
example {m : Type} [Fintype m] [DecidableEq m] (A B : Matrix m m (ZMod 2)) (hBA : B * A = 1)
    (P : Matrix m m (ZMod 2) → Prop) (h : P B) : P A⁻¹ := by
  rw [Matrix.inv_eq_left_inv hBA]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. The last bit of a XOR, R8 then R9 (the `rw` closes the goal) -/
example (a b : ℕ) : (a ^^^ b) % 2 = (a % 2 + b % 2) % 2 := by
  rw [Nat.xor_mod_two_eq]
  rw [Nat.add_mod]

/-! ### W2. Conjugating by an equivalence does not change bijectivity: R17 → R18 -/
example {α β : Type} (e : α ≃ β) (f : β → β) :
    Function.Bijective (e.symm ∘ f ∘ e) ↔ Function.Bijective f := by
  rw [Equiv.comp_bijective]
  rw [Equiv.bijective_comp]

/-! ### W3. An equation between two compositions, pointwise: `funext`, then `simp` unfolds the
names, the `∘` and the `e (e.symm y)` (R20) by itself -/
def dbl (x : ℕ) : ℕ := 2 * x
example (e : ℕ ≃ ℕ) : (fun x => e.symm (dbl (e x))) ∘ (fun x => e.symm (dbl (e x))) =
    fun x => e.symm (dbl (dbl (e x))) := by
  funext x
  simp

/-! ### W4. Undo a left factor: `A⁻¹ * (A * C) = C`, R25 → R26 → R28 -/
example {m : Type} [Fintype m] [DecidableEq m] (A C : Matrix m m (ZMod 2)) (hA : IsUnit A.det) :
    A⁻¹ * (A * C) = C := by
  rw [← Matrix.mul_assoc]
  rw [Matrix.nonsing_inv_mul _ hA]
  rw [Matrix.one_mul]

/-! ### W5. The 2-bit swizzle `T` undoes itself: R30, then R35 -/
example : T⁻¹ = T := by
  have hT : T * T = 1 := by decide
  rw [Matrix.inv_eq_left_inv hT]

end H202Guide
