/- Guide for H155 (Schnorr special soundness).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (`cube`, `twice`, `a + 1`, `j k : ℕ`).
Assumed: Lean basics.
-/
import Mathlib

namespace H155Guide

/-! # Part R · Reference entries -/

/-! ## Exponents modulo the group's size -/

/-! ### R1. `pow_mod_card` · `y ^ (k % Fintype.card M) = y ^ k` · goal -/
example {M : Type} [Group M] [Fintype M] (y : M) (k : ℕ) (P : M → Prop) (h : P (y ^ k)) :
    P (y ^ (k % Fintype.card M)) := by
  rw [pow_mod_card]
  exact h

/-! ### R2. `ZMod.val_add` · `(a + b).val = (a.val + b.val) % n` · goal -/
example {n : ℕ} [NeZero n] (a b : ZMod n) (P : ℕ → Prop) (h : P ((a.val + b.val) % n)) :
    P (a + b).val := by
  rw [ZMod.val_add]
  exact h

/-! ### R3. `ZMod.val_mul` · `(a * b).val = a.val * b.val % n` · goal -/
example {n : ℕ} (a b : ZMod n) (P : ℕ → Prop) (h : P (a.val * b.val % n)) :
    P (a * b).val := by
  rw [ZMod.val_mul]
  exact h

/-! ### R4. `pow_add` · `y ^ (j + k) = y ^ j * y ^ k` · goal -/
example {M : Type} [Monoid M] (y : M) (j k : ℕ) (P : M → Prop) (h : P (y ^ j * y ^ k)) :
    P (y ^ (j + k)) := by
  rw [pow_add]
  exact h

/-! ### R5. `pow_mul` · `y ^ (j * k) = (y ^ j) ^ k` · goal; right to left it merges two powers -/
example {M : Type} [Monoid M] (y : M) (j k : ℕ) (P : M → Prop) (h : P ((y ^ j) ^ k)) :
    P (y ^ (j * k)) := by
  rw [pow_mul]
  exact h

/-! ## Opening definitions and reordering products -/

def cube {M : Type} [Monoid M] (y : M) : M := y ^ 3
def twice {n : ℕ} (a : ZMod n) : ZMod n := a + a

/-! ### R6. `unfold d₁ d₂` · goal: the defined names → their bodies -/
example {M : Type} [Monoid M] {n : ℕ} (y : M) (a : ZMod n) (P : M → Prop)
    (h : P ((y ^ (a + a).val) ^ 3)) : P (cube (y ^ (twice a).val)) := by
  unfold cube twice
  exact h

/-! ### R7. `mul_comm a b` · `a * b = b * a` · goal: with both arguments given, only `a * b` moves -/
example {n : ℕ} (a b c d : ZMod n) (P : ZMod n → Prop) (h : P (c * d + b * a)) :
    P (c * d + a * b) := by
  rw [mul_comm a b]
  exact h

/-! ## Working inside hypotheses -/

/-! ### R8. `unfold d at h` · context: the defined name in `h` → its body -/
example {M : Type} [Monoid M] (y z : M) (h : cube y = z) : y ^ 3 = z := by
  unfold cube at h
  exact h

/-! ### R9. `sub_add_cancel` · `a - b + b = a`; `rw [← sub_add_cancel a b] at h` · context:
every `a` in `h` → `a - b + b` -/
example {A : Type} [AddGroup A] (a b : A) (P : A → Prop) (h : P a) : P (a - b + b) := by
  rw [← sub_add_cancel a b] at h
  exact h

/-! ### R10. `rw [h₂] at h₁` · context: rewrite one hypothesis with another -/
example {M : Type} (x y : M) (P : M → Prop) (h₂ : x = y) (h₁ : P x) : P y := by
  rw [h₂] at h₁
  exact h₁

/-! ## Cancelling and reordering in a commutative group -/

/-! ### R11. `apply mul_right_cancel (b := w)` · goal `u = t` → `u * w = t * w` -/
example {M : Type} [CommGroup M] (u t w : M) (h : u * w = t * w) : u = t := by
  apply mul_right_cancel (b := w)
  exact h

/-! ### R12. `mul_left_comm` · `a * (b * c) = b * (a * c)` · goal: swap the first two factors -/
example {M : Type} [CommGroup M] (a b c : M) (P : M → Prop) (h : P (b * (a * c))) :
    P (a * (b * c)) := by
  rw [mul_left_comm]
  exact h

/-! ## Inverses in the field `ZMod n` -/

/-! ### R13. `mul_inv_cancel₀` · `a ≠ 0 → a * a⁻¹ = 1` · goal; as a term, `mul_inv_cancel₀ ha`
proves `a * a⁻¹ = 1` itself (W3 uses it in a `have`) -/
example {n : ℕ} [Fact n.Prime] (a : ZMod n) (ha : a ≠ 0) (P : ZMod n → Prop) (h : P 1) :
    P (a * a⁻¹) := by
  rw [mul_inv_cancel₀ ha]
  exact h

/-! ### R14. `sub_ne_zero` · `a - b ≠ 0 ↔ a ≠ b`; `.mpr` turns `a ≠ b` into `a - b ≠ 0` · context -/
example {n : ℕ} (a b : ZMod n) (hab : a ≠ b) (P : Prop) (h : a - b ≠ 0 → P) : P := by
  have hne : a - b ≠ 0 := sub_ne_zero.mpr hab
  exact h hne

/-! ### R15. `ZMod.val_one` · `(1 : ZMod n).val = 1` when `1 < n` · goal
A prime `n` gives the needed `Fact (1 < n)` by itself. -/
example {n : ℕ} [Fact n.Prime] (P : ℕ → Prop) (h : P 1) : P (1 : ZMod n).val := by
  rw [ZMod.val_one]
  exact h

/-! ### R16. `pow_one` · `y ^ 1 = y` · goal -/
example {M : Type} [Monoid M] (y : M) (P : M → Prop) (h : P y) : P (y ^ 1) := by
  rw [pow_one]
  exact h

/-! ## Order of an element and injective exponents -/

/-! ### R17. `pow_card_eq_one` · `y ^ Fintype.card M = 1` · goal -/
example {M : Type} [Group M] [Fintype M] (y : M) (P : M → Prop) (h : P 1) :
    P (y ^ Fintype.card M) := by
  rw [pow_card_eq_one]
  exact h

/-! ### R18. `orderOf_eq_prime` · `y ^ p = 1 → y ≠ 1 → orderOf y = p` for a prime `p` · context -/
example {M : Type} [Monoid M] {p : ℕ} [Fact p.Prime] (y : M) (hp : y ^ p = 1) (hy : y ≠ 1)
    (P : Prop) (h : orderOf y = p → P) : P := by
  have ho : orderOf y = p := orderOf_eq_prime hp hy
  exact h ho

/-! ### R19. `pow_eq_pow_iff_modEq` · `y ^ j = y ^ k ↔ j ≡ k [MOD orderOf y]` · context with `at h` -/
example {M : Type} [Group M] (y : M) (j k : ℕ) (P : Prop) (h : y ^ j = y ^ k)
    (hP : j ≡ k [MOD orderOf y] → P) : P := by
  rw [pow_eq_pow_iff_modEq] at h
  exact hP h

/-! ### R20. `ZMod.natCast_zmod_val` · `((a.val : ℕ) : ZMod n) = a` · goal, right to left -/
example {n : ℕ} [NeZero n] (a : ZMod n) (P : ZMod n → Prop) (h : P (a.val : ZMod n)) : P a := by
  rw [← ZMod.natCast_zmod_val a]
  exact h

/-! ### R21. `ZMod.natCast_eq_natCast_iff` · `(j : ZMod n) = k ↔ j ≡ k [MOD n]` · closes the goal
with `.mpr` -/
example {n : ℕ} (j k : ℕ) (h : j ≡ k [MOD n]) : (j : ZMod n) = k := by
  exact (ZMod.natCast_eq_natCast_iff j k n).mpr h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. An exponent `a + 1` in `ZMod (Fintype.card M)`: R2, R1, R4, R15, R16
Here the modulus IS `Fintype.card M`, so R1 applies directly. -/
example {M : Type} [CommGroup M] [Fintype M] [Fact (Fintype.card M).Prime] (y : M)
    (a : ZMod (Fintype.card M)) : y ^ (a + 1).val = y ^ a.val * y := by
  rw [ZMod.val_add]
  rw [pow_mod_card]
  rw [pow_add]
  rw [ZMod.val_one]
  rw [pow_one]

/-! ### W2. Cancel a common factor that sits in different places: R11, `rw [h]`, R12 -/
example {M : Type} [CommGroup M] (u t v w : M) (h : u * (v * w) = v * (t * w)) : u = t := by
  apply mul_right_cancel (b := v * w)
  rw [h]
  rw [mul_left_comm]

/-! ### W3. A nonzero exponent times its inverse is the exponent `1`: R14 → R13, then R15, R16 -/
example {M : Type} [Monoid M] {n : ℕ} [Fact n.Prime] (y : M) (a b : ZMod n) (hab : a ≠ b) :
    y ^ ((a - b) * (a - b)⁻¹).val = y := by
  have hne : a - b ≠ 0 := sub_ne_zero.mpr hab
  have hd : (a - b) * (a - b)⁻¹ = 1 := mul_inv_cancel₀ hne
  rw [hd]
  rw [ZMod.val_one]
  rw [pow_one]

/-! ### W4. Equal powers of an element of order `n` give equal casts in `ZMod n`: R19, `rw [ho] at h`,
R21 -/
example {M : Type} [Group M] {n : ℕ} (y : M) (j k : ℕ) (ho : orderOf y = n)
    (h : y ^ j = y ^ k) : (j : ZMod n) = k := by
  rw [pow_eq_pow_iff_modEq] at h
  rw [ho] at h
  exact (ZMod.natCast_eq_natCast_iff j k n).mpr h

end H155Guide
