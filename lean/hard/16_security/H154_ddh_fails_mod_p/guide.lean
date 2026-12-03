/- Guide for H154 (DDH fails mod p).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (the numbers 3 and 7, an element
of order 6, an element with `x ^ 3 = 1`, a cube map on `ZMod q`).
Assumed: Lean basics (E001–E033), E150.
-/
import Mathlib

namespace H154Guide

/-! # Part R · Reference entries -/

/-! ## Facts about a prime `q` -/

/-! ### R1. `have h2 := (Fact.out : q.Prime).two_le` · context gains `h2 : 2 ≤ q`
`[Fact q.Prime]` is an instance with no name; `(Fact.out : q.Prime)` turns it into a proof of
`Nat.Prime q`, and `.two_le` is the lemma `Nat.Prime.two_le` applied to it. -/
example {q : ℕ} [Fact q.Prime] (G : Prop) (h : 2 ≤ q → G) : G := by
  have h2 := (Fact.out : q.Prime).two_le
  exact h h2

/-! ### R2. `obtain ⟨k, hk⟩ := (Fact.out : q.Prime).odd_of_ne_two hq` · context gains `k`, `hk`
`Nat.Prime.odd_of_ne_two : q.Prime → q ≠ 2 → Odd q`, and `Odd q` is `∃ m, q = 2 * m + 1`;
`obtain` takes the `∃` apart. -/
example {q : ℕ} [Fact q.Prime] (hq : q ≠ 2) (G : Prop) (h : ∀ k, q = 2 * k + 1 → G) : G := by
  obtain ⟨k, hk⟩ := (Fact.out : q.Prime).odd_of_ne_two hq
  exact h k hk

/-! ### R3. `omega` · closes a goal of linear arithmetic over `ℕ`/`ℤ`, using the hypotheses
It understands `+`, `-` (truncated at 0 on `ℕ`), `*` by a numeral, and `/` and `%` by a numeral. It
does not look inside `Odd q` or `q.Prime`: take those apart first (R1, R2). -/
example (q k : ℕ) (hk : q = 2 * k + 1) : q / 2 = k := by
  omega

/-! ## Proving `x ≠ 0` -/

/-! ### R4. `intro h0` on a `≠` goal · goal `x ≠ y` → `False`; context gains `h0 : x = y`
`x ≠ y` is `x = y → False`, so `intro` works on it. -/
example {α : Type} (x y : α) (h : x = y → False) : x ≠ y := by
  intro h0
  exact h h0

/-! ### R5. `have h1 := pow_orderOf_eq_one x` · context gains `h1 : x ^ orderOf x = 1`
`orderOf x` is the least `n > 0` with `x ^ n = 1` (and `0` when there is none). Placeholders:
`{M : Type} [Monoid M]` (`M` has `*` and `1`; `ZMod q` qualifies). -/
example {M : Type} [Monoid M] (x : M) (G : Prop) (h : x ^ orderOf x = 1 → G) : G := by
  have h1 := pow_orderOf_eq_one x
  exact h h1

/-! ### R6. `rw [h] at h1` · context: `h1` is rewritten; the goal is unchanged -/
example {α : Type} (a b : α) (h : a = b) (P : α → Prop) (h1 : P a) (G : Prop) (k : P b → G) :
    G := by
  rw [h] at h1
  exact k h1

/-! ### R7. `rw [zero_pow]` · `n ≠ 0 → 0 ^ n = 0` · rewritten, plus side goal `n ≠ 0` (second)
Works `at h1` too. Write `rw [zero_pow (by …)]` to close the side goal on the spot. -/
example {M₀ : Type} [MonoidWithZero M₀] (n : ℕ) (hn : n ≠ 0) (P : M₀ → Prop) (h : P 0) :
    P (0 ^ n) := by
  rw [zero_pow]
  exact h
  exact hn

/-! ### R8. `exact zero_ne_one h1` · closes the goal from `h1 : 0 = 1`
`zero_ne_one : 0 ≠ 1` holds in `ZMod q` for prime `q` (any type where `0` and `1` differ), and a
`≠` applied to an equation gives `False`. -/
example {q : ℕ} [Fact q.Prime] (h1 : (0 : ZMod q) = 1) : False := by
  exact zero_ne_one h1

/-! ## Squares mod a prime -/

/-! ### R9. `ZMod.euler_criterion q hx` · `IsSquare x ↔ x ^ (q / 2) = 1` for `x ≠ 0`
`IsSquare x` is `∃ r, x = r * r`. Euler's criterion: mod an odd prime `q`, a nonzero `x` is a square
exactly when `x ^ ((q - 1) / 2) = 1` (`q / 2` is `(q - 1) / 2` for odd `q`). -/
example {q : ℕ} [Fact q.Prime] (x : ZMod q) (hx : x ≠ 0) (P : Prop → Prop)
    (h : P (x ^ (q / 2) = 1)) : P (IsSquare x) := by
  rw [ZMod.euler_criterion q hx]
  exact h

/-! ### R10. `pow_ne_zero n hx` · a proof of `x ^ n ≠ 0` from `hx : x ≠ 0`
Use it as an argument, for example to R9: `ZMod.euler_criterion q (pow_ne_zero n hx)`. -/
example {q : ℕ} [Fact q.Prime] (x : ZMod q) (hx : x ≠ 0) (n : ℕ) (G : Prop)
    (h : x ^ n ≠ 0 → G) : G := by
  have hn := pow_ne_zero n hx
  exact h hn

/-! ## Powers and the order -/

/-! ### R11. `pow_mul` · `a ^ (m * n) = (a ^ m) ^ n`; `rw [← pow_mul]` merges a power of a power -/
example {M : Type} [Monoid M] (a : M) (m n : ℕ) (P : M → Prop) (h : P (a ^ (m * n))) :
    P ((a ^ m) ^ n) := by
  rw [← pow_mul]
  exact h

/-! ### R12. `orderOf_dvd_iff_pow_eq_one` · `orderOf x ∣ n ↔ x ^ n = 1`; used right to left -/
example {M : Type} [Monoid M] (x : M) (n : ℕ) (P : Prop → Prop) (h : P (orderOf x ∣ n)) :
    P (x ^ n = 1) := by
  rw [← orderOf_dvd_iff_pow_eq_one]
  exact h

/-! ## Divisibility and parity in `ℕ` -/

/-! ### R13. `Nat.mul_dvd_mul_iff_right hc` · `0 < c → (a * c ∣ b * c ↔ a ∣ b)`
The common factor `c` must be on the RIGHT of both products (`Nat.mul_dvd_mul_iff_left` is for
`c * a ∣ c * b`). -/
example (a b c : ℕ) (hc : 0 < c) (P : Prop → Prop) (h : P (a ∣ b)) : P (a * c ∣ b * c) := by
  rw [Nat.mul_dvd_mul_iff_right hc]
  exact h

/-! ### R14. `even_iff_two_dvd` · `Even n ↔ 2 ∣ n`
`Even n` is `∃ r, n = r + r`. After the rewrite, `rw` closes a goal `2 ∣ n ↔ 2 ∣ n` by itself. -/
example (n : ℕ) (P : Prop → Prop) (h : P (2 ∣ n)) : P (Even n) := by
  rw [even_iff_two_dvd]
  exact h

/-! ### R15. `Nat.even_mul` · `Even (m * n) ↔ Even m ∨ Even n` -/
example (m n : ℕ) (P : Prop → Prop) (h : P (Even m ∨ Even n)) : P (Even (m * n)) := by
  rw [Nat.even_mul]
  exact h

/-! ### R16. `Nat.even_add_one` · `Even (n + 1) ↔ ¬Even n` -/
example (n : ℕ) (P : Prop → Prop) (h : P (¬Even n)) : P (Even (n + 1)) := by
  rw [Nat.even_add_one]
  exact h

/-! ### R17. `exact not_iff_self` · closes `¬(¬A ↔ A)`: no statement is equivalent to its negation -/
example (A : Prop) : ¬(¬A ↔ A) := by
  exact not_iff_self

/-! ## Definitions and rewriting with a theorem -/

/-! ### R18. `unfold d₁ d₂` · goal: each name → its body (E150) -/
def cube {q : ℕ} (y : ZMod q) : ZMod q := y ^ 3
example {q : ℕ} (y : ZMod q) (P : ZMod q → Prop) (h : P (y ^ 3)) : P (cube y) := by
  unfold cube
  exact h

/-! ### R19. `rw [hf]` with `hf : ∀ n, F n ↔ G n` · only the first match is rewritten
The first match fixes `n`; a second `rw [hf]` rewrites the next one (E150 R4). An earlier theorem
fed its fixed arguments works the same way: `rw [my_thm h₁ h₂]`. -/
example (F G : ℕ → Prop) (hf : ∀ n, F n ↔ G n) (a b : ℕ) (P : Prop → Prop → Prop)
    (h : P (G a) (G b)) : P (F a) (F b) := by
  rw [hf]
  rw [hf]
  exact h

/-! ### R20. `rw [mul_comm]` · `a * b = b * a` · goal: the first product found → its swap (E150) -/
example (m n : ℕ) (P : ℕ → Prop) (h : P (n * m)) : P (m * n) := by
  rw [mul_comm]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Euler's criterion on numbers: 3 is not a square mod 7 (R9, then `decide`)
`(by decide)` proves `(3 : ZMod 7) ≠ 0`; afterwards the goal is `¬3 ^ (7 / 2) = 1`, which `decide`
computes (`3 ^ 3 = 27 = 6` mod 7). With a variable instead of `3`, `decide` fails. -/
instance fact_prime_seven : Fact (Nat.Prime 7) := ⟨by norm_num⟩
example : ¬IsSquare (3 : ZMod 7) := by
  rw [ZMod.euler_criterion 7 (by decide)]
  decide

/-! ### W2. A power of a power is `1` exactly when the order divides the product: R11, R12 -/
example {M : Type} [Monoid M] (x : M) (hx : orderOf x = 6) (m n : ℕ) :
    (x ^ m) ^ n = 1 ↔ 6 ∣ m * n := by
  rw [← pow_mul]
  rw [← orderOf_dvd_iff_pow_eq_one]
  rw [hx]

/-! ### W3. Take an odd prime apart, then let `omega` do the arithmetic: R2, R3 -/
example {q : ℕ} [Fact q.Prime] (hq : q ≠ 2) : q - 1 = 2 * (q / 2) := by
  obtain ⟨k, hk⟩ := (Fact.out : q.Prime).odd_of_ne_two hq
  omega

/-! ### W4. An element with `x ^ 3 = 1` is not `0`: R4, R6, R7, R8 -/
example {q : ℕ} [Fact q.Prime] (x : ZMod q) (hx : x ^ 3 = 1) : x ≠ 0 := by
  intro h0
  rw [h0, zero_pow (by norm_num)] at hx
  exact zero_ne_one hx

/-! ### W5. Unfold, merge, swap (E150's W1, on `cube`): R18, R11, R20 -/
example {q : ℕ} (y : ZMod q) (n : ℕ) : cube (y ^ n) = y ^ (3 * n) := by
  unfold cube
  rw [← pow_mul]
  rw [mul_comm]

end H154Guide
