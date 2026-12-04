/- Guide for M339 (Bank conflicts: odd strides and the +1 padding trick).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (squares mod 5, a cancellation
mod 9, `Nat.Coprime 8 n`, indices in `Fin 8`, a doubling function).
Assumed: Lean basics (E001–E033) and E176 (`Nat` `/` and `%`, `Nat.add_mul_mod_self_left`).
-/
import Mathlib

namespace M339Guide

/-! # Part R · Reference entries -/

/-! ## Two directions, and proof by contradiction -/

/-! ### R1. `constructor` on `A ↔ B` · goal → two goals, `A → B` (case `mp`) and `B → A` (case `mpr`) -/
example (A B : Prop) (hab : A → B) (hba : B → A) : A ↔ B := by
  constructor
  exacts [hab, hba]

/-! ### R2. `by_contra h` · goal `G` → goal `False`, context gains `h : ¬G` -/
example (G : Prop) (k : ¬G → False) : G := by
  by_contra h
  exact k h

/-! ## Unfolding and arithmetic -/

/-! ### R3. `simp only [d]` · goal: a defined name `d x` → its body -/
def sq (x : ℕ) : ℕ := x * x
example (x : ℕ) (P : ℕ → Prop) (h : P (x * x)) : P (sq x) := by
  simp only [sq]
  exact h

/-! ### R4. `omega` · closes linear arithmetic over `ℕ`/`ℤ`, with `%` and `/` by numerals
A product counts as linear only when one factor is a numeral (`n * 4`); `n * k` with two variables
is out of reach. Hypotheses in the context are used. -/
example (m n : ℕ) (h : n % 2 = 0) : (m + n * 4) % 8 = m % 8 := by
  omega

/-! ## Injective functions -/

/-! ### R5. Apply `hf : Function.Injective f` to `hxy : f x = f y` · context gains `x = y` -/
example {α β : Type} (f : α → β) (hf : Function.Injective f) (x y : α) (hxy : f x = f y)
    (P : Prop) (k : x = y → P) : P := by
  have e := hf hxy
  exact k e

/-! ### R6. `absurd h hn` · closes ANY goal from `h : A` and `hn : ¬A`
Here `hn` is `(by decide)`: `decide` proves `¬(1 = 5)` in `Fin 8`, a closed statement. -/
example (G : Prop) (e : (1 : Fin 8) = 5) : G := by
  exact absurd e (by decide)

/-! ### R7. `intro a b hab` on `Function.Injective f` · goal `Injective f` → `a = b`, context gains
`a b` and `hab : f a = f b`
`intro` also sees through a definition whose body is `Function.Injective …`. With `f` a `fun`,
`hab` is printed un-reduced, `(fun n => …) a = (fun n => …) b`. -/
def OneToOne (f : ℕ → ℕ) : Prop := Function.Injective fun n => f n + 1
example (f : ℕ → ℕ) (hf : ∀ a b, f a = f b → a = b) : OneToOne f := by
  intro a b hab
  exact hf a b (by simpa using hab)

/-! ### R8. `simp only [d] at h` · context: `h` with `d` unfolded (and any `(fun n => …) a` reduced) -/
example (a b : ℕ) (hab : (fun n => sq n) a = (fun n => sq n) b) (P : Prop) (k : a * a = b * b → P) :
    P := by
  simp only [sq] at hab
  exact k hab

/-! ## Congruences: `a ≡ b [MOD n]` -/

/-! ### R9. `Nat.ModEq` · `a ≡ b [MOD n]` IS `a % n = b % n` (by definition), so a proof of one is a
proof of the other: `have h' : a ≡ b [MOD n] := h` · context gains `h'` -/
example (n a b : ℕ) (h : a % n = b % n) (P : Prop) (k : a ≡ b [MOD n] → P) : P := by
  have h' : a ≡ b [MOD n] := h
  exact k h'

/-! ### R10. `Nat.ModEq.add_left_cancel' c` · `c + a ≡ c + b [MOD n] → a ≡ b [MOD n]` -/
example (n a b c : ℕ) (h : c + a ≡ c + b [MOD n]) (P : Prop) (k : a ≡ b [MOD n] → P) : P := by
  have h' := Nat.ModEq.add_left_cancel' c h
  exact k h'

/-! ### R11. `Nat.odd_iff` · `Odd n ↔ n % 2 = 1`; `.mpr` goes from the remainder to `Odd n` -/
example (n : ℕ) (hn : n % 2 = 1) (P : Prop) (k : Odd n → P) : P := by
  have h := Nat.odd_iff.mpr hn
  exact k h

/-! ### R12. `Nat.coprime_two_left` · `Nat.Coprime 2 n ↔ Odd n` -/
example (n : ℕ) (hn : Odd n) (P : Prop) (k : Nat.Coprime 2 n → P) : P := by
  have h := Nat.coprime_two_left.mpr hn
  exact k h

/-! ### R13. `Nat.Coprime.pow_left k` · `Nat.Coprime m n → Nat.Coprime (m ^ k) n`
In a `have` with a stated type, `m ^ k` may be written as its value (`2 ^ 3` as `8`, W3). -/
example (m n k : ℕ) (hm : Nat.Coprime m n) (P : Prop) (c : Nat.Coprime (m ^ k) n → P) : P := by
  have h := Nat.Coprime.pow_left k hm
  exact c h

/-! ### R14. `Nat.ModEq.cancel_left_of_coprime` · `m.gcd c = 1 → c * a ≡ c * b [MOD m] → a ≡ b [MOD m]`
`Nat.Coprime m c` is by definition `m.gcd c = 1`, so a coprimality fact fits the first argument. -/
example (m a b c : ℕ) (hc : Nat.Coprime m c) (h : c * a ≡ c * b [MOD m]) (P : Prop)
    (k : a ≡ b [MOD m] → P) : P := by
  have h' := Nat.ModEq.cancel_left_of_coprime hc h
  exact k h'

/-! ## From a congruence to equal indices -/

/-! ### R15. `Nat.ModEq.eq_of_lt_of_lt` · `a ≡ b [MOD m] → a < m → b < m → a = b`
For `i : Fin m`, `i.isLt : ↑i < m` supplies the bounds. -/
example (m : ℕ) (i j : Fin m) (h : (i : ℕ) ≡ j [MOD m]) (P : Prop) (k : (i : ℕ) = j → P) : P := by
  have e := Nat.ModEq.eq_of_lt_of_lt h i.isLt j.isLt
  exact k e

/-! ### R16. `apply Fin.ext` · goal `i = j` (in `Fin n`) → `↑i = ↑j` (in `ℕ`) -/
example (n : ℕ) (i j : Fin n) (h : (i : ℕ) = j) : i = j := by
  apply Fin.ext
  exact h

/-! ## Using an `↔` theorem, and dropping a multiple -/

/-! ### R17. `h.2 hb` (that is, `h.mpr hb`) · from `h : A ↔ B` and `hb : B`, a proof of `A`
`h.1` (`h.mp`) goes the other way. `exact` compares types up to unfolding definitions (W5). -/
example (A B : Prop) (h : A ↔ B) (hb : B) : A := by
  exact h.2 hb

/-! ### R18. `Nat.add_mul_mod_self_left` · `(x + y * z) % y = x % y` -/
example (x y z : ℕ) (P : ℕ → Prop) (h : P (x % y)) : P ((x + y * z) % y) := by
  rw [Nat.add_mul_mod_self_left]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Not injective: name two inputs with the same value (R5, R6)
Squares mod 5: `1 * 1 % 5 = 1 = 4 * 4 % 5`. -/
example : ¬Function.Injective fun x : Fin 5 => x.val * x.val % 5 := by
  intro hf
  have hcol : (fun x : Fin 5 => x.val * x.val % 5) 1 = (fun x : Fin 5 => x.val * x.val % 5) 4 := by
    decide
  exact absurd (hf hcol) (by decide)

/-! ### W2. Cancel the offset, then an invertible factor, mod 9 (R9, R10, R14) -/
example (c a b : ℕ) (h : (c + 2 * a) % 9 = (c + 2 * b) % 9) : a ≡ b [MOD 9] := by
  have h1 : 2 * a ≡ 2 * b [MOD 9] := Nat.ModEq.add_left_cancel' c h
  exact Nat.ModEq.cancel_left_of_coprime (by norm_num) h1

/-! ### W3. Odd means coprime to a power of two (R11 → R12 → R13) -/
example (n : ℕ) (hn : n % 2 = 1) : Nat.Coprime 8 n := by
  have h1 : Odd n := Nat.odd_iff.mpr hn
  have h2 : Nat.Coprime 2 n := Nat.coprime_two_left.mpr h1
  exact Nat.Coprime.pow_left 3 h2

/-! ### W4. Two indices of `Fin 8` that are congruent mod 8 are equal (R16, R15) -/
example (i j : Fin 8) (h : (i : ℕ) ≡ j [MOD 8]) : i = j := by
  apply Fin.ext
  exact Nat.ModEq.eq_of_lt_of_lt h i.isLt j.isLt

/-! ### W5. `exact` an `↔` theorem at a function that unfolds to the same thing (R17)
`fun n => evenSlot n (2 * k)` and `shifted (2 * k)` both unfold to `fun n => 2 * k + 2 * n`. -/
def EvenAt (f : ℕ → ℕ) : Prop := ∀ n, f n % 2 = 0
def shifted (k n : ℕ) : ℕ := k + 2 * n
def evenSlot (n k : ℕ) : ℕ := k + 2 * n
theorem evenAt_shifted_iff (k : ℕ) : EvenAt (shifted k) ↔ k % 2 = 0 := by
  constructor
  · intro h
    have h0 := h 0
    simp only [shifted] at h0
    omega
  · intro hk n
    simp only [shifted]
    omega
example (k : ℕ) : EvenAt (fun n => evenSlot n (2 * k)) := by
  exact (evenAt_shifted_iff (2 * k)).2 (by omega)

end M339Guide
