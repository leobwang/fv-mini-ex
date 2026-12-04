/- Guide for M340 (XOR-swizzled shared memory: conflict-free rows and columns).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a `__shfl_xor` lane exchange, two
butterfly stages, a global thread id, pairs swapped).
Assumed: Lean basics (E001–E033) and E176 (a global thread id `t + bd * b` decodes by `/` and `%`).
-/
import Mathlib

namespace M340Guide

/-! # Part R · Reference entries -/

/-! ## Remainders: which bank a word is in -/

/-! ### R1. `rw [d]` · goal: a defined name applied to all its arguments → its body -/
def d (n a : ℕ) : ℕ := a % 2 ^ n
example (n a : ℕ) (P : ℕ → Prop) (h : P (a % 2 ^ n)) : P (d n a) := by
  rw [d]
  exact h

/-! ### R2. `Nat.add_mul_mod_self_left` · `(x + y * z) % y = x % y` · goal: drop a multiple of the modulus -/
example (x y z : ℕ) (P : ℕ → Prop) (h : P (x % y)) : P ((x + y * z) % y) := by
  rw [Nat.add_mul_mod_self_left]
  exact h

/-! ### R3. `Nat.mod_eq_of_lt` · `a < b → a % b = a` · goal: a remainder that changes nothing
Give the bound as an argument, `rw [Nat.mod_eq_of_lt hab]`, or a side goal `a < b` is added. -/
example (a b : ℕ) (hab : a < b) (P : ℕ → Prop) (h : P a) : P (a % b) := by
  rw [Nat.mod_eq_of_lt hab]
  exact h

/-! ### R4. `Nat.xor_lt_two_pow` · `x < 2 ^ n → y < 2 ^ n → x ^^^ y < 2 ^ n` · context gains the bound
XOR of two n-bit numbers is an n-bit number. -/
example (n x y : ℕ) (hx : x < 2 ^ n) (hy : y < 2 ^ n) (P : Prop) (h : x ^^^ y < 2 ^ n → P) : P := by
  have hxy := Nat.xor_lt_two_pow hx hy
  exact h hxy

/-! ### R5. `Fin.isLt` · `i.isLt : ↑i < n` for `i : Fin n` · context gains the bound
`↑i` is the natural number behind `i`. -/
example (n : ℕ) (i : Fin n) (P : Prop) (h : (i : ℕ) < n → P) : P := by
  have hi := i.isLt
  exact h hi

/-! ## Injectivity: distinct lanes, distinct banks -/

/-! ### R6. `intro a b h` · goal `Function.Injective f` → context gains `a b`, `h : f a = f b`; goal `a = b`
When `f` is a `fun`, `h` shows it applied, `(fun l => …) a`, not yet reduced. -/
example (n : ℕ) (g : Fin n → ℕ) (hg : ∀ a b, g a + 1 = g b + 1 → a = b) :
    Function.Injective (fun l : Fin n => g l + 1) := by
  intro a b h
  exact hg a b h

/-! ### R7. `simp only [e] at h` · context: rewrite `h` with `e`, everywhere, also inside `(fun l => …) a`
`simp only` first reduces `(fun l => body) a` to `body` with `a` for `l`; `rw [e] at h` cannot look
inside the `fun` and fails. `simp only at h` with no lemmas does only that reduction. -/
example (n : ℕ) (g g' : Fin n → ℕ) (e : ∀ l, g l = g' l) (a b : Fin n) (P : Prop)
    (h : (fun l => g l) a = (fun l => g l) b) (k : g' a = g' b → P) : P := by
  simp only [e] at h
  exact k h

/-! ### R8. `Nat.xor_right_injective` · `x ^^^ a = x ^^^ b → a = b` · cancel the LEFT operand -/
example (x a b : ℕ) (h : x ^^^ a = x ^^^ b) (P : Prop) (k : a = b → P) : P := by
  have hab := Nat.xor_right_injective h
  exact k hab

/-! ### R9. `Nat.xor_left_injective` · `a ^^^ x = b ^^^ x → a = b` · cancel the RIGHT operand -/
example (x a b : ℕ) (h : a ^^^ x = b ^^^ x) (P : Prop) (k : a = b → P) : P := by
  have hab := Nat.xor_left_injective h
  exact k hab

/-! ### R10. `Fin.ext` · `↑a = ↑b → a = b` · goal: equal `Fin` elements → equal values -/
example (n : ℕ) (a b : Fin n) (h : (a : ℕ) = b) : a = b := by
  apply Fin.ext
  exact h

/-! ## Quotients and pairs: which row a word is in -/

/-! ### R11. `rintro ⟨r, c⟩ ⟨r', c'⟩ h` · goal `Function.Injective f` on pairs → both pairs taken apart
Like `intro a b h` (R6), but each pair is split into its components at once. -/
example (n : ℕ) (f : Fin n × Fin n → ℕ) (hf : ∀ r c r' c', f (r, c) = f (r', c') → (r, c) = (r', c')) :
    Function.Injective f := by
  rintro ⟨r, c⟩ ⟨r', c'⟩ h
  exact hf r c r' c' h

/-! ### R12. `have hd := congrArg F h` · `h : a = b` → context gains `hd : F a = F b`
Apply the same function to both sides of an equation: `(· / 2 ^ n)` reads the row, `(· % 2 ^ n)` or a
named function the bank. `have` already reduces the outer `fun`: `hd` reads `a / m = b / m`. -/
example (a b m : ℕ) (h : a = b) (P : Prop) (k : a / m = b / m → P) : P := by
  have hd := congrArg (· / m) h
  exact k hd

/-! ### R13. `Nat.add_mul_div_left` · `0 < y → (x + y * z) / y = x / y + z` · goal: split off the multiple
The positivity argument comes third: `Nat.add_mul_div_left x z hy`, or `_ _ hy` to let Lean find `x z`. -/
example (x y z : ℕ) (hy : 0 < y) (P : ℕ → Prop) (h : P (x / y + z)) : P ((x + y * z) / y) := by
  rw [Nat.add_mul_div_left _ _ hy]
  exact h

/-! ### R14. `Nat.div_eq_of_lt` · `a < b → a / b = 0` · goal: the quotient of a small number vanishes -/
example (a b : ℕ) (hab : a < b) (P : ℕ → Prop) (h : P 0) : P (a / b) := by
  rw [Nat.div_eq_of_lt hab]
  exact h

/-! ### R15. `Nat.two_pow_pos` · `Nat.two_pow_pos n : 0 < 2 ^ n` · context gains the bound -/
example (n : ℕ) (P : Prop) (h : 0 < 2 ^ n → P) : P := by
  have hpos := Nat.two_pow_pos n
  exact h hpos

/-! ### R16. `Prod.ext` · `p.1 = q.1 → p.2 = q.2 → p = q` · goal: equal pairs → two goals -/
example {α β : Type} (a a' : α) (b b' : β) (h1 : a = a') (h2 : b = b') : (a, b) = (a', b') := by
  apply Prod.ext
  · exact h1
  · exact h2

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. `__shfl_xor_sync(mask, v, m)`: lane `l` reads lane `l ^ m`, so no two lanes read the same one.
R6, R7 (here only the `fun` reduction), R9, R10. -/
example (n m : ℕ) : Function.Injective (fun l : Fin (2 ^ n) => (l : ℕ) ^^^ m) := by
  intro a b h
  simp only at h
  exact Fin.ext (Nat.xor_left_injective h)

/-! ### W2. Two `__shfl_xor` butterfly stages: lane `l` ends at partner `l ^ m₁ ^ m₂`, still a lane id,
so `% 2 ^ n` leaves it alone. R3, with the bound built by R4 twice (inner XOR first) from R5. -/
example (n : ℕ) (l m₁ m₂ : Fin (2 ^ n)) : ((l : ℕ) ^^^ m₁ ^^^ m₂) % 2 ^ n = l ^^^ m₁ ^^^ m₂ := by
  rw [Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow l.isLt m₁.isLt) m₂.isLt)]

/-! ### W3. A global thread id `t + 2 ^ n * b` (E176) divided by the block size is the block `b`:
R13 with R15, R14 with R5, then `Nat.zero_add`. -/
example (n b : ℕ) (t : Fin (2 ^ n)) : ((t : ℕ) + 2 ^ n * b) / 2 ^ n = b := by
  rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos n)]
  rw [Nat.div_eq_of_lt t.isLt]
  rw [Nat.zero_add]

/-! ### W4. Swapping the two halves of a pair is injective: R11, R12 once per component, R7 (only the
`fun` reduction), then R16 in term form, `Prod.ext h2 h1`. -/
example (n : ℕ) : Function.Injective (fun p : Fin n × Fin n => (p.2, p.1)) := by
  rintro ⟨r, c⟩ ⟨r', c'⟩ h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only at h1 h2
  exact Prod.ext h2 h1

end M340Guide
