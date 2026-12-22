/- Guide for H126 (Sequential shift-add multiplier).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis called `h`, `h0` or `h1` in an entry is often only there to finish the example; it shows what the
goal became.
Part W: worked combinations on objects that are NOT the exercise's (doubling a word, a square, two tanks).
Assumed: Lean basics.
-/
import Mathlib.Data.BitVec
import Mathlib.Tactic.Ring

namespace H126Guide

/-! ## Toy hardware for the entries
Two water tanks with word-sized levels. One tick moves one cup from `top` to `bot`. -/
structure Tank (w : Nat) where
  cup : BitVec w
  top : BitVec w
  bot : BitVec w

/-- One tick. All three registers get their new value from the old state `t`. -/
def pour {w : Nat} (t : Tank w) : Tank w :=
  { cup := t.cup, top := t.top - t.cup, bot := t.bot + t.cup }

/-- `n` ticks: tick first, then do the other `n`. -/
def pours {w : Nat} : Nat → Tank w → Tank w
  | 0, t => t
  | n + 1, t => pours n (pour t)

/-! # Part R · Reference entries -/

/-! ## From words to numbers -/

/-! ### R1. `have hd := Nat.div_add_mod n 2` · context gains `n` = twice its half, plus the remainder -/
example (n : ℕ) (P : ℕ → Prop) (h : P (2 * (n / 2) + n % 2)) : P n := by
  have hd := Nat.div_add_mod n 2
  rw [hd] at h
  exact h

/-! ### R2. `BitVec.getLsbD`, `Nat.testBit_zero` · goal: bit 0 of a word → a statement about its remainder -/
example {w : ℕ} (x : BitVec w) (P : Bool → Prop) (h : P (decide (x.toNat % 2 = 1))) :
    P (x.getLsbD 0) := by
  rw [BitVec.getLsbD]
  rw [Nat.testBit_zero]
  exact h

/-! ### R3. `apply BitVec.eq_of_toNat_eq` · goal: two words are equal → their numbers are equal -/
example {w : ℕ} (x y : BitVec w) (h : x.toNat = y.toNat) : x = y := by
  apply BitVec.eq_of_toNat_eq
  exact h

/-! ### R4. `BitVec.toNat_mul` · goal: the number of a product → product of the numbers, mod `2 ^ w` -/
example {w : ℕ} (x y : BitVec w) (P : ℕ → Prop) (h : P (x.toNat * y.toNat % 2 ^ w)) :
    P (x * y).toNat := by
  rw [BitVec.toNat_mul]
  exact h

/-! ### R5. `BitVec.toNat_add` · goal: the number of a sum → sum of the numbers, mod `2 ^ w` -/
example {w : ℕ} (x y : BitVec w) (P : ℕ → Prop) (h : P ((x.toNat + y.toNat) % 2 ^ w)) :
    P (x + y).toNat := by
  rw [BitVec.toNat_add]
  exact h

/-! ### R6. `BitVec.toNat_shiftLeft`, `Nat.shiftLeft_eq` · goal: left shift → times a power of 2, mod `2 ^ w` -/
example {w : ℕ} (x : BitVec w) (k : ℕ) (P : ℕ → Prop) (h : P (x.toNat * 2 ^ k % 2 ^ w)) :
    P (x <<< k).toNat := by
  rw [BitVec.toNat_shiftLeft]
  rw [Nat.shiftLeft_eq]
  exact h

/-! ### R7. `BitVec.toNat_ushiftRight`, `Nat.shiftRight_eq_div_pow` · goal: right shift → division -/
example {w : ℕ} (x : BitVec w) (k : ℕ) (P : ℕ → Prop) (h : P (x.toNat / 2 ^ k)) :
    P (x >>> k).toNat := by
  rw [BitVec.toNat_ushiftRight]
  rw [Nat.shiftRight_eq_div_pow]
  exact h

/-! ### R8. `pow_one` · goal: `a ^ 1` → `a` (every copy) -/
example (a : ℕ) (P : ℕ → Prop) (h : P a) : P (a ^ 1) := by
  rw [pow_one]
  exact h

/-! ## Removing an inner `%` -/

/-! ### R9. `Nat.mod_mul_mod` · goal: drop a `% n` inside a product that is itself taken `% n` -/
example (a b n : ℕ) (P : ℕ → Prop) (h : P (a * b % n)) : P (a % n * b % n) := by
  rw [Nat.mod_mul_mod]
  exact h

/-! ### R10. `Nat.mod_add_mod` · goal: drop a `% n` inside a sum that is itself taken `% n` -/
example (a b n : ℕ) (P : ℕ → Prop) (h : P ((a + b) % n)) : P ((a % n + b) % n) := by
  rw [Nat.mod_add_mod]
  exact h

/-! ## Even or odd -/

/-! ### R11. `cases Nat.mod_two_eq_zero_or_one n with` · goal → two goals; context gains the remainder
In the exercise, write the tactics of each case directly after its `=>`, in place of `?_` (see W2). -/
example (n : ℕ) (G : Prop) (h0 : n % 2 = 0 → G) (h1 : n % 2 = 1 → G) : G := by
  cases Nat.mod_two_eq_zero_or_one n with | inl h => ?_ | inr h => ?_
  · exact h0 h
  · exact h1 h

/-! ### R12. `rw [h] at hd ⊢` · rewrites in the hypothesis `hd` AND in the goal -/
example (n : ℕ) (P Q : ℕ → Prop) (h : n % 2 = 1) (hd : P (n % 2)) (h1 : P 1 → Q 1) : Q (n % 2) := by
  rw [h] at hd ⊢
  exact h1 hd

/-! ### R13. `if_pos (by decide)`, `if_neg (by decide)` · goal: an `if` with a known condition → its branch -/
example {α : Type} (a b : α) (P : α → Prop) (h1 : P a) (h0 : P b) :
    P (if decide (1 = 1) = true then a else b) ∧ P (if decide (0 = 1) = true then a else b) := by
  rw [if_pos (by decide)]
  rw [if_neg (by decide)]
  exact ⟨h1, h0⟩

/-! ### R14. `BitVec.ofNat_eq_ofNat`, `BitVec.toNat_zero` · goal: the number of the zero word → `0`
A word written `0` and a word written `0#w` are the same, but `rw` tells them apart. -/
example {w : ℕ} (P : ℕ → Prop) (h : P 0) : P (0 : BitVec w).toNat := by
  rw [BitVec.ofNat_eq_ofNat]
  rw [BitVec.toNat_zero]
  exact h

/-! ### R15. `generalize n / 2 = q at hd ⊢` · context gains `q`; `n / 2` → `q` in `hd` and in the goal -/
example (n : ℕ) (P : ℕ → ℕ → Prop) (hd : 2 * (n / 2) + 1 = n) (h : ∀ q, P (2 * q + 1) q) : P n (n / 2) := by
  generalize n / 2 = q at hd ⊢
  rw [← hd]
  exact h q

/-! ### R16. `congr 1` · goal: `a % n = b % n` → `a = b` -/
example (a b n : ℕ) (Q : Prop) (hQ : Q) (h : Q → a = b) : a % n = b % n := by
  congr 1
  exact h hQ

/-! ### R17. `ring` · closes an identity of `+` and `*`, on `ℕ` and on `BitVec w`
It treats `x <<< 1`, `x >>> 1`, `x % n` as unknowns. If that is not enough, it falls back to `ring_nf`, which also
tidies up inside them, and prints `Try this: ring_nf`. -/
example {w : ℕ} (x y z : BitVec w) : x + y + z <<< 1 = x + (z <<< 1 + y) := by ring

/-! ## One clock cycle -/

/-! ### R18. `rw [e x y]` · goal: rewrite with one chosen instance of an equation `e : ∀ a b, …` -/
example {w : ℕ} (f g : BitVec w → BitVec w → BitVec w) (e : ∀ a b, f a b = g a b) (x y z : BitVec w)
    (P : BitVec w → BitVec w → Prop) (h : P (f z z) (g x y)) : P (f z z) (f x y) := by
  rw [e x y]
  exact h

/-! ### R19. `rw [f]`, then `dsimp only` · goal: a step function → its record → the field you ask for -/
example {w : ℕ} (t : Tank w) (P : BitVec w → Prop) (h : P (t.top - t.cup)) : P (pour t).top := by
  rw [pour]
  dsimp only
  exact h

/-! ### R20. `split` · goal with an `if` → two goals; the context gains the condition, or its negation -/
example {α : Type} (c : Bool) (a b : α) (P : α → Prop) (h1 : P a) (h0 : P b) :
    P (if c = true then a else b) := by
  split
  · exact h1
  · exact h0

/-! ## Many clock cycles -/

/-! ### R21. `induction k generalizing s with` · goal → two goals; `ih` holds for EVERY state
In the exercise, write the tactics of each case directly after its `=>`, in place of `?_` (see W3). -/
example {S : Type} (Q : ℕ → S → Prop) (h0 : ∀ s, Q 0 s) (h1 : ∀ k, (∀ s, Q k s) → ∀ s, Q (k + 1) s)
    (k : ℕ) (s : S) : Q k s := by
  induction k generalizing s with | zero => ?_ | succ k ih => ?_
  · exact h0 s
  · exact h1 k ih s

/-! ### R22. `rw [f]` for a recursive `f` · goal: `f (k + 1) s` → one turn of the recursion -/
example {w : ℕ} (k : ℕ) (t : Tank w) (P : Tank w → Prop) (h : P (pours k (pour t))) :
    P (pours (k + 1) t) := by
  rw [pours]
  exact h

/-! ### R23. `BitVec.ushiftRight_zero` · goal: a shift by 0 does nothing -/
example {w : ℕ} (x : BitVec w) (P : BitVec w → Prop) (h : P x) : P (x >>> 0) := by
  rw [BitVec.ushiftRight_zero]
  exact h

/-! ### R24. `← BitVec.shiftRight_add` · goal: two shifts → one shift by the sum -/
example {w : ℕ} (x : BitVec w) (m n : ℕ) (P : BitVec w → Prop) (h : P (x >>> (m + n))) :
    P (x >>> m >>> n) := by
  rw [← BitVec.shiftRight_add]
  exact h

/-! ## From the invariant to the result -/

/-! ### R25. `have h := e s hs` · context gains a theorem at the state `s`; `hs` proves its hypothesis -/
example {S : Type} (Q R : S → Prop) (e : ∀ s, Q s → R s) (s : S) (hs : Q s) (G : Prop) (g : R s → G) :
    G := by
  have h := e s hs
  exact g h

/-! ### R26. `BitVec.ushiftRight_eq_zero` · hypothesis: a shift by at least the width → `0#w` -/
example {w : ℕ} (x : BitVec w) (n : ℕ) (hn : w ≤ n) (P : BitVec w → Prop) (G : Prop) (g : P 0#w → G)
    (h : P (x >>> n)) : G := by
  rw [BitVec.ushiftRight_eq_zero hn] at h
  exact g h

/-! ### R27. `BitVec.mul_zero`, `BitVec.add_zero` · hypothesis: remove a zero product and a zero term -/
example {w : ℕ} (x y : BitVec w) (P : BitVec w → Prop) (G : Prop) (g : P x → G) (h : P (x + y * 0#w)) :
    G := by
  rw [BitVec.mul_zero] at h
  rw [BitVec.add_zero] at h
  exact g h

/-! ### R28. `BitVec.zero_add` · goal: `0#w + x` → `x`. As a term, `BitVec.zero_add x` proves `0#w + x = x` -/
example {w : ℕ} (x : BitVec w) (P : BitVec w → Prop) (h : P x) : P (0#w + x) := by
  rw [BitVec.zero_add]
  exact h

/-! ### R29. `Nat.div_eq_of_lt` · goal: a number divided by a larger one → `0` -/
example (n m : ℕ) (hn : n < m) (P : ℕ → Prop) (h : P 0) : P (n / m) := by
  rw [Nat.div_eq_of_lt hn]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. An equation between words, proved on numbers: R3, R5, R6, R8, R16, R17 -/
example {w : ℕ} (x : BitVec w) : x + x = x <<< 1 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, pow_one]
  congr 1
  ring

/-! ### W2. Even or odd, with a nonlinear goal: R1, R11, R12, R13, R15, R17 -/
example (n : ℕ) :
    n * n = 4 * (n / 2) * (n / 2) + (if decide (n % 2 = 1) = true then 4 * (n / 2) + 1 else 0) := by
  have hd := Nat.div_add_mod n 2
  cases Nat.mod_two_eq_zero_or_one n with
  | inl h =>
    rw [h] at hd ⊢
    rw [if_neg (by decide)]
    generalize n / 2 = q at hd ⊢
    rw [← hd]
    ring
  | inr h =>
    rw [h] at hd ⊢
    rw [if_pos (by decide)]
    generalize n / 2 = q at hd ⊢
    rw [← hd]
    ring

/-! ### W3. An invariant: one tick keeps the total water (R19, R17), so `n` ticks do (R21, R22) -/
theorem pour_total {w : ℕ} (c : BitVec w) (t : Tank w) (h : t.top + t.bot = c) :
    (pour t).top + (pour t).bot = c := by
  rw [← h, pour]
  dsimp only
  ring

theorem pours_total {w : ℕ} (c : BitVec w) (n : ℕ) (t : Tank w) (h : t.top + t.bot = c) :
    (pours n t).top + (pours n t).bot = c := by
  induction n generalizing t with
  | zero => exact h
  | succ n ih =>
    rw [pours]
    exact ih (pour t) (pour_total c t h)

/-! ### W4. The invariant at a start state (R25, R28), then a fact about the final state (R27)
Start with an empty `top`. If `bot` is empty after `n` ticks, then `top` holds everything. -/
example {w : ℕ} (u z : BitVec w) (n : ℕ) (hb : (pours n ⟨u, 0#w, z⟩).bot = 0#w) :
    (pours n ⟨u, 0#w, z⟩).top = z := by
  have h := pours_total z n ⟨u, 0#w, z⟩ (BitVec.zero_add z)
  rw [hb] at h
  rw [BitVec.add_zero] at h
  exact h

end H126Guide
