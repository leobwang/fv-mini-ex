/- Guide for H191 (Extended Hamming codes are SECDED (and (72,64) is one)).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (`evens`, the XOR of the bits
at even positions of a 4-bit word; small numbers; a toy verdict function).
Assumed: Lean basics (E001–E033) and E169's ECC notation.
-/
import Mathlib

namespace H191Guide

/-- The guide's own check: the XOR of the bits at the even positions 0 and 2 of a 4-bit word. -/
def evens (v : Fin 4 → ZMod 2) : ZMod 2 :=
  ∑ k : Fin 4, if (k : ℕ) % 2 = 0 then v k else 0

/-- A toy range predicate whose body is an `∧` (for R29). -/
def InRange (n : ℕ) : Prop := 2 ≤ n ∧ n ≤ 5

/-! # Part R · Reference entries -/

/-! ## Sums and linearity -/

/-! ### R1. `rw [d]` · goal: one application of `d` → its body
`rw [d]` unfolds the first application it finds, with those arguments, everywhere they occur.
An application to other arguments needs its own `rw [d]`: here twice, for `v` and for `w`. -/
example (v w : Fin 4 → ZMod 2) (P : ZMod 2 → ZMod 2 → Prop)
    (h : P (∑ k : Fin 4, if (k : ℕ) % 2 = 0 then v k else 0)
      (∑ k : Fin 4, if (k : ℕ) % 2 = 0 then w k else 0)) :
    P (evens v) (evens w) := by
  rw [evens]
  rw [evens]
  exact h

/-! ### R2. `Pi.add_apply` · goal: `(f + g) x` → `f x + g x` (the sum of two functions, at `x`) -/
example {ι β : Type} [Add β] (f g : ι → β) (x : ι) (P : β → Prop) (h : P (f x + g x)) :
    P ((f + g) x) := by
  rw [Pi.add_apply]
  exact h

/-! ### R3. `simp only [Pi.add_apply]` · goal: R2 under the binder `k` of a sum
`rw [Pi.add_apply]` fails here ("Did not find an occurrence of the pattern"): its pattern would
have to mention the bound variable `k`. `simp only` rewrites under binders. -/
example (f g : Fin 4 → ZMod 2) (P : ZMod 2 → Prop) (h : P (∑ k, (f k + g k))) :
    P (∑ k, (f + g) k) := by
  simp only [Pi.add_apply]
  exact h

/-! ### R4. `ite_add_zero` · `(if p then a + b else 0) = (if p then a else 0) + (if p then b else 0)`
Used with `simp only`, since the `if` sits under the binder of the sum. -/
example (p : Fin 4 → Prop) [DecidablePred p] (f g : Fin 4 → ZMod 2) (P : ZMod 2 → Prop)
    (h : P (∑ k, ((if p k then f k else 0) + if p k then g k else 0))) :
    P (∑ k, if p k then f k + g k else 0) := by
  simp only [ite_add_zero]
  exact h

/-! ### R5. `Finset.sum_add_distrib` · goal: `∑ k, (f k + g k)` → `∑ k, f k + ∑ k, g k` -/
example {ι M : Type} [Fintype ι] [AddCommMonoid M] (f g : ι → M) (P : M → Prop)
    (h : P (∑ k, f k + ∑ k, g k)) : P (∑ k, (f k + g k)) := by
  rw [Finset.sum_add_distrib]
  exact h

/-! ## A sum with one nonzero term -/

/-! ### R6. `Finset.sum_eq_single_of_mem a ha` · goal list: the sum → its term at `a`, plus a
side goal: every other term is `0`. `Finset.mem_univ a : a ∈ Finset.univ` is `ha` for a sum
over all of a finite type. -/
example (f : Fin 4 → ZMod 2) (a : Fin 4) (P : ZMod 2 → Prop) (h : P (f a))
    (h0 : ∀ b ∈ Finset.univ, b ≠ a → f b = 0) : P (∑ k, f k) := by
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
  exact h
  exact h0

/-! ### R7. `Pi.single_eq_same` · goal: `Pi.single j x j` → `x` (the flip at `j`, read at `j`) -/
example {ι β : Type} [DecidableEq ι] [Zero β] (j : ι) (x : β) (P : β → Prop) (h : P x) :
    P ((Pi.single j x : ι → β) j) := by
  rw [Pi.single_eq_same]
  exact h

/-! ### R8. `Pi.single_eq_of_ne hb` · goal: `Pi.single j x b` → `0`, given `hb : b ≠ j` -/
example {ι β : Type} [DecidableEq ι] [Zero β] (j b : ι) (x : β) (hb : b ≠ j) (P : β → Prop)
    (h : P 0) : P ((Pi.single j x : ι → β) b) := by
  rw [Pi.single_eq_of_ne hb]
  exact h

/-! ### R9. `ite_self` · goal: `if p then a else a` → `a` -/
example {β : Type} (p : Prop) [Decidable p] (a : β) (P : β → Prop) (h : P a) :
    P (if p then a else a) := by
  rw [ite_self]
  exact h

/-! ### R10. `Finset.sum_pi_single'` · goal: `∑ k ∈ s, Pi.single a x k` → `if a ∈ s then x else 0`
A sum over all of `Fin n` is the sum over `s = Finset.univ`. -/
example (a : Fin 4) (x : ZMod 2) (P : ZMod 2 → Prop) (h : P (if a ∈ Finset.univ then x else 0)) :
    P (∑ k, (Pi.single a x : Fin 4 → ZMod 2) k) := by
  rw [Finset.sum_pi_single']
  exact h

/-! ## Choosing a branch -/

/-! ### R11. `if_pos hc` · goal: `if c then a else b` → `a`, given `hc : c` -/
example {β : Type} (c : Prop) [Decidable c] (hc : c) (a b : β) (P : β → Prop) (h : P a) :
    P (if c then a else b) := by
  rw [if_pos hc]
  exact h

/-! ### R12. `if_neg hc` · goal: `if c then a else b` → `b`, given `hc : ¬c`
`rw [if_neg]` with no argument also works: it rewrites, then adds the goal `¬c`. -/
example {β : Type} (c : Prop) [Decidable c] (hc : ¬c) (a b : β) (P : β → Prop) (h : P b) :
    P (if c then a else b) := by
  rw [if_neg hc]
  exact h

/-! ## Numbers are determined by their binary digits -/

/-! ### R13. `apply Fin.ext` · goal: `a = b` in `Fin n` → `↑a = ↑b` in ℕ -/
example (n : ℕ) (a b : Fin n) (h : (a : ℕ) = b) : a = b := by
  apply Fin.ext
  exact h

/-! ### R14. `apply Nat.eq_of_testBit_eq` · goal: `x = y` → `∀ i, x.testBit i = y.testBit i`
`x.testBit i` is binary digit `i` of `x` (digit 0 is the lowest), as a `Bool`. -/
example (x y : ℕ) (h : ∀ i, x.testBit i = y.testBit i) : x = y := by
  apply Nat.eq_of_testBit_eq
  exact h

/-! ### R15. `by_cases h : p` · goal list: one goal with `h : p`, one with `h : ¬p` -/
example (t r : ℕ) (P : Prop) (h1 : t < r → P) (h2 : ¬t < r → P) : P := by
  by_cases ht : t < r
  exact h1 ht
  exact h2 ht

/-! ### R16. `⟨t, ht⟩` · term: the element of `Fin r` with value `t`, from `ht : t < r` -/
example (r t : ℕ) (ht : t < r) (Q : ℕ → Prop) (h : ∀ i : Fin r, Q i) : Q t := by
  exact h ⟨t, ht⟩

/-! ### R17. `Nat.pow_le_pow_right` · `0 < n → i ≤ j → n ^ i ≤ n ^ j` · context gains the fact -/
example (r t : ℕ) (ht : ¬t < r) (G : Prop) (g : 2 ^ r ≤ 2 ^ t → G) : G := by
  have hr : 2 ^ r ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
  exact g hr

/-! ### R18. `Nat.testBit_lt_two_pow` · `x < 2 ^ i → x.testBit i = false` · goal: digit → `false`
Digit `i` of a number below `2 ^ i` is 0. -/
example (x i : ℕ) (hx : x < 2 ^ i) (P : Bool → Prop) (h : P false) : P (x.testBit i) := by
  rw [Nat.testBit_lt_two_pow hx]
  exact h

/-! ## A linear search -/

/-! ### R19. `rcases h : e with _ | k` · goal list: one goal per case of the `Option` `e`, and
`h` records which case: `h : e = none`, or `h : e = some k`. -/
example (l : List ℕ) (p : ℕ → Bool) (P : Option ℕ → Prop) (hn : P none) (hs : ∀ k, P (some k)) :
    P (l.find? p) := by
  rcases h : l.find? p with _ | k
  exact hn
  exact hs k

/-! ### R20. `List.find?_eq_none` · `l.find? p = none ↔ ∀ x ∈ l, ¬p x = true` · `rw … at h` -/
example (l : List ℕ) (p : ℕ → Bool) (h : l.find? p = none) (G : Prop)
    (g : (∀ x ∈ l, ¬p x = true) → G) : G := by
  rw [List.find?_eq_none] at h
  exact g h

/-! ### R21. `List.mem_finRange` · `x ∈ List.finRange n` for every `x : Fin n`
`List.finRange n` is the list `[0, 1, …, n - 1]` of all elements of `Fin n`. -/
example (p : Fin 4 → Bool) (h : ∀ x ∈ List.finRange 4, ¬p x = true) (j : Fin 4) :
    ¬p j = true := by
  have hj := h j (List.mem_finRange j)
  exact hj

/-! ### R22. `decide_eq_true_eq` · `(decide p = true) = p` · `rw … at h` drops the `decide`
`decide p : Bool` is `true` exactly when the proposition `p` holds. -/
example (p : Prop) [Decidable p] (h : decide p = true) : p := by
  rw [decide_eq_true_eq] at h
  exact h

/-! ### R23. `absurd` · `absurd : a → ¬a → b` · closes any goal from a fact and its negation -/
example (a : Prop) (G : Prop) (ha : a) (hna : ¬a) : G := by
  exact absurd ha hna

/-! ### R24. `List.find?_some` · `l.find? p = some a → p a = true` · the result passes the test -/
example (l : List ℕ) (p : ℕ → Bool) (a : ℕ) (h : l.find? p = some a) : p a = true := by
  have ha := List.find?_some h
  exact ha

/-! ### R25. `Bool.eq_iff_iff` · `a = b ↔ (a = true ↔ b = true)` · goal: a `Bool` equation → `↔` -/
example (a b : Bool) (h : a = true ↔ b = true) : a = b := by
  rw [Bool.eq_iff_iff]
  exact h

/-! ## Padding a short word -/

/-! ### R26. `Pi.single_apply` · `Pi.single j x k = if k = j then x else 0` · goal: the flip,
read at any position `k`, → an `if`. With `simp` it does this to every such read at once. -/
example (j k : Fin 4) (x : ZMod 2) (P : ZMod 2 → Prop) (h : P (if k = j then x else 0)) :
    P ((Pi.single j x : Fin 4 → ZMod 2) k) := by
  rw [Pi.single_apply]
  exact h

/-! ### R27. `Fin.ext_iff` · `a = b ↔ ↑a = ↑b` · with `simp only`: compare `Fin`s as numbers
Inside an `if` condition use `simp only` (or `simp [Fin.ext_iff]`), not `rw`. -/
example (n : ℕ) (a b : Fin n) (x y : ZMod 2) (P : ZMod 2 → Prop)
    (h : P (if (a : ℕ) = b then x else y)) : P (if a = b then x else y) := by
  simp only [Fin.ext_iff]
  exact h

/-! ### R28. `omega` · closes linear facts over ℕ; it knows `↑j < n` for every `j : Fin n` -/
example (k : Fin 16) (j : Fin 10) (hk : ¬(k : ℕ) < 10) : ¬(k : ℕ) = j := by
  omega

/-! ## Taking facts apart -/

/-! ### R29. `obtain ⟨h1, h2⟩ := h` · context: `h : A ∧ B` → `h1 : A`, `h2 : B`
It also sees through a definition whose body is an `∧` (`InRange n` below), and through a
nested `∧` with `⟨h1, h2, h3⟩`. The form `obtain ⟨t, ht⟩ : ∃ t, Q t := by …` first proves the
`∃`, then takes it apart. -/
example (n : ℕ) (h : InRange n) (G : Prop) (g : 2 ≤ n → n ≤ 5 → G) : G := by
  obtain ⟨h1, h2⟩ := h
  exact g h1 h2

/-! ## The codeword adds nothing -/

/-! ### R30. `zero_add` · goal: `0 + a` → `a` -/
example (a : ZMod 2) (P : ZMod 2 → Prop) (h : P a) : P (0 + a) := by
  rw [zero_add]
  exact h

/-! ## Proof by contradiction -/

/-! ### R31. `by_contra h` · goal `G` → `h : ¬G ⊢ False` -/
example (Q : ℕ → Prop) (hn : (¬∃ t, Q t) → False) : ∃ t, Q t := by
  by_contra h
  exact hn h

/-! ### R32. `push Not at h` · context: pushes `¬` inward; `¬∃ t, a t ≠ b t` → `∀ t, a t = b t` -/
example (a b : ℕ → Bool) (h : ¬∃ t, a t ≠ b t) (G : Prop) (g : (∀ t, a t = b t) → G) : G := by
  push Not at h
  exact g h

/-! ## Finishing with `decide` -/

/-! ### R33. `cases e` on a `Bool` term · goal list: `e` replaced by `false`, and by `true`
Afterwards the goal has no variable left, so `decide` can check each case. -/
example (n t : ℕ) :
    (if n.testBit t then (1 : ZMod 2) else 0) + (if n.testBit t then 1 else 0) = 0 := by
  cases n.testBit t
  all_goals decide

/-! ### R34. `revert h` · context loses `h : A`; goal `B` → `A → B`
Do it before R33, so that the case split also replaces the term inside `h`. -/
example (A B : Prop) (h : A) (g : A → B) : B := by
  revert h
  exact g

/-! ### R35. `Pi.zero_apply` · goal: `(0 : ι → β) x` → `0` (the zero function, at `x`) -/
example {ι β : Type} [Zero β] (x : ι) (P : β → Prop) (h : P 0) : P ((0 : ι → β) x) := by
  rw [Pi.zero_apply]
  exact h

/-! ### R36. `Fin.castLE_inj` · `Fin.castLE h a = Fin.castLE h b ↔ a = b` · `rw … at h`
`Fin.castLE h a : Fin m` is `a : Fin n` seen in the bigger `Fin m` (`h : n ≤ m`), same value. -/
example (a b : Fin 3) (h : Fin.castLE (by norm_num : 3 ≤ 5) a = Fin.castLE (by norm_num) b) :
    a = b := by
  rw [Fin.castLE_inj] at h
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. `evens` of a sum of three words: R1 four times, R3 and R4 in one `simp only`,
R5 twice -/
example (u v w : Fin 4 → ZMod 2) : evens (u + v + w) = evens u + evens v + evens w := by
  rw [evens, evens, evens, evens]
  simp only [Pi.add_apply, ite_add_zero]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]

/-! ### W2. A one-flip word picks one bit out of a dot product: R6, then R7 and R8
(with the ring facts `one_mul : 1 * a = a` and `zero_mul : 0 * a = 0`) -/
example (j : Fin 4) (w : Fin 4 → ZMod 2) :
    ∑ k, (Pi.single j 1 : Fin 4 → ZMod 2) k * w k = w j := by
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · rw [Pi.single_eq_same, one_mul]
  · intro b _ hb
    rw [Pi.single_eq_of_ne hb, zero_mul]

/-! ### W3. A number below `2 ^ 3` has digit 0 at every `t ≥ 3`: R17, then R18 with `omega` -/
example (x t : ℕ) (hx : x < 2 ^ 3) (ht : 3 ≤ t) : x.testBit t = false := by
  have h8 : 2 ^ 3 ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht
  rw [Nat.testBit_lt_two_pow (by omega)]

/-! ### W4a. A search that some element passes is not `none`: R20, R21 -/
example (n : ℕ) (p : Fin n → Bool) (a : Fin n) (ha : p a = true) :
    (List.finRange n).find? p ≠ none := by
  intro h
  rw [List.find?_eq_none] at h
  exact h a (List.mem_finRange a) ha

/-! ### W4b. What a search returns passes its test: R24, R22 -/
example (n m : ℕ) (k : Fin n)
    (h : (List.finRange n).find? (fun x : Fin n => decide ((x : ℕ) = m)) = some k) :
    (k : ℕ) = m := by
  have hk := List.find?_some h
  rw [decide_eq_true_eq] at hk
  exact hk

/-! ### W5. Unfold a verdict function, pick the branch; a `match` on `some 2` then reduces -/
def verdict (v : ZMod 2) (o : Option ℕ) : ℕ :=
  if v = 1 then
    match o with
    | some k => k
    | none => 9
  else 0

example (v : ZMod 2) (hv : v = 1) : verdict v (some 2) = 2 := by
  rw [verdict]
  rw [if_pos hv]

/-! ### W6. Two different numbers differ in some digit: R31, R32, R14 -/
example (a b : ℕ) (hab : a ≠ b) : ∃ t, a.testBit t ≠ b.testBit t := by
  by_contra h
  push Not at h
  exact hab (Nat.eq_of_testBit_eq h)

/-! ### W7. A digit known to be 1, plus 1, is 0 in `ZMod 2`: R34, then R33 and `decide` -/
example (a t : ℕ) (h : a.testBit t = true) :
    (if a.testBit t then (1 : ZMod 2) else 0) + 1 = 0 := by
  revert h
  cases a.testBit t <;> decide

end H191Guide
