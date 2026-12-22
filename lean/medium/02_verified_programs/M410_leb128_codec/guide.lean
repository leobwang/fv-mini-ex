/- Guide for M410 (LEB128 varint codec).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `hP` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on functions that are NOT the exercise's.
Assumed: Lean basics. No Mathlib.
-/

namespace M410Guide

/-- The guide's own writer: `x` as a sum of 50s and one last number below 50. `coins 120 = [50, 50, 20]`. -/
def coins (x : Nat) : List Nat :=
  if x < 50 then [x] else 50 :: coins (x - 50)
termination_by x

/-- The guide's own reader: how many bytes come before the first one below 16. `none`: there is none. -/
def skip : List UInt8 → Option Nat
  | [] => none
  | b :: t =>
    if b < 16 then some 0
    else match skip t with
      | some k => some (k + 1)
      | none => none

/-! # Part R · Reference entries -/

/-! ## The first theorem: follow the writer, run the reader -/

/-! ### R1. `fun_induction coins x` · goal → one goal per branch of `coins`, with an IH for its call
Each arm names the branch's variables, the `if` condition, then the IH. Here the arms are `?_`, so all goals
stay open; in a proof you write the arm's tactics after `=>`. -/
example (P : Nat → List Nat → Prop) (x : Nat) (h1 : ∀ x, x < 50 → P x [x])
    (h2 : ∀ x, ¬x < 50 → P (x - 50) (coins (x - 50)) → P x (50 :: coins (x - 50))) :
    P x (coins x) := by
  fun_induction coins x with
    | case1 x h => ?_
    | case2 x h ih => ?_
  · exact h1 x h
  · exact h2 x h ih

/-! ### R2. `UInt8.toNat_ofNat'` · `(UInt8.ofNat n).toNat = n % 2 ^ 8` · goal -/
example (n : Nat) (P : Nat → Prop) (hP : P (n % 2 ^ 8)) : P (UInt8.ofNat n).toNat := by
  rw [UInt8.toNat_ofNat']
  exact hP

/-! ### R3. `UInt8.lt_iff_toNat_lt` · `a < b ↔ a.toNat < b.toNat` · goal, or context with `at h` -/
example (a b : UInt8) (P : Prop → Prop) (hP : P (a.toNat < b.toNat)) : P (a < b) := by
  rw [UInt8.lt_iff_toNat_lt]
  exact hP

/-! ### R4. `simp` · evaluates `UInt8.toNat 16`, and turns `¬a < b` into `b ≤ a` · goal or context -/
example (b : UInt8) (G : Prop) (hb : ¬b.toNat < UInt8.toNat 16) (hP : 16 ≤ b.toNat → G) : G := by
  simp at hb
  exact hP hb

/-! ### R5. `List.cons_append` · `(a :: l) ++ r = a :: (l ++ r)` · goal: the first element comes out -/
example {α : Type} (a : α) (l r : List α) (P : List α → Prop) (hP : P (a :: (l ++ r))) :
    P (a :: l ++ r) := by
  simp only [List.cons_append]
  exact hP

/-! ### R6. `simp only [skip, if_neg hb, ht]` · goal: run a reader on its first byte
Here in three steps: unfold, decide the `if`, give the result of the recursive call. -/
example (b : UInt8) (t : List UInt8) (k : Nat) (hb : ¬b < 16) (ht : skip t = some k)
    (P : Option Nat → Prop) (hP : P (some (k + 1))) : P (skip (b :: t)) := by
  simp only [skip]
  simp only [if_neg hb]
  simp only [ht]
  exact hP

/-! ### R7. `omega` · proves facts about `+`, `-`, `/ 10`, `% 10` with fixed divisors
State the fact with `have`, then `rw` with it. -/
example (x : Nat) (P : Nat → Prop) (hP : P x) : P (x % 10 + 10 * (x / 10)) := by
  have e : x % 10 + 10 * (x / 10) = x := by omega
  rw [e]
  exact hP

/-! ## The second theorem: follow the reader, unfold the writer -/

/-! ### R8. `fun_induction skip l generalizing k` · one goal per branch; the IH holds for every `k` -/
example (P : List UInt8 → Nat → Prop) (l : List UInt8) (k : Nat) (h : skip l = some k)
    (h2 : ∀ b t k, some 0 = some k → P (b :: t) k)
    (h3 : ∀ b t j k, (∀ k, skip t = some k → P t k) → skip t = some j → some (j + 1) = some k →
      P (b :: t) k) : P l k := by
  fun_induction skip l generalizing k with
    | case1 => ?_
    | case2 b t hb => ?_
    | case3 b t hb j hj ih => ?_
    | case4 b t hb hn ih => ?_
  · simp at h
  · exact h2 b t k h
  · exact h3 b t j k ih hj h
  · simp at h

/-! ### R9. `simp at h` on an equation in `Option` · context -/
example (p : Nat × Nat) (G : Prop) (h : none = some p) : G := by
  simp at h

example (a b x n : Nat) (G : Prop) (h : some (a, b) = some (x, n)) (hP : a = x ∧ b = n → G) : G := by
  simp at h
  exact hP h

/-! ### R10. `obtain`, `exact ⟨_, _⟩` · context: take an `∧` apart (`rfl` in place of a name substitutes);
goal: prove an `∧` from its two halves -/
example (a b x n : Nat) (P : Nat → Nat → Prop) (h : a = x ∧ b = n) (hP : P a b) : P x n := by
  obtain ⟨rfl, rfl⟩ := h
  exact hP

example (A B : Nat → Prop) (Q : Nat → Prop) (G : Prop) (y : Nat) (hd : Q y)
    (ih : ∀ x, Q x → A x ∧ B x) (hP : A y → B y → G) : G := by
  obtain ⟨h1, h2⟩ := ih y hd
  exact hP h1 h2

example (a b : Nat) : a = a ∧ b = b := by
  exact ⟨rfl, rfl⟩

/-! ### R11. `rw [coins]`, then `rw [if_neg h]` · goal: unfold a function once, choose the branch -/
example (x : Nat) (h : ¬x < 50) (P : List Nat → Prop) (hP : P (50 :: coins (x - 50))) :
    P (coins x) := by
  rw [coins]
  rw [if_neg h]
  exact hP

/-! ### R12. `UInt8.ofNat_toNat` · `UInt8.ofNat b.toNat = b` · goal -/
example (b : UInt8) (P : UInt8 → Prop) (hP : P b) : P (UInt8.ofNat b.toNat) := by
  rw [UInt8.ofNat_toNat]
  exact hP

/-! ### R13. `have h := b.toNat_lt` (lemma `UInt8.toNat_lt`) · context gains the bound of a byte -/
example (b : UInt8) (G : Prop) (hP : b.toNat < 2 ^ 8 → G) : G := by
  have h := b.toNat_lt
  exact hP h

/-! ### R14. `List.take_succ_cons`, `List.length_cons` · goal: one element out of `take`, `length`
For a one-element list, `List.length_singleton` says `[a].length = 1`. -/
example {α : Type} (a : α) (l r : List α) (m : Nat) (P : List α → Nat → Prop)
    (hP : P (a :: l.take m) (r.length + 1)) : P ((a :: l).take (m + 1)) (a :: r).length := by
  rw [List.take_succ_cons]
  rw [List.length_cons]
  exact hP

/-! # Part W · Worked combinations (not the exercise's functions) -/

/-! ### W1. R1, with `omega` in case2: the coins add up to `x` -/
example (x : Nat) : (coins x).sum = x := by
  fun_induction coins x with
  | case1 x h => simp
  | case2 x h ih =>
    rw [List.sum_cons, ih]
    omega

/-! ### W2. Facts about a byte made from a number: R2, then R3 and R4 -/
example (x : Nat) (G : Prop) (hP : ¬UInt8.ofNat (x % 10 + 48) < 48 → G) : G := by
  have hv : (UInt8.ofNat (x % 10 + 48)).toNat = x % 10 + 48 := by
    rw [UInt8.toNat_ofNat']; omega
  have hb : ¬UInt8.ofNat (x % 10 + 48) < 48 := by
    rw [UInt8.lt_iff_toNat_lt, hv]; simp
  exact hP hb

/-! ### W3. R8, R9, R10, R14: what `skip` returns is a position inside the list -/
example (l : List UInt8) (k : Nat) (h : skip l = some k) : k < l.length := by
  fun_induction skip l generalizing k with
  | case1 | case4 => simp at h
  | case2 b t hb =>
    simp at h
    obtain rfl := h
    simp
  | case3 b t hb j hj ih =>
    simp at h
    obtain rfl := h
    have h1 := ih j hj
    rw [List.length_cons]
    omega

/-! ### W4. R7, R12: a byte put together again from its two hexadecimal digits -/
example (b : UInt8) : UInt8.ofNat (16 * (b.toNat / 16) + b.toNat % 16) = b := by
  have e : 16 * (b.toNat / 16) + b.toNat % 16 = b.toNat := by omega
  rw [e]
  rw [UInt8.ofNat_toNat]

end M410Guide
