/- Guide for M411 (UTF-8: the decoder accepts only shortest forms).
Part R: one reference entry per tactic or lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `k` in an entry is only there to finish the example; it shows what the goal became.
The entries run on toy objects (NOT the exercise's): `pick`, which reads one or two numbers from a
list, and the conditions `Mid` and `Small` on numbers.
Part W: worked combinations on the toy objects and on a two-byte number.
Assumed: Lean basics (E001–E033). Core Lean only, no Mathlib.
-/

namespace M411Guide

/-! ## The toy objects (not the exercise's) -/

/-- A first number up to 9 is taken alone; a larger one is added to its successor. Returns the
result and how many numbers were read, or `none`. -/
def pick : List Nat → Option (Nat × Nat)
  | [] => none
  | a :: t =>
    if a ≤ 9 then some (a, 1)
    else
      match t with
      | b :: _ => some (a + b, 2)
      | _ => none

/-- An `abbrev`: tactics may look inside it. -/
abbrev Mid (n : Nat) : Prop := 5 ≤ n ∧ n ≤ 9

/-- A `def`: `omega` does not look inside it. -/
def Small (n : Nat) : Prop := n ≤ 20

/-! # Part R · Reference entries -/

/-! ## Case splits -/

/-! ### R1. `unfold f at h`, `unfold f` · context or goal: the name `f` → its body -/
example (n : Nat) (G : Prop) (k : n ≤ 20 → G) (h : Small n) : G := by
  unfold Small at h
  exact k h

example (n : Nat) (k : n ≤ 20) : Small n := by
  unfold Small
  exact k

/-! ### R2. `split at h`, `split` · goal list: one goal per branch of the outermost `if` or `match`
Each goal gets the condition of its branch as a new hypothesis, with a name you cannot type (`h✝`). -/
example (c : Prop) [Decidable c] (x y : Nat) (G : Prop) (k₁ : some x = some y → G)
    (k₂ : none = some y → G) (h : (if c then some x else none) = some y) : G := by
  split at h
  · exact k₁ h
  · exact k₂ h

example (c : Prop) [Decidable c] {α : Type} (x y : α) (P : α → Prop) (k₁ : P x) (k₂ : P y) :
    P (if c then x else y) := by
  split
  · exact k₁
  · exact k₂

example (t : List Nat) {α : Type} (f : Nat → α) (y : α) (P : α → Prop) (k₁ : ∀ b, P (f b)) (k₂ : P y) :
    P (match t with | b :: _ => f b | _ => y) := by
  split
  · exact k₁ _
  · exact k₂

/-! ### R3. `repeat' split at h`, `repeat' split` · goal list: split again in every new goal, until no
`if` or `match` is left -/
example (c d : Prop) [Decidable c] [Decidable d] {α : Type} (x y z : α) (P : α → Prop)
    (k₁ : P x) (k₂ : P y) (k₃ : P z) : P (if c then x else if d then y else z) := by
  repeat' split
  · exact k₁
  · exact k₂
  · exact k₃

/-! ## Reading an equation between results -/

/-! ### R4. `simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h`
· context: an equation between pairs under `some` → one equation per part; `none = some _` closes the goal.
Without `at h`, and with `and_true` added, it changes the goal (last two examples). -/
example (a b x n : Nat) (G : Prop) (k : a + b = x → 2 = n → G) (h : some (a + b, 2) = some (x, n)) :
    G := by
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  exact k h.1 h.2

example (x n : Nat) (G : Prop) (h : none = some (x, n)) : G := by
  simp only [reduceCtorEq] at h

/-! On the goal, add `and_true`: `2 = 0 + 1 + 1` is computed to `True`, and `and_true` removes it. An
impossible `none = some _` becomes `False`; the goal stays open, and the context must close it (R14). -/
example (a b x : Nat) (k : a + b = x) : some (a + b, 2) = some (x, 0 + 1 + 1) := by
  simp only [Option.some.injEq, Prod.mk.injEq, and_true]
  exact k

example (m x n : Nat) (h₁ : m < 5) (h₂ : 9 < m) : none = some (x, n) := by
  simp only [reduceCtorEq]
  omega

/-! ### R5. `obtain ⟨rfl, rfl⟩ := h` · context and goal: each equation is used up, its variable replaced -/
example (a b x n : Nat) (P : Nat → Nat → Prop) (k : P (a + b) 2) (h : a + b = x ∧ 2 = n) :
    P x n := by
  obtain ⟨rfl, rfl⟩ := h
  exact k

/-! ### R6. `refine ⟨by tac₁, by tac₂, ?_⟩` · goal: easy conjuncts are proved on the spot, the last one stays -/
example (n : Nat) (l : List Nat) (C : Prop) (k : C) (h : n ≤ 9) :
    Small n ∧ 1 ≤ (n :: l).length ∧ C := by
  refine ⟨by unfold Small; omega, by simp, ?_⟩
  exact k

/-! ## Lists of known length -/

/-! ### R7. `List.take_succ_cons`, `List.take_zero` · goal: `take 2` of a list with two visible elements -/
example {α : Type} (a b : α) (l : List α) (P : List α → Prop) (k : P [a, b]) :
    P (List.take 2 (a :: b :: l)) := by
  simp only [List.take_succ_cons, List.take_zero]
  exact k

/-! ### R8. `List.cons.injEq`, `and_true` · goal: an equation of lists → one equation per element
`List.cons.injEq` ends with `[] = []`, which becomes `True`; `and_true` removes it. -/
example {α : Type} (a b c d : α) (k : a = c ∧ b = d) : [a, b] = [c, d] := by
  simp only [List.cons.injEq, and_true]
  exact k

/-! ### R9. `List.cons_append`, `List.nil_append` · goal: the elements of the first list come to the front -/
example {α : Type} (a b : α) (l : List α) (P : List α → Prop) (k : P (a :: b :: l)) :
    P ([a, b] ++ l) := by
  simp only [List.cons_append, List.nil_append]
  exact k

/-! ### R10. `List.length_cons`, `List.length_nil` · goal: the length of a visible list → a number -/
example {α : Type} (a b : α) (P : Nat → Prop) (k : P (0 + 1 + 1)) : P [a, b].length := by
  simp only [List.length_cons, List.length_nil]
  exact k

/-! ### R11. `simp only [f]` · goal: a call of `f` on a list that shows its first elements → that branch -/
example (a b : Nat) (l : List Nat) (P : Option (Nat × Nat) → Prop)
    (k : P (if a ≤ 9 then some (a, 1) else some (a + b, 2))) : P (pick (a :: b :: l)) := by
  simp only [pick]
  exact k

/-! ## From bytes to numbers -/

/-! ### R12. `← UInt8.toNat_inj` · `a.toNat = b.toNat ↔ a = b`; right to left turns an equation of bytes
into an equation of numbers -/
example (a b : UInt8) (k : a.toNat = b.toNat) : a = b := by
  simp only [← UInt8.toNat_inj]
  exact k

/-! ### R13. `UInt8.toNat_ofNat'` · `(UInt8.ofNat n).toNat = n % 2 ^ 8` · goal -/
example (n : Nat) (P : Nat → Prop) (k : P (n % 2 ^ 8)) : P (UInt8.ofNat n).toNat := by
  simp only [UInt8.toNat_ofNat']
  exact k

/-! ### R14. `omega` · closes linear goals over `Nat`, with `/` and `%` by a number, from the context
It also closes any goal whose hypotheses contradict each other, and it looks inside an `abbrev`. -/
example (x y : Nat) (h : y < 8) : (x * 8 + y) / 8 = x ∧ (x * 8 + y) % 8 = y := by
  omega

example (n : Nat) (G : Prop) (h₁ : Mid n) (h₂ : n < 3) : G := by
  omega

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. From "the call succeeded" to one goal per successful branch: R1, R3, R4, R5 -/
example (l : List Nat) (x n : Nat) (h : pick l = some (x, n)) : 1 ≤ n ∧ n ≤ l.length := by
  unfold pick at h
  repeat' split at h
  all_goals simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  all_goals obtain ⟨rfl, rfl⟩ := h
  all_goals simp

/-! ### W2. A number written as two bytes and read back: R13, R14
The bound `n < 65536` is what makes the first `% 2 ^ 8` harmless. -/
example (n : Nat) (h : n < 65536) :
    (UInt8.ofNat (n / 256)).toNat * 256 + (UInt8.ofNat (n % 256)).toNat = n := by
  simp only [UInt8.toNat_ofNat']
  omega

/-! ### W3. A `toNat` behind a name: unfold the name in the same `simp only`: R11, R13, R14 -/
abbrev Low (x : UInt8) : Prop := x.toNat ≤ 15

example (n : Nat) (h : n < 256) : Low (UInt8.ofNat (n / 16)) := by
  simp only [Low, UInt8.toNat_ofNat']
  omega

/-! ### W4. Splitting creates impossible branches; `omega` closes them from the hypotheses: R3, R14 -/
example (n : Nat) (h : Mid n) :
    (if n < 5 then [n] else if n < 10 then [n, 0] else []) = [n, 0] := by
  repeat' split
  · omega
  · rfl
  · omega

end M411Guide
