/- Guide for H174 (LZ77 decompression inverts compression).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became. For a
step that changes the context, the goal is an untouched `G`, and `g` finishes the example.
The guide has its own objects, NOT the exercise's: a bank account (`Op`, `act`), a program that fills it
(`topUp`), a counter of leading successes (`streak`), and the larger of two numbers (`larger`).
Part W: worked combinations on those objects.
Assumed: Lean basics up to E033, and the decoder from E160.
-/
import Mathlib

namespace H174Guide

/-- An account operation: pay `n` in, or take `n` out. -/
inductive Op where
  | put (n : ℕ)
  | take (n : ℕ)

/-- One operation on the balance `bal`; `none` if there is not enough money to take out. -/
def act (bal : ℕ) : Op → Option ℕ
  | .put n => some (bal + n)
  | .take n => if n ≤ bal then some (bal - n) else none

/-- Payments that bring the balance from `bal` up to `goal`: 5 at a time while possible, then 1. -/
def topUp (goal bal : ℕ) : List Op :=
  if bal < goal then
    if bal + 5 ≤ goal then .put 5 :: topUp goal (bal + 5)
    else .put 1 :: topUp goal (bal + 1)
  else []
termination_by goal - bal

/-- How many of `f i, f (i + 1), …` are `true` before the first `false`; at most `n`. -/
def streak (f : ℕ → Bool) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | i, n + 1 => if f i = true then streak f (i + 1) n + 1 else 0

/-- The larger of two numbers. -/
def larger (b a : ℕ) : ℕ := if b < a then a else b

/-! # Part R · Reference entries -/

/-! ## A copy of a match -/

/-! ### R1. `induction n generalizing i` · goal list: two goals; the hypothesis holds for every `i`
Lean's own names end in `✝` and cannot be typed. `case succ n ih => …` names them for one goal;
`induction n generalizing i with | zero => … | succ n ih => …` names them all at once. -/
example (Q : ℕ → ℕ → Prop) (h0 : ∀ i, Q i 0) (hs : ∀ n, (∀ i, Q i n) → ∀ i, Q i (n + 1)) (n i : ℕ) :
    Q i n := by
  induction n generalizing i
  case zero => exact h0 i
  case succ n ih => exact hs n ih i

/-! ### R2. `have h := hm t (by omega)` · context gains `hm` at one `t`; `omega` proves the bound
`obtain ⟨ha, hb⟩ := hm t (by omega)` also splits the `∧`. -/
example (A : ℕ → Prop) (l : ℕ) (hm : ∀ t < l, A t) (hl : 2 ≤ l) (G : Prop) (g : A (l - 2) → G) : G := by
  have h := hm (l - 2) (by omega)
  exact g h

example (A B : ℕ → Prop) (l : ℕ) (hm : ∀ t < l + 3, A t ∧ B t) (G : Prop) (g : A 2 → B 2 → G) : G := by
  obtain ⟨ha, hb⟩ := hm 2 (by omega)
  exact g ha hb

/-! ### R3. `rw [Nat.add_zero] at ha hb` · context: `i + 0` → `i` in the named hypotheses -/
example (i : ℕ) (A B : ℕ → Prop) (ha : A (i + 0)) (hb : B (i + 0)) (G : Prop) (g : A i → B i → G) :
    G := by
  rw [Nat.add_zero] at ha hb
  exact g ha hb

/-! ### R4. `List.length_take`, then `omega` · goal: the length of `l.take n` → a minimum, closed -/
example {α : Type} (l : List α) (n : ℕ) (h : n < l.length) : (l.take n).length = n := by
  rw [List.length_take]
  omega

/-! ### R5. `List.getD_eq_getElem?_getD` · goal: `l.getD i d` → `l[i]?` with its default outside -/
example {α : Type} (l : List α) (i : ℕ) (d : α) (P : α → Prop) (h : P (l[i]?.getD d)) :
    P (l.getD i d) := by
  rw [List.getD_eq_getElem?_getD]
  exact h

/-! ### R6. `List.getElem?_take_of_lt (by omega)` · goal: a read before the cut → a read from `l` -/
example {α : Type} (l : List α) (i n : ℕ) (hi : i + 2 ≤ n) (P : Option α → Prop) (h : P l[i]?) :
    P (l.take n)[i]? := by
  rw [List.getElem?_take_of_lt (by omega)]
  exact h

/-! ### R7. `List.getElem?_eq_getElem hi`, then `Option.getD_some` · goal: `l[i]?` → `some l[i]` → `l[i]` -/
example {α : Type} (l : List α) (i : ℕ) (hi : i < l.length) (d : α) (P : α → Prop) (h : P l[i]) :
    P (l[i]?.getD d) := by
  rw [List.getElem?_eq_getElem hi]
  rw [Option.getD_some]
  exact h

/-! ### R8. `rw [d]` for a definition `d` · goal: `d` applied to its arguments → its body
For a definition by cases, the case that matches the argument is used. With `at ht`, the step happens in
the hypothesis `ht`. -/
example (b n : ℕ) (P : Option ℕ → Prop) (h : P (some (b + n))) : P (act b (.put n)) := by
  rw [act]
  exact h

example (f : ℕ → Bool) (i n t : ℕ) (ht : t < streak f i (n + 1)) (G : Prop)
    (g : (t < if f i = true then streak f (i + 1) n + 1 else 0) → G) : G := by
  rw [streak] at ht
  exact g ht

/-! ### R9. `List.take_append_getElem` · goal: `n` elements and the next one → `n + 1` elements
Lean needs a proof of `n < l.length` to accept `l[n]`; it finds `hn` in the context. -/
example {α : Type} (l : List α) (n : ℕ) (hn : n < l.length) (P : List α → Prop)
    (h : P (l.take (n + 1))) : P (l.take n ++ [l[n]]) := by
  rw [List.take_append_getElem]
  exact h

/-! ### R10. `rw [ih (i + 1) (by omega) h']` · goal: uses an equation that has conditions
Give the value first, then a proof of each condition, in order. -/
example {β : Type} (F K : ℕ → β) (A : ℕ → Prop) (d i : ℕ) (hd : d ≤ i)
    (ih : ∀ i, d ≤ i → A i → F i = K i) (h' : A (i + 1)) (P : β → Prop) (h : P (K (i + 1))) :
    P (F (i + 1)) := by
  rw [ih (i + 1) (by omega) h']
  exact h

/-! ### R11. `have e : m = n := by omega`, then `rw [e]` · goal: a number → an equal number
`rw [e] at h` does the same in the hypothesis `h`. -/
example (m n : ℕ) (P : ℕ → Prop) (h : P (n + (m + 1))) : P (m + n + 1) := by
  have e : m + n + 1 = n + (m + 1) := by omega
  rw [e]
  exact h

example (m n : ℕ) (A : ℕ → Prop) (h : A (m + n + 1)) (G : Prop) (g : A (n + (m + 1)) → G) : G := by
  have e : m + n + 1 = n + (m + 1) := by omega
  rw [e] at h
  exact g h

/-! ## What the match counter counts -/

/-! ### R12. `split_ifs at ht with hc` · goal list: one goal per branch of the `if` in `ht` -/
example (c : Prop) [Decidable c] (t m : ℕ) (G : Prop) (g1 : c → t < m + 1 → G) (g2 : ¬c → t < 0 → G)
    (ht : t < if c then m + 1 else 0) : G := by
  split_ifs at ht with hc
  · exact g1 hc ht
  · exact g2 hc ht

/-! ### R13. `cases t` · goal list: one goal for `0`, one for `t + 1`
`cases t with | zero => … | succ t => …` names the new variable. -/
example (Q : ℕ → Prop) (h0 : Q 0) (hs : ∀ t, Q (t + 1)) (t : ℕ) : Q t := by
  cases t
  case zero => exact h0
  case succ t => exact hs t

/-! ## An invariant for a left fold -/

/-! ### R14. `apply List.foldlRecOn (motive := M)` · goal list: `M` holds at the start, and one step
keeps `M` -/
example {α β : Type} (f : β → α → β) (b : β) (l : List α) (M : β → Prop) (h0 : M b)
    (hs : ∀ b, M b → ∀ a ∈ l, M (f b a)) : M (l.foldl f b) := by
  apply List.foldlRecOn (motive := M)
  · exact h0
  · exact hs

/-! ### R15. `rw [List.mem_range'_1] at hd` · context: `d` is in the list `m, m + 1, …` → two bounds -/
example (d m n : ℕ) (hd : d ∈ List.range' m n) (G : Prop) (g : m ≤ d ∧ d < m + n → G) : G := by
  rw [List.mem_range'_1] at hd
  exact g hd

/-! ### R16. `split_ifs with h` · goal list: one goal per branch, everywhere the same `if` occurs -/
example {β : Type} (c : Prop) [Decidable c] (x y : β) (P Q : β → Prop) (h1 : P x ∧ Q x)
    (h2 : P y ∧ Q y) : P (if c then x else y) ∧ Q (if c then x else y) := by
  split_ifs with h
  · exact h1
  · exact h2

/-! ### R17. `exact Or.inl h`, `exact Or.inr h` · closes `A ∨ B` from a proof of one side
`(a, c).1` computes to `a` and `(a, c).2` to `c`, so `rfl` and `omega` accept them. -/
example (B : Prop) (c : ℕ) : (0, c).1 = 0 ∨ B := by
  exact Or.inl rfl

example (A : Prop) (a c : ℕ) (ha : 1 ≤ a) : A ∨ 1 ≤ (a, c).1 ∧ (a, c).2 = c := by
  exact Or.inr ⟨by omega, rfl⟩

/-! ## Following the recursion of the compressor -/

/-! ### R18. `fun_induction f x` · goal list: one goal per branch of `f`, with `ih` for its recursive call
`with | case1 b h h2 ih => …` names the variable, the conditions of the branch, and `ih`. -/
example (goal bal : ℕ) (Q : ℕ → List Op → Prop)
    (q1 : ∀ b, Q (b + 5) (topUp goal (b + 5)) → Q b (.put 5 :: topUp goal (b + 5)))
    (q2 : ∀ b, Q (b + 1) (topUp goal (b + 1)) → Q b (.put 1 :: topUp goal (b + 1)))
    (q3 : ∀ b, ¬b < goal → Q b []) : Q bal (topUp goal bal) := by
  fun_induction topUp goal bal
  case case1 b h h2 ih => exact q1 b ih
  case case2 b h h2 ih => exact q2 b ih
  case case3 b h => exact q3 b h

/-! ### R19. `rcases ho with h0 | ⟨h1, h2⟩` · goal list: one goal per side of `∨`; `∧` is split too -/
example (A B C G : Prop) (ho : A ∨ (B ∧ C)) (ga : A → G) (gbc : B → C → G) : G := by
  rcases ho with h0 | ⟨h1, h2⟩
  · exact ga h0
  · exact gbc h1 h2

/-! ### R20. `rw [← hl] at hm` · context: the right side of `hl` → its left side, inside `hm` -/
example (a b : ℕ) (A : ℕ → Prop) (hl : a = b) (hm : ∀ t < b, A t) (G : Prop) (g : (∀ t < a, A t) → G) :
    G := by
  rw [← hl] at hm
  exact g hm

/-! ### R21. `List.foldlM_cons`, then `Option.bind_eq_bind` · goal: the first element leaves the list -/
example {α β : Type} (f : β → α → Option β) (b : β) (a : α) (l : List α) (P : Option β → Prop)
    (h : P ((f b a).bind fun c => List.foldlM f c l)) : P (List.foldlM f b (a :: l)) := by
  rw [List.foldlM_cons, Option.bind_eq_bind]
  exact h

/-! ### R22. `if_pos ⟨h1, h2⟩` · goal: `if A ∧ B then x else y` → `x` -/
example {β : Type} (A B : Prop) [Decidable A] [Decidable B] (h1 : A) (h2 : B) (x y : β) (P : β → Prop)
    (h : P x) : P (if A ∧ B then x else y) := by
  rw [if_pos ⟨h1, h2⟩]
  exact h

/-! ### R23. `Option.bind_some` · goal: `(some a).bind g` → `g a` (go on with the value) -/
example {α β : Type} (a : α) (g : α → Option β) (P : Option β → Prop) (h : P (g a)) :
    P ((some a).bind g) := by
  rw [Option.bind_some]
  exact h

/-! ### R24. `List.foldlM_nil` · goal: a fold over no elements → `pure b`, which is `some b` in `Option` -/
example {α β : Type} (f : β → α → Option β) (b : β) (P : Option β → Prop) (h : P (pure b)) :
    P (List.foldlM f b []) := by
  rw [List.foldlM_nil]
  exact h

/-! ### R25. `List.take_of_length_le (by omega)` · goal: a `take` that cuts nothing off → the list -/
example {α : Type} (l : List α) (n : ℕ) (hn : ¬n < l.length) (P : List α → Prop) (h : P l) :
    P (l.take n) := by
  rw [List.take_of_length_le (by omega)]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A read from a list that was cut: R5 → R6 → R7 -/
example (l : List ℕ) (n : ℕ) (hn : n + 1 < l.length) : (l.take (n + 1)).getD n 0 = l[n] := by
  rw [List.getD_eq_getElem?_getD]
  rw [List.getElem?_take_of_lt (by omega)]
  rw [List.getElem?_eq_getElem (by omega)]
  rw [Option.getD_some]

/-! ### W2. A counter whose start moves: R1; R8 at `ht` → R12 → R13; R2
`streak f i n` is at most `n`. The recursive call starts at `i + 1`, so `ih` must hold for every `i`. -/
example (f : ℕ → Bool) (n i : ℕ) : ∀ t < streak f i n, t < n := by
  induction n generalizing i with
  | zero =>
    intro t ht
    rw [streak] at ht
    exact ht
  | succ n ih =>
    intro t ht
    rw [streak] at ht
    split_ifs at ht with hc
    · cases t with
      | zero => omega
      | succ t =>
        have h := ih (i + 1) t (by omega)
        omega
    · omega

/-! ### W3. A fold invariant: R14; R17; R8 → R16
The largest number found by the fold is 0 (the start value) or an element of the list. -/
example (l : List ℕ) : l.foldl larger 0 = 0 ∨ l.foldl larger 0 ∈ l := by
  apply List.foldlRecOn (motive := fun b : ℕ => b = 0 ∨ b ∈ l)
  · exact Or.inl rfl
  · intro b hb a ha
    rw [larger]
    split_ifs with h
    · exact Or.inr ha
    · exact hb

/-! ### W4. Running the output of a recursive function: R18; R21 → R8 → R23; R24
First one branch on its own, to see the states between the steps. -/
theorem topUp_five (goal b : ℕ) (h2 : b + 5 ≤ goal)
    (ih : b + 5 ≤ goal → List.foldlM act (b + 5) (topUp goal (b + 5)) = some goal) :
    List.foldlM act b (.put 5 :: topUp goal (b + 5)) = some goal := by
  rw [List.foldlM_cons, Option.bind_eq_bind]
  rw [act]
  rw [Option.bind_some]
  exact ih h2

/-! The claim is about a run that starts at ANY balance `bal`, so `ih` fits the balance after one payment.
`hb` mentions `bal`, so `fun_induction` makes it a condition of `ih`. -/
example (goal bal : ℕ) (hb : bal ≤ goal) : (topUp goal bal).foldlM act bal = some goal := by
  fun_induction topUp goal bal with
  | case1 b h h2 ih => exact topUp_five goal b h2 ih
  | case2 b h h2 ih =>
    rw [List.foldlM_cons, Option.bind_eq_bind, act, Option.bind_some]
    exact ih h
  | case3 b h =>
    have e : b = goal := by omega
    rw [List.foldlM_nil, e]
    rfl

end H174Guide
