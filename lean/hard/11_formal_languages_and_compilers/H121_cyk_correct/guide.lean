/- Guide for H121 (The CYK table is correct).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`l`, `s`, `t` are lists, `p` is a test (a function to `Bool`), and `P` stands for "the rest of your goal":
the step changes only the part shown inside `P (…)`. A hypothesis `k` in an entry is only there to finish
the example; it shows what the context or the goal became.
Part W: worked combinations on objects that are NOT the exercise's (sums of threes, remainders, a search
for a square root, a price list).
Assumed: Lean basics.
-/
import Mathlib.Tactic

namespace H121Guide

/-- `Threes n`: the number `n` is a sum of one or more threes. -/
inductive Threes : ℕ → Prop
  | three : Threes 3
  | add (a b : ℕ) (ha : Threes a) (hb : Threes b) : Threes (a + b)

/-- `m` minus 2, minus 2, …, at most `b` times, until 0 or 1 is left. -/
def mod2 : ℕ → ℕ → ℕ
  | 0, m => m
  | b + 1, m => if m ≤ 1 then m else mod2 b (m - 2)

/-! # Part R · Reference entries -/

/-! ## Facts about every generated word -/

/-! ### R1. `induction h with` for `h : Threes n`, an inductive predicate · goal list: one per constructor
Each argument of the constructor that is itself a `Threes` gives one induction hypothesis. The entry
writes `=> ?_` so that both cases show up as goals; you may put the tactics right after each `=>`. -/
example (Q : ℕ → Prop) (h3 : Q 3) (hadd : ∀ a b, Q a → Q b → Q (a + b)) (n : ℕ) (h : Threes n) :
    Q n := by
  induction h with | three => ?_ | add a b ha hb iha ihb => ?_
  · exact h3
  · exact hadd a b iha ihb

/-! ### R2. `List.cons_ne_nil a l` · closes the goal: a list with a first element is not empty -/
example {α : Type} (a : α) (l : List α) : a :: l ≠ [] := by
  exact List.cons_ne_nil a l

/-! ### R3. `List.append_ne_nil_of_left_ne_nil` · goal: `s ++ t` is not empty → `s` is not empty
The second argument is the other list, `t`. -/
example {α : Type} (s t : List α) (h : s ≠ []) : s ++ t ≠ [] := by
  refine List.append_ne_nil_of_left_ne_nil ?_ t
  exact h

/-! ## Cutting a segment -/

/-! ### R4. `Nat.exists_eq_add_of_le` with `obtain ⟨m, rfl⟩` · context and goal: `n` becomes `a + m`
The lemma is `a ≤ n → ∃ m, n = a + m`. The pattern `rfl` replaces `n` everywhere. -/
example (a n : ℕ) (P : ℕ → Prop) (h : a ≤ n) (k : ∀ m, P (a + m)) : P n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  exact k m

/-! ### R5. `List.take_add` · goal: the first `a + b` elements → the first `a`, then the next `b` -/
example {α : Type} (l : List α) (a b : ℕ) (P : List α → Prop) (h : P (l.take a ++ (l.drop a).take b)) :
    P (l.take (a + b)) := by
  rw [List.take_add]
  exact h

/-! ### R6. `List.drop_drop` · goal: two `drop`s → one. The inner number comes first in the sum -/
example {α : Type} (l : List α) (a b : ℕ) (P : List α → Prop) (h : P (l.drop (a + b))) :
    P ((l.drop a).drop b) := by
  rw [List.drop_drop]
  exact h

/-! ### R7. `Nat.add_sub_cancel_left` · goal: `a + b - a` → `b` -/
example (a b : ℕ) (P : ℕ → Prop) (h : P b) : P (a + b - a) := by
  rw [Nat.add_sub_cancel_left]
  exact h

/-! ## A segment of one letter -/

/-! ### R8. `List.take_one` · goal: the list of the first element → the optional first element, as a list
`l.head?` is `some` first element, or `none` for `[]`. `toList` turns `some a` into `[a]` and `none` into `[]`. -/
example {α : Type} (l : List α) (P : List α → Prop) (h : P l.head?.toList) : P (l.take 1) := by
  rw [List.take_one]
  exact h

/-! ### R9. `List.head?_drop` · goal: the first element after leaving out `i` → the element at position `i` -/
example {α : Type} (l : List α) (i : ℕ) (P : Option α → Prop) (h : P l[i]?) : P (l.drop i).head? := by
  rw [List.head?_drop]
  exact h

/-! ### R10. `cases e with` for a term `e : Option α` · goal list: `e` becomes `none`, or `some b`
It works for any expression `e` whose type is inductive. For a variable `l : List α` the cases are
`| nil` and `| cons b l`. -/
example {α : Type} (l : List α) (i : ℕ) (P : Option α → Prop) (h0 : P none) (h1 : ∀ b, P (some b)) :
    P l[i]? := by
  cases l[i]? with | none => ?_ | some b => ?_
  · exact h0
  · exact h1 b

/-! ## Lengths -/

/-! ### R11. `List.length_pos_iff` · goal: `0 < l.length` → `l ≠ []`
The lemma is `0 < l.length ↔ l ≠ []`. If you have `h : l ≠ []`, then `List.length_pos_iff.mpr h` is the
proof of `0 < l.length`. -/
example {α : Type} (l : List α) (h : l ≠ []) : 0 < l.length := by
  rw [List.length_pos_iff]
  exact h

/-! ### R12. `congrArg List.length h` · context gains the equation of the lengths -/
example {α : Type} (s t : List α) (Q : Prop) (h : s = t) (k : s.length = t.length → Q) : Q := by
  have hl := congrArg List.length h
  exact k hl

/-! ### R13. `List.length_append`, `List.length_take`, `List.length_drop`, `List.length_singleton`
· goal: lengths → numbers. `min a b` is the smaller of the two: `take` cannot give more than there is. -/
example {α : Type} (s t : List α) (P : ℕ → Prop) (h : P (s.length + t.length)) :
    P (s ++ t).length := by
  rw [List.length_append]
  exact h

example {α : Type} (l : List α) (a b : ℕ) (P : ℕ → Prop) (h : P (min a (l.length - b))) :
    P ((l.drop b).take a).length := by
  rw [List.length_take]
  rw [List.length_drop]
  exact h

example {α : Type} (a : α) (P : ℕ → Prop) (h : P 1) : P [a].length := by
  rw [List.length_singleton]
  exact h

/-! ### R14. `omega` · closes the goal: linear arithmetic over ℕ and ℤ from the hypotheses, with `min`,
with ℕ subtraction, and with divisibility by a numeral. Contradictory hypotheses close any goal. -/
example (x y a b c : ℕ) (hy : 0 < y) (hl : x + y = min a (c - b)) : x < a := by
  omega

example (Q : Prop) (n : ℕ) (h1 : 1 ≤ n) (h0 : n ≤ 0) : Q := by
  omega

/-! ### R15. `h.le` for `h : a < b` · context: the proof of `a ≤ b`
Use it where a lemma asks for `≤` and you have `<`. -/
example (a b : ℕ) (Q : Prop) (h : a < b) (k : a ≤ b → Q) : Q := by
  have h' := h.le
  exact k h'

/-! ### R16. `List.append_inj h hl` · context gains two equations: first parts, second parts
The lemma is `s₁ ++ t₁ = s₂ ++ t₂ → s₁.length = s₂.length → s₁ = s₂ ∧ t₁ = t₂`. -/
example {α : Type} (s₁ t₁ s₂ t₂ : List α) (Q : Prop) (h : s₁ ++ t₁ = s₂ ++ t₂)
    (hl : s₁.length = s₂.length) (k : s₁ = s₂ → t₁ = t₂ → Q) : Q := by
  obtain ⟨h₁, h₂⟩ := List.append_inj h hl
  exact k h₁ h₂

/-! ## Following the program -/

/-! ### R17. `induction b generalizing m with` · goal list: `ih` holds for every `m`
Hypotheses that mention `b` or `m` move into `ih` as premises. -/
example (Q : ℕ → ℕ → Prop) (R : ℕ → ℕ → Prop) (h0 : ∀ m, R 0 m → Q 0 m)
    (hs : ∀ b, (∀ m, R b m → Q b m) → ∀ m, R (b + 1) m → Q (b + 1) m) (b m : ℕ) (h : R b m) :
    Q b m := by
  induction b generalizing m with | zero => ?_ | succ b ih => ?_
  · exact h0 m h
  · exact hs b ih m h

/-! ### R18. `rw [f]` for a definition `f` · goal: a call of `f` → the body of the matching equation -/
example (b m : ℕ) (P : ℕ → Prop) (h : P (if m ≤ 1 then m else mod2 b (m - 2))) :
    P (mod2 (b + 1) m) := by
  rw [mod2]
  exact h

/-! ### R19. `by_cases h : p` · goal list: once with `h : p`, once with `h : ¬p` -/
example (p G : Prop) (h1 : p → G) (h2 : ¬p → G) : G := by
  by_cases h : p
  · exact h1 h
  · exact h2 h

/-! ### R20. `if_pos h`, `if_neg h` · goal: an `if` → the branch that `h` selects -/
example {α : Type} (p : Prop) [Decidable p] (x y : α) (P : α → Prop) (h : p) (k : P x) :
    P (if p then x else y) := by
  rw [if_pos h]
  exact k

example {α : Type} (p : Prop) [Decidable p] (x y : α) (P : α → Prop) (h : ¬p) (k : P y) :
    P (if p then x else y) := by
  rw [if_neg h]
  exact k

/-! ### R21. `subst h` for `h : n = 3`, with `n` a variable · context and goal: `3` replaces `n` -/
example (n : ℕ) (P : ℕ → Prop) (h : n = 3) (k : P 3) : P n := by
  subst h
  exact k

/-! ## Searches with `any` -/

/-! ### R22. `List.any_eq_true.mp h` · context: `l.any p = true` → an element of `l` that passes the test
The lemma is `l.any p = true ↔ ∃ x, x ∈ l ∧ p x = true`. A pattern `⟨x, y⟩` in the place of the element
splits a pair at the same time. -/
example {α : Type} (l : List α) (p : α → Bool) (Q : Prop) (h : l.any p = true)
    (k : ∀ x, x ∈ l → p x = true → Q) : Q := by
  obtain ⟨x, hx, hp⟩ := List.any_eq_true.mp h
  exact k x hx hp

example {α β : Type} (l : List (α × β)) (p : α × β → Bool) (Q : Prop) (h : l.any p = true)
    (k : ∀ x y, (x, y) ∈ l → p (x, y) = true → Q) : Q := by
  obtain ⟨⟨x, y⟩, hx, hp⟩ := List.any_eq_true.mp h
  exact k x y hx hp

/-! ### R23. `refine List.any_eq_true.mpr ⟨x, hx, ?_⟩` · goal: `l.any p = true` → `x` passes the test
You choose the element `x` and give the proof `hx : x ∈ l`. -/
example {α : Type} (l : List α) (p : α → Bool) (x : α) (hx : x ∈ l) (h : p x = true) :
    l.any p = true := by
  refine List.any_eq_true.mpr ⟨x, hx, ?_⟩
  exact h

/-! ### R24. `simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]` · goal: a `Bool` test → facts
`&&` becomes `∧`, `x == y` becomes `x = y`, and `decide p` becomes `p`. Add `at h` for a hypothesis. -/
example (p : Prop) [Decidable p] (x y : ℕ) (b : Bool) (h : p ∧ x = y ∧ b = true) :
    (decide p && (x == y && b)) = true := by
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  exact h

/-! ### R25. `List.mem_range` · goal: `k ∈ List.range n` → `k < n`
`List.range n` is the list `[0, 1, …, n - 1]`. If you have `h : k < n`, then `List.mem_range.mpr h` is the
proof of membership. -/
example (k n : ℕ) (h : k < n) : k ∈ List.range n := by
  rw [List.mem_range]
  exact h

/-! ### R26. `obtain ⟨rfl, h₂⟩ := h` for `h : x = a ∧ q` · context and goal: `x` replaces `a` everywhere
`rfl` in a pattern stands for an equation and uses it at once, like `subst`. -/
example {α : Type} (x a : α) (q : Prop) (P : α → Prop) (h : x = a ∧ q) (k : q → P x) : P a := by
  obtain ⟨rfl, h₂⟩ := h
  exact k h₂

/-! ## Taking a generated word apart -/

/-! ### R27. `generalize hs : e = s at h`, then `cases h with` · context, then goal list
`e` gets the name `s`, and `hs` remembers what it was. After that `h : Threes s` can be split by its
constructors; in each case `hs` says what `e` looks like. -/
example (f : ℕ → ℕ) (n : ℕ) (Q : Prop) (h : Threes (f n)) (k3 : f n = 3 → Q)
    (kadd : ∀ a b, Threes a → Threes b → f n = a + b → Q) : Q := by
  generalize hs : f n = s at h
  cases h with | three => ?_ | add a b ha hb => ?_
  · exact k3 hs
  · exact kadd a b ha hb hs

/-! ### R28. `h.symm` for `h : a = b` · context: the equation turned round, `b = a`
Use it where a lemma asks for the equation in the other direction. -/
example {α : Type} (a b : α) (Q : Prop) (h : a = b) (k : b = a → Q) : Q := by
  have h' := h.symm
  exact k h'

/-! ### R29. `(ih x (by omega)).mp h`, `(ih x (by omega)).mpr h` · context: use an `↔` that has premises
First the values, then a proof of each premise, then the direction. Write `_` for a value that Lean can
read off `h`. -/
example (n : ℕ) (R S : ℕ → Prop) (Q : Prop) (ih : ∀ x, x ≤ n → (R x ↔ S x)) (h : R (n - 1))
    (k : S (n - 1) → Q) : Q := by
  have h' := (ih _ (by omega)).mp h
  exact k h'

/-! With two values and two premises: one `_` for each value, then one `(by omega)` for each premise. -/
example (n m : ℕ) (R S : ℕ → ℕ → Prop) (Q : Prop)
    (ih : ∀ x y, 1 ≤ x → x + y ≤ n → (R x y ↔ S x y)) (h1 : 1 ≤ m) (h2 : m + 3 ≤ n) (h : S m 3)
    (k : R m 3 → Q) : Q := by
  have h' := (ih _ _ (by omega) (by omega)).mpr h
  exact k h'

/-! ### R30. `simp [h₁, h₂]` · closes a `Bool` test when you give a fact for each part
It proves the parts `x == x` by itself. -/
example (x : ℕ) (b c : Bool) (h₁ : b = true) (h₂ : c = true) : (x == x && b && c) = true := by
  simp [h₁, h₂]

/-! ## The empty word and the whole word -/

/-! ### R31. `cases h` for an equation that computes to `false = true` · closes the goal -/
example (Q : Prop) (h : (3 == 4) = true) : Q := by
  cases h

/-! ### R32. `exact absurd h₁ h₂` · closes any goal from `h₁ : p` and `h₂ : ¬p`
`s ≠ t` means `¬(s = t)`, so for `h₂ : [] ≠ []` the first argument is `rfl`. -/
example (p Q : Prop) (h₁ : p) (h₂ : ¬p) : Q := by
  exact absurd h₁ h₂

example {α : Type} (Q : Prop) (h : ([] : List α) ≠ []) : Q := by
  exact absurd rfl h

/-! ### R33. `List.drop_zero`, `List.take_length` · goal: leave out nothing, keep everything → the list -/
example {α : Type} (l : List α) (P : List α → Prop) (h : P l) :
    P ((l.drop 0).take l.length) := by
  rw [List.drop_zero]
  rw [List.take_length]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A fact about every sum of threes, by induction on the proof (R1) -/
theorem three_dvd (n : ℕ) (h : Threes n) : 3 ∣ n := by
  induction h with | three => ?_ | add a b ha hb iha ihb => ?_
  · exact dvd_rfl
  · exact dvd_add iha ihb

/-! ### W2. A function with a bound on its steps: R17, R18, R19, R20, R29, R14
`mod2 b m` calls itself with `m - 2`, so `ih` must hold for every `m`. The bound `m ≤ b` says that the
steps are enough. -/
example (b m : ℕ) (h : m ≤ b) : mod2 b m = m % 2 := by
  induction b generalizing m with | zero => ?_ | succ b ih => ?_
  · obtain rfl : m = 0 := by omega
    rfl
  rw [mod2]
  by_cases hm : m ≤ 1
  · rw [if_pos hm]
    omega
  rw [if_neg hm]
  rw [ih (m - 2) (by omega)]
  omega

/-- Is `m` the square of a number greater than 1? Try every `k` below `m`. -/
def isSquare (m : ℕ) : Bool := (List.range m).any fun k => decide (1 < k) && k * k == m

/-! ### W3. A search finds something exactly when there is something to find: R18, R22, R25, R24, R23
The first example is the direction →, the second is ←. -/
example (m : ℕ) (h : isSquare m = true) : ∃ k, k < m ∧ 1 < k ∧ k * k = m := by
  rw [isSquare] at h
  obtain ⟨k, hk, h⟩ := List.any_eq_true.mp h
  rw [List.mem_range] at hk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨k, hk, h⟩

example (m : ℕ) (h : ∃ k, k < m ∧ 1 < k ∧ k * k = m) : isSquare m = true := by
  rw [isSquare]
  obtain ⟨k, hk, h1, h2⟩ := h
  refine List.any_eq_true.mpr ⟨k, List.mem_range.mpr hk, ?_⟩
  simp [h1, h2]

/-- Is the item `x` on the price list `l` at price 0? -/
def free (l : List (ℕ × ℕ)) (x : ℕ) : Bool := l.any fun (a, p) => a == x && p == 0

/-! ### W4. A search through a list of pairs: R18, R22, R24, R26
The test is written with a pattern `(a, p)`. Lean shows it as a `match`; `simp only` evaluates it. -/
example (l : List (ℕ × ℕ)) (x : ℕ) (h : free l x = true) : (x, 0) ∈ l := by
  rw [free] at h
  obtain ⟨⟨a, p⟩, hr, h⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact hr

/-! ### W5. Which sums of threes are of the form `m % 3 + 1`? R27, then a known fact about the parts, R14 -/
example (m : ℕ) (h : Threes (m % 3 + 1)) : m % 3 = 2 := by
  generalize hs : m % 3 + 1 = s at h
  cases h with | three => ?_ | add a b ha hb => ?_
  · omega
  have h₁ := three_dvd a ha
  have h₂ := three_dvd b hb
  omega

/-! ### W6. An equation of lists gives an equation of numbers: R12, R13, R14 -/
example (l r : List ℕ) (h : l ++ r = [7] ++ l.take 5) : r.length ≤ 6 := by
  have hl := congrArg List.length h
  rw [List.length_append, List.length_append, List.length_singleton, List.length_take] at hl
  omega

end H121Guide
