/- Guide for H234 (Next-event time advance agrees with fixed-tick simulation).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal" and `G` for any goal. A hypothesis `g` or `h…` that is used in the
last line is only there to finish the example; it shows what the state became.
Part W: worked combinations on objects that are NOT the exercise's (counting votes, a counter, numbers in a list).
Assumed: Lean basics.
-/
import Mathlib

namespace H234Guide

/-! # Part R · Reference entries -/

/-! ## Lists: induction, sorted lists, one step of a definition -/

/-! ### R1. `induction xs with` · goal list: one goal for `[]`, one for `x :: xs` with an IH
Written as in the first example. The second one shows the two goals one at a time. -/
example {α : Type} (P : List α → Prop) (h0 : P []) (hs : ∀ x xs, P xs → P (x :: xs)) (xs : List α) :
    P xs := by
  induction xs with
  | nil => exact h0
  | cons x xs ih => exact hs x xs ih

example {α : Type} (P : List α → Prop) (h0 : P []) (hs : ∀ x xs, P xs → P (x :: xs)) (xs : List α) :
    P xs := by
  induction xs
  exact h0
  rename_i x xs ih
  exact hs x xs ih

/-! ### R2. `unfold D at h`, `rw [List.pairwise_cons] at h` · context: a sorted `a :: l` → head and tail facts -/
def Up (l : List ℕ) : Prop := l.Pairwise fun a b => a < b
example (a : ℕ) (l : List ℕ) (G : Prop)
    (g : (∀ b ∈ l, a < b) ∧ (l.Pairwise fun a b => a < b) → G) (h : Up (a :: l)) : G := by
  unfold Up at h
  rw [List.pairwise_cons] at h
  exact g h

/-! ### R3. `obtain ⟨…⟩ := h` · context: a conjunction, a pair or an `∃` → its parts
`_` drops a part that you do not need. -/
example (A B G : Prop) (g : A → B → G) (h : A ∧ B) : G := by
  obtain ⟨h1, h2⟩ := h
  exact g h1 h2

example {α β : Type} (P : α × β → Prop) (h : ∀ a b, P (a, b)) (p : α × β) : P p := by
  obtain ⟨a, b⟩ := p
  exact h a b

example (Q : ℕ → Prop) (G : Prop) (g : ∀ k, Q k → G) (h : ∃ k, Q k) : G := by
  obtain ⟨k, hk⟩ := h
  exact g k hk

/-! ### R4. `rw [f]` for a function defined by cases · goal: one call → the right side of its equation
The argument must already have the shape of an equation: `a :: l`, not a variable `l`. -/
def evens : List ℕ → List ℕ
  | [] => []
  | a :: l => if a % 2 = 0 then a :: evens l else evens l
example (a : ℕ) (l : List ℕ) (P : List ℕ → Prop)
    (h : P (if a % 2 = 0 then a :: evens l else evens l)) : P (evens (a :: l)) := by
  rw [evens]
  exact h

/-! ## `if … then … else …` -/

/-! ### R5. `split` · goal list: one goal per branch of an `if` in the goal
The test, or its negation, enters the context without a usable name. -/
example {α : Type} (c : Prop) [Decidable c] (a b : α) (P : α → Prop) (h1 : c → P a)
    (h2 : ¬c → P b) : P (if c then a else b) := by
  split
  exact h1 ‹c›
  exact h2 ‹¬c›

/-! ### R6. `by_cases hc : c` · goal list: the same goal twice, once with `hc : c`, once with `hc : ¬c` -/
example (c G : Prop) (g1 : c → G) (g2 : ¬c → G) : G := by
  by_cases hc : c
  exact g1 hc
  exact g2 hc

/-! ### R7. `rw [if_pos hc]`, `rw [if_neg hc]` · an `if` whose test is known → its branch
`rw [if_neg (by omega)]` proves the negated test on the spot. Also `at h`. -/
example {α : Type} (c : Prop) [Decidable c] (a b : α) (P : α → Prop) (h : P a) (hc : c) :
    P (if c then a else b) := by
  rw [if_pos hc]
  exact h

example {α : Type} (c : Prop) [Decidable c] (a b : α) (P : α → Prop) (h : P b) (hc : ¬c) :
    P (if c then a else b) := by
  rw [if_neg hc]
  exact h

/-! ## Facts about all members, and arithmetic -/

/-! ### R8. `rw [List.forall_mem_cons]` · a fact about all of `a :: l` → the head's and the tail's facts
Here on a hypothesis, then on the goal. -/
example {α : Type} (Q : α → Prop) (a : α) (l : List α) (G : Prop) (g : (Q a ∧ ∀ x ∈ l, Q x) → G)
    (h : ∀ x ∈ a :: l, Q x) : G := by
  rw [List.forall_mem_cons] at h
  exact g h

example {α : Type} (Q : α → Prop) (a : α) (l : List α) (h1 : Q a) (h2 : ∀ x ∈ l, Q x) :
    ∀ x ∈ a :: l, Q x := by
  rw [List.forall_mem_cons]
  exact ⟨h1, h2⟩

/-! ### R9. `omega` · closes linear `=`, `≠`, `≤`, `<` goals over `ℕ` and `ℤ`, from the context -/
example (p : ℕ × ℕ) (a b : ℕ) (h1 : a < p.1) (h2 : p.1 ≤ b) : ¬b = a := by
  omega

/-! ## Induction for every value of another variable -/

/-! ### R10. `induction xs generalizing b with` · the IH holds for EVERY `b`
Hypotheses about `b` move into the IH as premises. -/
example {α : Type} (P : List α → ℕ → Prop) (h0 : ∀ b, P [] b)
    (hs : ∀ x xs, (∀ b, P xs b) → ∀ b, P (x :: xs) b) (xs : List α) (b : ℕ) : P xs b := by
  induction xs generalizing b
  exact h0 _
  rename_i x xs ih
  exact hs x xs ih b

/-! ### R11. `List.append_nil`, `List.append_assoc` · goal: `++` with `[]`, and where the brackets are
`xs ++ ys ++ zs` is `(xs ++ ys) ++ zs`. In the third example a definition hides the `[]`: `rw` does not find it,
but the term is accepted, because `evens []` is `[]` by definition. -/
example {α : Type} (xs : List α) (P : List α → Prop) (h : P xs) : P (xs ++ []) := by
  rw [List.append_nil]
  exact h

example {α : Type} (xs ys zs : List α) (P : List α → Prop) (h : P (xs ++ ys ++ zs)) :
    P (xs ++ (ys ++ zs)) := by
  rw [← List.append_assoc]
  exact h

example (xs : List ℕ) : xs = xs ++ evens [] := by
  exact (List.append_nil _).symm

/-! ### R12. `rfl`, `exact h`, `change T` · equal by unfolding definitions and computing
`rfl` closes an equation of that kind, `exact h` accepts an `h` that differs from the goal only in that way,
and `change T` shows the goal as `T`; `change T at h` does it to `h`. A `foldl` over `x :: xs` is the `foldl` over `xs` one step later. -/
def addAll (a : ℕ) (xs : List ℕ) : ℕ := xs.foldl (fun s x => s + x) a
example (a x : ℕ) (xs : List ℕ) (P : ℕ → Prop) (h : P (addAll (a + x) xs)) :
    P (addAll a (x :: xs)) := by
  change P (addAll (a + x) xs)
  exact h

example (a b c : ℕ) (G : Prop) (g : a = c → G) (h : (a, b).1 = c) : G := by
  change a = c at h
  exact g h

example {α : Type} (x : α) (xs ys : List α) : x :: (xs ++ ys) = (x :: xs) ++ ys := by
  rfl

/-! ### R13. `rcases h with rfl | h` · goal list: one goal per side of `∨`; `rfl` uses the equation at once -/
example (s a : ℕ) (B : Prop) (P : ℕ → Prop) (g1 : P (a + 1)) (g2 : B → P s) (h : s = a + 1 ∨ B) :
    P s := by
  rcases h with rfl | h
  exact g1
  exact g2 h

/-! ### R14. `have h := ih c hc` · context gains the IH at a value `c` that you choose -/
example (A B : ℕ → Prop) (c : ℕ) (G : Prop) (g : B c → G) (ih : ∀ b, A b → B b) (hc : A c) : G := by
  have h := ih c hc
  exact g h

/-! ## Changing a function at one place -/

/-! ### R15. `rw [Function.update_apply]` · goal: `Function.update f a v b` → `if b = a then v else f b`
`Function.update f a v` is `f` with the value at `a` replaced by `v`. The test is `b = a`, in this order. -/
example {β : Type} (f : ℕ → β) (a b : ℕ) (v : β) (P : β → Prop) (h : P (if b = a then v else f b)) :
    P (Function.update f a v b) := by
  rw [Function.update_apply]
  exact h

/-! ### R16. `subst h` · context: uses `h : e = b` for a variable `b`: replaces `b` by `e` everywhere -/
example (a b : ℕ) (P : ℕ → Prop) (g : P (a + 1)) (h : a + 1 = b) : P b := by
  subst h
  exact g

/-! ## Contradictions -/

/-! ### R17. `by_contra h` · goal `A` → `False`, and the context gains `h : ¬A` -/
example (A : Prop) (g : ¬A → False) : A := by
  by_contra h
  exact g h

/-! ### R18. `List.mem_map_of_mem`, `List.mem_filter` · membership in a filtered and mapped list
`decide_eq_true` turns a proof of `c` into `decide c = true`, the form in which `filter` stores its test. -/
example {α β : Type} (f : α → β) (x : α) (l : List α) (h : x ∈ l) : f x ∈ l.map f := by
  apply List.mem_map_of_mem
  exact h

example (p : ℕ × ℕ) (l : List (ℕ × ℕ)) (h1 : p ∈ l) (h2 : p.2 = 7) :
    p ∈ l.filter fun y => y.2 = 7 := by
  rw [List.mem_filter]
  exact ⟨h1, decide_eq_true h2⟩

/-! ### R19. `cases h` · closes the goal when no constructor fits `h`: `x ∈ []`, or `[] = x :: xs`
In the third example a definition hides the `[]`: `evens []` is `[]` by definition, and `cases` unfolds it. -/
example {α : Type} (x : α) (G : Prop) (h : x ∈ ([] : List α)) : G := by
  cases h

example {α : Type} (x : α) (xs : List α) (G : Prop) (h : [] = x :: xs) : G := by
  cases h

example (x : ℕ) (xs : List ℕ) (G : Prop) (h : evens [] = x :: xs) : G := by
  cases h

/-! ### R20. `cases l with` · goal list: one goal for `[]`, one for `x :: l`; no IH
Written as in the first example. The second one shows the two goals one at a time. -/
example {α : Type} (P : List α → Prop) (h0 : P []) (hs : ∀ x l, P (x :: l)) (l : List α) : P l := by
  cases l with
  | nil => exact h0
  | cons x l => exact hs x l

example {α : Type} (P : List α → Prop) (h0 : P []) (hs : ∀ x l, P (x :: l)) (l : List α) : P l := by
  cases l
  exact h0
  exact hs _ _

/-! ### R21. `List.cons.inj` · `x :: xs = y :: ys` → `x = y` and `xs = ys` -/
example {α : Type} (x y : α) (xs ys : List α) (G : Prop) (g : x = y → xs = ys → G)
    (h : x :: xs = y :: ys) : G := by
  obtain ⟨h1, h2⟩ := List.cons.inj h
  exact g h1 h2

/-! ## Counting steps -/

/-! ### R22. `rw [Function.iterate_add_apply]` · goal: `f^[m + n] x` → `f^[m] (f^[n] x)`
`f^[n] x` is `f` applied `n` times to `x`. The SECOND summand counts the steps that come first.
One step more is also one step at the start: `f^[n + 1] x = f^[n] (f x)`, by definition. -/
example {α : Type} (f : α → α) (m n : ℕ) (x : α) (P : α → Prop) (h : P (f^[m] (f^[n] x))) :
    P (f^[m + n] x) := by
  rw [Function.iterate_add_apply]
  exact h

example {α : Type} (f : α → α) (n : ℕ) (x : α) : f^[n + 1] x = f^[n] (f x) := by
  rfl

/-! ### R23. `Nat.zero_le n`, `le_rfl`, `h.le` · small proofs of `0 ≤ n`, `n ≤ n`, and `a ≤ b` from `h : a < b` -/
example (a b n : ℕ) (h : a < b) : 0 ≤ n ∧ n ≤ n ∧ a ≤ b := by
  exact ⟨Nat.zero_le n, le_rfl, h.le⟩

/-! ### R24. `refine ⟨a, ?_⟩` · goal: give some parts now, prove each `?_` next
For `∃ k, Q k` the first part is the witness. For `A ∧ B` the parts are proofs. For a part `∀ x ∈ l, Q x`, write
`fun x hx => ?_`: it names the member `x` and the fact `hx : x ∈ l`. -/
example (Q : ℕ → Prop) (a : ℕ) (h : Q a) : ∃ k, Q k := by
  refine ⟨a, ?_⟩
  exact h

example (A : Prop) (Q : ℕ → Prop) (l : List ℕ) (ha : A) (h : ∀ x ∈ l, Q x) : A ∧ ∀ x ∈ l, Q x := by
  refine ⟨ha, fun x hx => ?_⟩
  exact h x hx

/-! ### R25. `have key : T := by …` · prove a STRONGER statement `T` first, then read the goal off it
Do the induction inside the proof of `key`. Its IH is then the stronger statement. -/
example (A B : ℕ → Prop) (n : ℕ) (h : ∀ n, A n ∧ B n) : A n := by
  have key : A n ∧ B n := h n
  exact key.1

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A fold that updates a function: R10, R14, R15, R6, R16, R7
`tally c xs` adds one vote for each entry of `xs` to the counts `c`. -/
def tally (c : ℕ → ℕ) (xs : List ℕ) : ℕ → ℕ :=
  xs.foldl (fun c x => Function.update c x (c x + 1)) c
example (c : ℕ → ℕ) (xs : List ℕ) (n : ℕ) : c n ≤ tally c xs n := by
  induction xs generalizing c
  exact le_rfl
  rename_i x xs ih
  have h := ih (Function.update c x (c x + 1))
  rw [Function.update_apply] at h
  change c n ≤ tally (Function.update c x (c x + 1)) xs n
  by_cases hn : n = x
  · rw [if_pos hn] at h
    subst hn
    omega
  · rw [if_neg hn] at h
    exact h

/-! ### W2. Strengthen before an induction on time, and add up step counts: R25, R24, R3, R22
`bump` adds the second number to the first. The claim about the first number alone cannot be proved by
induction: its IH does not say what the second number is. -/
def bump (p : ℕ × ℕ) : ℕ × ℕ := (p.1 + p.2, p.2)
example (T : ℕ) : ∃ k, (bump^[k] (0, 1)).1 = 2 * T := by
  have key : ∃ k, bump^[k] (0, 1) = (2 * T, 1) := by
    induction T with
    | zero => exact ⟨0, rfl⟩
    | succ T ih =>
      obtain ⟨k, hk⟩ := ih
      refine ⟨2 + k, ?_⟩
      rw [Function.iterate_add_apply, hk]
      rfl
  obtain ⟨k, hk⟩ := key
  refine ⟨k, ?_⟩
  rw [hk]

/-! ### W3. An empty filter says something about every member: R17, R18, R19 -/
example (l : List ℕ) (h : (l.filter fun y => y = 3) = []) (x : ℕ) (hx : x ∈ l) : x ≠ 3 := by
  by_contra h3
  have hm : x ∈ l.filter fun y => y = 3 := List.mem_filter.2 ⟨hx, decide_eq_true h3⟩
  rw [h] at hm
  cases hm

end H234Guide
