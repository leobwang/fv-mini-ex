/- Guide for H122 (Constant propagation for IMP with loops).
Part R: one reference entry per tactic or lemma the exercise needs, stated with typed placeholders. Put
the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A hypothesis
such as `h` in an entry is only there to finish the example; it shows what the goal became.
The entries use small objects that are NOT the exercise's: trees with numbers at the leaves (`Tree`), an
addition `addO` on `Option Nat`, a bound `AllLe` on a function, a function `bump` that adds 1 at one
point, a relation `Climb n m` defined by rules, and a function `runSum` that returns a pair.
Part W: worked combinations on those objects.
Assumed: Lean basics (E001–E033). Core Lean only, no Mathlib.
-/

namespace H122Guide

/-! ## The guide's own objects -/

/-- Binary trees with a number at each leaf. -/
inductive Tree where
  | leaf (n : Nat)
  | node (l r : Tree)

/-- The sum of the numbers at the leaves. -/
def tot : Tree → Nat
  | .leaf n => n
  | .node l r => tot l + tot r

/-- The mirror image: left and right are swapped everywhere. -/
def mirror : Tree → Tree
  | .leaf n => .leaf n
  | .node l r => .node (mirror r) (mirror l)

/-- Addition of two numbers that may be missing. -/
def addO (o o' : Option Nat) : Option Nat :=
  match o, o' with
  | some m, some n => some (m + n)
  | _, _ => none

/-- Every value of `f` is at most `b`. -/
def AllLe (f : Nat → Nat) (b : Nat) : Prop := ∀ k, f k ≤ b

/-- `f` with its value at `k` raised by 1. -/
def bump (f : Nat → Nat) (k : Nat) : Nat → Nat := fun j => if j = k then f j + 1 else f j

/-- `Climb n m`: from the number `n` you can get to `m` by adding even numbers. Three rules. -/
inductive Climb : Nat → Nat → Prop
  | stay {n : Nat} : Climb n n
  | hop {n d m : Nat} : d % 2 = 0 → Climb (n + d) m → Climb n m
  | join {n m k : Nat} : Climb n m → Climb m k → Climb n k

/-- Replace every leaf by the sum of all leaves up to it; also return the last sum. `b` is the sum so far. -/
def runSum : Nat → Tree → Tree × Nat
  | b, .leaf n => (.leaf (b + n), b + n)
  | b, .node l r => (.node (runSum b l).1 (runSum (runSum b l).2 r).1, (runSum (runSum b l).2 r).2)

/-! # Part R · Reference entries -/

/-! ## Induction on an expression, and a `match` or an `if` in the goal -/

/-! ### R1. `induction t with | leaf n => … | node l r ihl ihr => …` · goal list: one goal per
constructor, with an induction hypothesis for every argument that is itself a `Tree` -/
example (P : Tree → Prop) (hl : ∀ n, P (.leaf n)) (hn : ∀ l r, P l → P r → P (.node l r))
    (t : Tree) : P t := by
  induction t with
    | leaf n => ?_
    | node l r ihl ihr => ?_
  exact hl n
  exact hn l r ihl ihr

/-! ### R2. `rfl` · closes an equation whose two sides compute to the same term -/
example (m n : Nat) : tot (.node (.leaf m) (.leaf n)) = tot (.leaf m) + tot (.leaf n) := by
  rfl

/-! ### R3. `simp only [f]` · goal: `f` applied to a constructor → the right side of `f`'s equation.
With `at h ⊢` it works in the hypothesis `h` and in the goal. -/
example (l r : Tree) (P : Nat → Prop) (h : P (tot l + tot r)) : P (tot (.node l r)) := by
  simp only [tot]
  exact h

/-- A lemma can be given too. The step unfolds `tot`, then rewrites with the equation `ha`. -/
example (l r : Tree) (P Q : Nat → Prop) (ha : ∀ m n : Nat, m + n = n + m) (h : P (tot (.node l r)))
    (hq : P (tot r + tot l) → Q (tot r + tot l)) : Q (tot (.node l r)) := by
  simp only [tot, ha (tot l)] at h ⊢
  exact hq h

/-! ### R4. `split` on `match g k with …` · goal list: one goal per arm; each gains the equation that
says which arm was taken. `next n hn => …` names the last unnamed variables and hypotheses. -/
example (g : Nat → Option Nat) (k d : Nat) (f : Nat → Nat) (P : Nat → Prop)
    (h1 : ∀ n, g k = some n → P (f n)) (h2 : g k = none → P d) :
    P (match g k with
      | some n => f n
      | none => d) := by
  split
  · next n hn => exact h1 n hn
  · next hn => exact h2 hn

/-! ### R5. `exact h k hk` · closes the goal with a `∀ … →` fact, applied like a function: first the
variable, then the proof of the premise. `.symm` turns the equation around. -/
example (Q : Nat → Prop) (f g : Nat → Nat) (h : ∀ k, Q k → f k = g k) (k : Nat) (hk : Q k) :
    g k = f k := by
  exact (h k hk).symm

/-! ### R6. `rw [← h]` · goal: the right side of `h` → its left side, here from simple to complicated -/
example (l : Tree) (h : tot (mirror l) = tot l) (P : Nat → Prop) (hP : P (tot (mirror l))) :
    P (tot l) := by
  rw [← h]
  exact hP

/-! ### R7. `split` on a `match` with two arguments and a catch-all arm · goal list: in the first arm one
equation per argument; in the catch-all arm the fact that the first arm does not apply -/
example (g : Nat → Option Nat) (j k d : Nat) (f : Nat → Nat → Nat) (P : Nat → Prop)
    (h1 : ∀ m n, g j = some m → g k = some n → P (f m n)) (h2 : P d) :
    P (match g j, g k with
      | some m, some n => f m n
      | _, _ => d) := by
  split
  · next m n hm hn => exact h1 m n hm hn
  · exact h2

/-! ### R8. `split` on `if c then a else b` · goal list: one goal with `c`, one with `¬c` -/
example {α : Type} (m n : Nat) (a b : α) (P : α → Prop) (ha : m < n → P a) (hb : ¬m < n → P b) :
    P (if m < n then a else b) := by
  split
  · next h => exact ha h
  · next h => exact hb h

/-! ### R9. `decide_eq_true : p → decide p = true`, `decide_eq_false : ¬p → decide p = false` · closes.
`decide p` is the `Bool` that tells whether `p` holds. -/
example (m n : Nat) (h : m < n) : true = decide (m < n) := by
  exact (decide_eq_true h).symm

example (m n : Nat) (h : ¬m < n) : false = decide (m < n) := by
  exact (decide_eq_false h).symm

/-! ## A property of functions, opened at one point -/

/-! ### R10. `intro j` on a definition that is a `∀` · context gains `j`; `intro` unfolds the name itself -/
example (f : Nat → Nat) (b : Nat) (h : ∀ k, f k ≤ b) : AllLe f b := by
  intro j
  exact h j

/-! ### R11. `by_cases hjk : j = k` · goal list: one goal with `hjk : j = k`, one with `hjk : ¬j = k`.
It works for list membership too: `by_cases hk : k ∈ l`. -/
example (P : Nat → Nat → Prop) (heq : ∀ j k, j = k → P j k) (hne : ∀ j k, ¬j = k → P j k)
    (j k : Nat) : P j k := by
  by_cases hjk : j = k
  · exact heq j k hjk
  · exact hne j k hjk

/-! ### R12. `simp only [f, if_pos h] at hv ⊢` · hypothesis `hv` and goal: unfold `f`, keep the `then`
branch (`if_pos : c → (if c then t else e) = t`). `⊢` stands for the goal. -/
example (f : Nat → Nat) (j k v : Nat) (P : Nat → Prop) (hjk : j = k) (hv : bump f k j = v)
    (h : f j + 1 = v → P (f j + 1)) : P (bump f k j) := by
  simp only [bump, if_pos hjk] at hv ⊢
  exact h hv

/-! ### R13. `simp only [f, if_neg h] at hv ⊢` · the same with the `else` branch
(`if_neg : ¬c → (if c then t else e) = e`) -/
example (f : Nat → Nat) (j k v : Nat) (P : Nat → Prop) (hjk : ¬j = k) (hv : bump f k j = v)
    (h : f j = v → P (f j)) : P (bump f k j) := by
  simp only [bump, if_neg hjk] at hv ⊢
  exact h hv

/-! ### R14. `unfold f at h`, then `split at h` · context: `h` shows the `match`; then one goal per arm,
where `h` holds that arm's result -/
example (g : Nat → Option Nat) (j k v : Nat) (G : Prop) (h : addO (g j) (g k) = some v)
    (h1 : ∀ m n, g j = some m → g k = some n → some (m + n) = some v → G) : G := by
  unfold addO at h
  split at h
  · next m n hm hn => exact h1 m n hm hn h
  · contradiction

/-! ### R15. `Option.some.inj` · `some a = some b → a = b` · closes `a = b` -/
example (a b : Nat) (h : some a = some b) : a = b := by
  exact Option.some.inj h

/-! ### R16. `contradiction` · closes any goal when a hypothesis is impossible, such as `none = some v` -/
example (v : Nat) (G : Prop) (h : none = some v) : G := by
  contradiction

/-! ## Induction on a proof made of rules -/

/-! ### R17. `induction h with | stay => … | @hop n d m hd h ih => …` for `h : Climb n m` · goal list: one
goal per rule, with an induction hypothesis for every premise that is itself a `Climb`. After a plain
rule name you name only the premises; after `@rule` you also name its variables. -/
example (P : Nat → Nat → Prop) (hs : ∀ n, P n n)
    (hh : ∀ n d m, d % 2 = 0 → P (n + d) m → P n m) (hj : ∀ n m k, P n m → P m k → P n k)
    {a b : Nat} (h : Climb a b) : P a b := by
  induction h with
    | @stay n => ?_
    | @hop n d m hd h ih => ?_
    | @join n m k h1 h2 ih1 ih2 => ?_
  exact hs n
  exact hh n d m hd ih
  exact hj n m k ih1 ih2

/-! ### R18. `simp only [List.mem_append, not_or] at h` · context: "not in `l₁ ++ l₂`" → two facts.
`List.mem_append : a ∈ s ++ t ↔ a ∈ s ∨ a ∈ t`, `not_or : ¬(p ∨ q) ↔ ¬p ∧ ¬q` -/
example (k : Nat) (l₁ l₂ : List Nat) (G : Prop) (h : k ∉ l₁ ++ l₂)
    (hG : k ∉ l₁ ∧ k ∉ l₂ → G) : G := by
  simp only [List.mem_append, not_or] at h
  exact hG h

/-! ### R19. `simp only [List.mem_singleton] at h` · context: `k ∈ [j]` → `k = j`, also under `¬` -/
example (j k : Nat) (G : Prop) (h : k ∉ [j]) (hG : ¬k = j → G) : G := by
  simp only [List.mem_singleton] at h
  exact hG h

/-! ### R20. `rw [h k hk]` with `h : ∀ k, Q k → f k = g k` · goal: `f k` → `g k` -/
example (Q : Nat → Prop) (f g : Nat → Nat) (P : Nat → Prop) (h : ∀ k, Q k → f k = g k) (k : Nat)
    (hk : Q k) (hP : P (g k)) : P (f k) := by
  rw [h k hk]
  exact hP

/-! ## Either, or; equal functions -/

/-! ### R21. `cases h with | inl ha => … | inr hb => …` for `h : A ∨ B` · goal list: one goal with `A`,
one with `B` -/
example (A B G : Prop) (ha : A → G) (hb : B → G) (h : A ∨ B) : G := by
  cases h with
    | inl a => ?_
    | inr b => ?_
  exact ha a
  exact hb b

/-! ### R22. `rw [h] at hv` · context: the left side of `h` → its right side, in `hv` -/
example (f g : Nat → Option Nat) (k v : Nat) (G : Prop) (h : f k = g k) (hv : f k = some v)
    (hG : g k = some v → G) : G := by
  rw [h] at hv
  exact hG hv

/-! ### R23. `funext k` · goal: an equation of functions → an equation of values at `k` -/
example {α β : Type} (f g : α → β) (h : ∀ k, f k = g k) : f = g := by
  funext k
  exact h k

/-! ## The main induction -/

/-! ### R24. `induction h generalizing b with …` for `h : Climb n m` · goal list; `b` and every hypothesis
about `b` go into the induction hypotheses, which then hold for every `b` -/
example (P Q : Nat → Nat → Prop) (hs : ∀ n b, Q b n → P b n)
    (hh : ∀ n d m, d % 2 = 0 → (∀ b, Q b (n + d) → P b m) → ∀ b, Q b n → P b m)
    (hj : ∀ n m k, (∀ b, Q b n → P b m) → (∀ b, Q b m → P b k) → ∀ b, Q b n → P b k)
    {x y : Nat} (b : Nat) (h : Climb x y) (hb : Q b x) : P b y := by
  induction h generalizing b with
    | @stay n => ?_
    | @hop n d m hd h ih => ?_
    | @join n m k h1 h2 ih1 ih2 => ?_
  exact hs n b hb
  exact hh n d m hd ih b hb
  exact hj n m k ih1 ih2 b hb

/-! ### R25. `rw [h.2]` with `h : (∀ k, …) ∧ (∀ k, f k = g k)` · goal: use one half of an `∧`; Lean finds `k`.
`h.1 k` is the first half at `k`. -/
example (e f g : Nat → Nat) (P : Nat → Prop) (h : (∀ k, e k = k) ∧ (∀ k, f k = g k)) (k : Nat)
    (hP : P (g k)) : P (f k) := by
  rw [h.2]
  exact hP

/-! ### R26. `refine ⟨.hop ?_ h, hq⟩` · goal: `Climb n m ∧ Q`, built with the rule `hop`; the hole `?_`
is the premise that is still to prove. `.hop` is short for `Climb.hop`. -/
example (n d m : Nat) (Q : Prop) (hd : d % 2 = 0) (h : Climb (n + d) m) (hq : Q) :
    Climb n m ∧ Q := by
  refine ⟨.hop ?_ h, hq⟩
  exact hd

/-! ### R27. `have ⟨r, a⟩ := ih _ hb` · context: both halves of the hypothesis `ih`, used at the `b` that
`hb` is about (`_`: Lean finds it) -/
example (P Q R : Nat → Prop) (G : Prop) (ih : ∀ b, Q b → P b ∧ R b) (c : Nat) (hb : Q (c + 1))
    (hG : P (c + 1) → R (c + 1) → G) : G := by
  have ⟨r, a⟩ := ih _ hb
  exact hG r a

/-! ### R28. `.inl a`, `.inr b` · a proof of `A ∨ B` from one of the two; here as an argument of a lemma -/
example (A B G : Prop) (h : A ∨ B → G) (a : A) : G := by
  exact h (.inl a)

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Induction on a tree, rewriting the right side towards the left: R1, R2, R3, R6 -/
example (t : Tree) : tot (mirror t) = tot t := by
  induction t with
  | leaf n => rfl
  | node l r ihl ihr =>
    simp only [mirror, tot]
    rw [← ihl, ← ihr]
    exact Nat.add_comm _ _

/-- The `node` case alone, to see its states one by one. -/
example (l r : Tree) (ihl : tot (mirror l) = tot l) (ihr : tot (mirror r) = tot r) :
    tot (mirror (.node l r)) = tot (.node l r) := by
  simp only [mirror, tot]
  rw [← ihl, ← ihr]
  exact Nat.add_comm _ _

/-! ### W2. One changed point: R10, R11, then R12 in one case and R13 in the other -/
example (f : Nat → Nat) (b k : Nat) (h : AllLe f b) : AllLe (bump f k) (b + 1) := by
  intro j
  by_cases hjk : j = k
  -- the first goal, `j = k`
  simp only [bump, if_pos hjk]
  exact Nat.succ_le_succ (h j)
  -- the second goal, `¬j = k`
  simp only [bump, if_neg hjk]
  exact Nat.le_succ_of_le (h j)

/-! ### W3. What a result says about the arguments: R14, then R15 and R16 -/
example (g : Nat → Option Nat) (j k v : Nat) (h : addO (g j) (g k) = some v) :
    ∃ m n, g j = some m ∧ g k = some n ∧ m + n = v := by
  unfold addO at h
  split at h
  · next m n hm hn => exact ⟨m, n, hm, hn, Option.some.inj h⟩
  · contradiction

/-! ### W4. A fact about every `Climb`, by induction on its rules: R17 -/
example {a b : Nat} (h : Climb a b) : a ≤ b := by
  induction h with
  | stay => exact Nat.le_refl _
  | hop _ _ ih => exact Nat.le_trans (Nat.le_add_right _ _) ih
  | join _ _ ih1 ih2 => exact Nat.le_trans ih1 ih2

/-! ### W5. The same climb, started 10 higher: R24, and R26 to build the new one
In `hop` the start moves from `n` to `n + d`, so the hypothesis is needed at `b + d` and not at `b`. -/
example {x y : Nat} (b : Nat) (h : Climb x y) (hb : b = x + 10) : Climb b (y + 10) := by
  induction h generalizing b with
  | stay => rw [hb]; exact .stay
  | @hop n d m hd _ ih =>
    refine .hop (d := d) hd ?_
    exact ih (b + d) (by omega)
  | join _ _ ih1 ih2 => exact .join (ih1 b hb) (ih2 _ rfl)

/-! ### W6. A function that returns a pair, and hands the second component on: R1, R3, `rw` -/
example (t : Tree) (b : Nat) : (runSum b t).2 = b + tot t := by
  induction t generalizing b with
  | leaf n => rfl
  | node l r ihl ihr =>
    simp only [runSum, tot]
    rw [ihr, ihl]
    exact Nat.add_assoc _ _ _

/-- The `node` case alone, to see its states one by one. -/
example (l r : Tree) (ihl : ∀ b, (runSum b l).2 = b + tot l) (ihr : ∀ b, (runSum b r).2 = b + tot r)
    (b : Nat) : (runSum b (.node l r)).2 = b + tot (.node l r) := by
  simp only [runSum, tot]
  rw [ihr]
  rw [ihl]
  exact Nat.add_assoc _ _ _

end H122Guide
