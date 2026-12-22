/- Guide for M202 (Constant propagation through straight-line code).
Part R: one reference entry per tactic or lemma the exercise needs, stated with typed placeholders. Put
the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A hypothesis
such as `h` in an entry is only there to finish the example; it shows what the goal became.
The entries use small objects that are NOT the exercise's: trees with numbers at the leaves (`Tree`, their
sum `tot`, their mirror image `mirror`), a partial addition `addO` on `Option Nat`, a bound `AllLe` on a
function, a function `bump` that adds 1 at one point, and a list function `go` that carries a counter.
Part W: worked combinations on those objects.
Assumed: Lean basics (E001–E033). Core Lean only, no Mathlib.
-/

namespace M202Guide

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

/-- Walk through a list with a counter `c`; an element read at an odd count is replaced by 0. -/
def go : Nat → List Nat → List Nat
  | _, [] => []
  | c, x :: l => (if c % 2 = 1 then 0 else x) :: go (c + 2) l

/-! # Part R · Reference entries -/

/-! ## Induction on an expression, and a `match` in the goal -/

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

/-! ### R3. `simp only [f]` · goal: `f` applied to a constructor → the right side of `f`'s equation -/
example (l r : Tree) (P : Nat → Prop) (h : P (tot l + tot r)) : P (tot (.node l r)) := by
  simp only [tot]
  exact h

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

/-- The goal need not show the equation literally: `tot (.leaf (g k))` computes to `g k`. -/
example (Q : Nat → Prop) (f g : Nat → Nat) (h : ∀ k, Q k → f k = g k) (k : Nat) (hk : Q k) :
    tot (.leaf (g k)) = f k := by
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

/-! ## A property of functions, opened at one point -/

/-! ### R8. `intro j` on a definition that is a `∀` · context gains `j`; `intro` unfolds the name itself -/
example (f : Nat → Nat) (b : Nat) (h : ∀ k, f k ≤ b) : AllLe f b := by
  intro j
  exact h j

/-! ### R9. `by_cases hjk : j = k` · goal list: one goal with `hjk : j = k`, one with `hjk : ¬j = k` -/
example (P : Nat → Nat → Prop) (heq : ∀ j k, j = k → P j k) (hne : ∀ j k, ¬j = k → P j k)
    (j k : Nat) : P j k := by
  by_cases hjk : j = k
  · exact heq j k hjk
  · exact hne j k hjk

/-! ### R10. `simp only [f, if_pos h] at hv ⊢` · hypothesis `hv` and goal: unfold `f`, keep the `then`
branch (`if_pos : c → (if c then t else e) = t`). `⊢` stands for the goal. -/
example (f : Nat → Nat) (j k v : Nat) (P : Nat → Prop) (hjk : j = k) (hv : bump f k j = v)
    (h : f j + 1 = v → P (f j + 1)) : P (bump f k j) := by
  simp only [bump, if_pos hjk] at hv ⊢
  exact h hv

/-! ### R11. `simp only [f, if_neg h] at hv ⊢` · the same with the `else` branch
(`if_neg : ¬c → (if c then t else e) = e`) -/
example (f : Nat → Nat) (j k v : Nat) (P : Nat → Prop) (hjk : ¬j = k) (hv : bump f k j = v)
    (h : f j = v → P (f j)) : P (bump f k j) := by
  simp only [bump, if_neg hjk] at hv ⊢
  exact h hv

/-! ## A `match` in a hypothesis -/

/-! ### R12. `unfold f at h`, then `split at h` · context: `h` shows the `match`; then one goal per arm,
where `h` holds that arm's result -/
example (g : Nat → Option Nat) (j k v : Nat) (G : Prop) (h : addO (g j) (g k) = some v)
    (h1 : ∀ m n, g j = some m → g k = some n → some (m + n) = some v → G) : G := by
  unfold addO at h
  split at h
  · next m n hm hn => exact h1 m n hm hn h
  · contradiction

/-! ### R13. `Option.some.inj` · `some a = some b → a = b` · closes `a = b` -/
example (a b : Nat) (h : some a = some b) : a = b := by
  exact Option.some.inj h

/-- Again the goal may only compute to `a = b`. -/
example (a b : Nat) (h : some a = some b) : tot (.leaf a) = b := by
  exact Option.some.inj h

/-! ### R14. `contradiction` · closes any goal when a hypothesis is impossible, such as `none = some v`,
also when the left side only computes to `none` -/
example (v : Nat) (G : Prop) (h : none = some v) : G := by
  contradiction

example (k v : Nat) (G : Prop) (h : (fun _ => none) k = some v) : G := by
  contradiction

/-! ## Induction on a list while something else changes -/

/-! ### R15. `induction l generalizing b with …` · goal list; `b` and every hypothesis about `b` go into
the induction hypothesis: `ih : ∀ b, Q b → P l b` holds for every `b` with `Q b` -/
example {α β : Type} (Q : β → Prop) (P : List α → β → Prop) (hnil : ∀ b, P [] b)
    (hcons : ∀ x l, (∀ b, Q b → P l b) → ∀ b, Q b → P (x :: l) b)
    (l : List α) (b : β) (hb : Q b) : P l b := by
  induction l generalizing b with
    | nil => ?_
    | cons x l ih => ?_
  exact hnil b
  exact hcons x l ih b hb

/-! ### R16. `obtain ⟨x, a⟩ := xa` · context: a pair `xa : α × β` → its two components -/
example {α β : Type} (P : α × β → Prop) (h : ∀ x a, P (x, a)) (xa : α × β) : P xa := by
  obtain ⟨x, a⟩ := xa
  exact h x a

/-! ### R17. `apply h` with `h : ∀ b, Q b → P b` · goal: `P c` → the premise `Q c`; Lean finds `b := c`.
With a proof `hc : Q c` at hand, `exact h _ hc` closes the goal in one step. -/
example {β : Type} (P Q : β → Prop) (h : ∀ b, Q b → P b) (c : β) (hc : Q c) : P c := by
  apply h
  exact hc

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

/-! ### W2. One changed point: R8, R9, then R10 in one case and R11 in the other -/
example (f : Nat → Nat) (b k : Nat) (h : AllLe f b) : AllLe (bump f k) (b + 1) := by
  intro j
  by_cases hjk : j = k
  -- the first goal, `j = k`
  simp only [bump, if_pos hjk]
  exact Nat.succ_le_succ (h j)
  -- the second goal, `¬j = k`
  simp only [bump, if_neg hjk]
  exact Nat.le_succ_of_le (h j)

/-! ### W3. What a result says about the arguments: R12, then R13 and R14 -/
example (g : Nat → Option Nat) (j k v : Nat) (h : addO (g j) (g k) = some v) :
    ∃ m n, g j = some m ∧ g k = some n ∧ m + n = v := by
  unfold addO at h
  split at h
  · next m n hm hn => exact ⟨m, n, hm, hn, Option.some.inj h⟩
  · contradiction

/-! ### W4. A statement about one start value, from a lemma about all good ones: R15, then R17
An induction on `go 0 l = l` itself gets stuck: the tail is read with the counter `2`. The lemma says
which counters are good (the even ones), and the theorem is its case `c = 0`. -/
theorem go_even (l : List Nat) (c : Nat) (hc : c % 2 = 0) : go c l = l := by
  induction l generalizing c with
  | nil => rfl
  | cons x l ih =>
    simp only [go]
    rw [if_neg (by omega), ih (c + 2) (by omega)]

example (l : List Nat) : go 0 l = l := by
  apply go_even
  rfl

end M202Guide
