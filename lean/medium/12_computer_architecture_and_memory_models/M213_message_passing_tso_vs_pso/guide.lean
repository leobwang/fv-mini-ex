/- Guide for M213 (Message passing: forbidden under TSO, allowed under PSO).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` and `R` stand for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis named `g`, `g₁`, `g₂`, … in an entry is only there to finish the example.
The entries that need a machine use the guide's own toys, NOT the exercise's two threads:
· a tea room. One guest orders 2 cups. The order waits in the queue `line` until the cook takes it and
  puts that many cups on the counter. A clerk may look at the counter at any time. `Move` is one step.
· a hand of playing cards, a `List Nat`. `Take` removes one card, wherever it is.
Part W: the exercise's proof patterns on those toys.
Assumed: Lean basics up to E033, in particular `structure`, `inductive`, `induction` and `cases`.
-/
import Mathlib.Logic.Relation

namespace M213Guide

/-- Toy state: orders placed so far, orders waiting (oldest first), cups on the counter, and the number
of cups the clerk saw when he last looked. -/
structure Room where
  asked : Nat
  line : List Nat
  cups : Nat
  saw : Nat

/-- Toy start: nothing has happened yet. -/
def opened : Room := { asked := 0, line := [], cups := 0, saw := 0 }

/-- Put `n` cups on the counter. -/
def pour (n : Nat) (c : Room) : Room := { c with cups := n }

/-- Toy steps: the guest orders 2 cups, the cook takes the oldest order, the clerk looks. -/
inductive Move (c : Room) : Room → Prop
  | order (h : c.asked = 0) : Move c { c with line := c.line ++ [2], asked := 1 }
  | cook (n : Nat) (rest : List Nat) (h : c.line = n :: rest) :
      Move c { pour n c with line := rest }
  | look : Move c { c with saw := c.cups }

/-- Second toy: take the first card with number `a` out of a hand. The cards `pre` lie before it. -/
inductive Take (hand : List Nat) : List Nat → Prop
  | take (a : Nat) (pre post : List Nat) (h : hand = pre ++ a :: post) (hpre : ∀ e ∈ pre, e ≠ a) :
      Take hand (pre ++ post)

/-! # Part R · Reference entries -/

/-! ## Every reachable state -/

/-! ### R1. `induction hr with | refl => ?_ | tail _ hs ih => ?_` · goal list: one goal per rule
`Relation.ReflTransGen r a b`: finitely many `r`-steps lead from `a` to `b`. Its two rules are `refl`
(zero steps) and `tail` (a run to `b✝`, then one step `r b✝ c✝`). `ih` is the goal for `b✝`. -/
example {α : Type} (r : α → α → Prop) (P : α → Prop) (a b : α) (g₀ : P a)
    (g : ∀ x y, r x y → P x → P y) (hr : Relation.ReflTransGen r a b) : P b := by
  induction hr with
  | refl => ?_
  | tail _ hs ih => ?_
  · exact g₀
  · exact g _ _ hs ih

/-! ### R2. `simp [d₀]` · closes the invariant at the start: unfolds the start state and evaluates -/
example : (opened.asked = 0 ∧ opened.line = [] ∨ opened.asked = 1 ∧ opened.line = [2]) ∧
    opened.saw ≤ 2 := by
  simp [opened]

/-! ### R3. `cases hs with …` · goal list: one goal per constructor of the step relation
The next state `c'` is replaced by the state the step builds, and the guard enters the context. -/
example (c c' : Room) (P : Room → Prop) (hs : Move c c')
    (g₁ : c.asked = 0 → P { c with line := c.line ++ [2], asked := 1 })
    (g₂ : ∀ n rest, c.line = n :: rest → P { pour n c with line := rest })
    (g₃ : P { c with saw := c.cups }) : P c' := by
  cases hs with
  | order h => ?_
  | cook n rest h => ?_
  | look => ?_
  · exact g₁ h
  · exact g₂ n rest h
  · exact g₃

/-! ### R4. `rcases ih with ⟨h | h | h, h1⟩` · goal list: one goal per alternative of a disjunction
`⟨…, …⟩` takes an `∧` apart, `… | …` an `∨`. Write one `h` per row; `h1` is the part after the rows. -/
example (A B C D G : Prop) (g₁ : A → D → G) (g₂ : B → D → G) (g₃ : C → D → G)
    (ih : (A ∨ B ∨ C) ∧ D) : G := by
  rcases ih with ⟨h | h | h, h1⟩
  · exact g₁ h h1
  · exact g₂ h h1
  · exact g₃ h h1

/-! ### R5. `grind [f]` · closes a goal that follows from the hypotheses and the definition `f`
It compares lists entry by entry, knows that `[]` is not `n :: rest`, evaluates `++` on lists that are
written out and the fields of `{ c with … }`, and picks the alternative of an `∨` goal that holds. -/
example (c : Room) (n : Nat) (rest : List Nat) (h : c.line = n :: rest)
    (hrow : c.asked = 1 ∧ c.line = [2] ∧ c.cups = 0) :
    (pour n c).asked = 1 ∧ rest = [] ∧ (pour n c).cups = 2 := by
  grind [pour]

/-! ### R6. `rw [hb] at h`, then `simp at h` · context: `h` says what left the queue, and what stays -/
example {α : Type} (line rest : List α) (a b n : α) (Q : Prop) (hb : line = [a, b])
    (h : line = n :: rest) (g : a = n ∧ [b] = rest → Q) : Q := by
  rw [hb] at h
  simp at h
  exact g h

/-! If the queue is empty, there is nothing to take: `simp at h` finds the contradiction. -/
example {α : Type} (line rest : List α) (n : α) (Q : Prop) (hb : line = [])
    (h : line = n :: rest) : Q := by
  rw [hb] at h
  simp at h

/-! ## Building one run -/

/-! ### R7. `refine ⟨w, ?_, rfl, rfl⟩` · goal: `∃ c, R c ∧ …equations…` → `R w`
`w` is the witness. Each `rfl` proves one equation about it by computation; `?_` is what is left. -/
example (R : Room → Prop) (g : R { asked := 1, line := [], cups := 2, saw := 0 }) :
    ∃ c, R c ∧ c.cups = 2 ∧ c.saw = 0 := by
  refine ⟨{ asked := 1, line := [], cups := 2, saw := 0 }, ?_, rfl, rfl⟩
  exact g

/-! ### R8. `refine .head h ?_` · goal: a run from `a` → a run from `b`, where `h : r a b` is a step
`.head` is short for
`Relation.ReflTransGen.head : r a b → Relation.ReflTransGen r b c → Relation.ReflTransGen r a c`. -/
example {α : Type} (r : α → α → Prop) (a b c : α) (h : r a b) (g : Relation.ReflTransGen r b c) :
    Relation.ReflTransGen r a c := by
  refine .head h ?_
  exact g

/-! ### R9. `refine .order ?_` · goal: a step → the guard of the constructor you chose
The guard is true by computation, so `rfl` closes it. In one go: `.order rfl`. -/
example (n : Nat) : Move { asked := 0, line := [], cups := n, saw := 0 }
    { asked := 1, line := [2], cups := n, saw := 0 } := by
  refine .order ?_
  rfl

/-! ### R10. `refine .take a pre post ?_ ?_` · goal list: a step that needs data → its two guards
You say which card `a` leaves, and which cards lie before (`pre`) and after it (`post`). The first guard is
`rfl`: putting the pieces together gives the whole hand. `simp` checks the cards of `pre` one by one. In one
go: `.take 8 [3] [5] rfl (by simp)`. -/
example : Take [3, 8, 5] [3, 5] := by
  refine .take 8 [3] [5] ?_ ?_
  · rfl
  · simp

/-! ### R11. `dsimp [d]` · goal: definition `d` unfolded, fields of states and `++` evaluated
Plain `dsimp` does the same when no defined name is left. -/
example (R : Room → Prop) (g : R { asked := 1, line := [2], cups := 0, saw := 0 }) :
    R { opened with line := opened.line ++ [2], asked := 1 } := by
  dsimp [opened]
  exact g

/-! The same after a step that goes through a function such as `pour`. -/
example (R : Room → Prop)
    (g : R { asked := 1, line := [], cups := 2, saw := 0 }) :
    R { pour 2 { asked := 1, line := [2], cups := 0, saw := 0 } with line := [] } := by
  dsimp [pour]
  exact g

/-! ### R12. `exact .refl` · closes a run from a state to itself (zero steps) -/
example {α : Type} (r : α → α → Prop) (a : α) : Relation.ReflTransGen r a a := by
  exact .refl

/-! # Part W · Worked combinations (the tea room and the cards, not the exercise's threads) -/

/-! ### W1. The clerk never sees more than 2 cups: a table of rows as invariant, R1 to R5
`saw ≤ 2` alone is not inductive: `look` copies `cups`, and nothing bounds `cups`. What `cook` puts there
comes from `line`, so the rows say what is in `line`. They list `asked`, `line` and `cups` together:
(0, [], 0), then after `order` (1, [2], 0), then after `cook` (1, [], 2). No step leads to a fourth row. -/
example (c : Room) (hr : Relation.ReflTransGen Move opened c) : c.saw ≤ 2 := by
  have hinv :
      ((c.asked = 0 ∧ c.line = [] ∧ c.cups = 0) ∨
       (c.asked = 1 ∧ c.line = [2] ∧ c.cups = 0) ∨
       (c.asked = 1 ∧ c.line = [] ∧ c.cups = 2)) ∧
      c.saw ≤ 2 := by
    induction hr with
    | refl => simp [opened]
    | tail _ hs ih =>
      cases hs <;> rcases ih with ⟨h | h | h, h1⟩ <;> grind [pour]
  exact hinv.2

/-! ### W2. One goal of W1 by hand: `cook`, in the row where the order is waiting (R11, R6)
`dsimp only [pour]` turns the wall of `let __src := …` into three short equations. R6 then gives `n` and
`rest`: the new state is in the third row. -/
example (c : Room) (n : Nat) (rest : List Nat) (h : c.line = n :: rest)
    (hrow : c.asked = 1 ∧ c.line = [2] ∧ c.cups = 0) :
    { pour n c with line := rest }.asked = 1 ∧ { pour n c with line := rest }.line = [] ∧
      { pour n c with line := rest }.cups = 2 := by
  dsimp only [pour]
  obtain ⟨ha, hb, hc⟩ := hrow
  rw [hb] at h
  simp at h
  obtain ⟨hn, hrest⟩ := h
  exact ⟨ha, hrest, hn.symm⟩

/-! ### W3. Take a card from the middle, then the first one: R7, then R8 with R10 and R11, then R12 -/
example : ∃ l, Relation.ReflTransGen Take [3, 8, 5] l ∧ l.length = 1 ∧ l.sum = 5 := by
  refine ⟨[5], ?_, rfl, rfl⟩
  refine .head (.take 8 [3] [5] rfl (by simp)) ?_
  dsimp
  refine .head (.take 3 [] [5] rfl (by simp)) ?_
  dsimp
  exact .refl

end M213Guide
