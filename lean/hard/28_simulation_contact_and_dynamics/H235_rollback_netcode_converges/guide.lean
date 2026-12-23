/- Guide for H235 (Rollback netcode converges to the authoritative simulation).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` or `Q` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` or `g` in an entry is only there to finish the example; it shows what the goal or the
context became. Entries that need a concrete definition use a toy: a climber who moves the base camp.
Part W: worked combinations on that toy (NOT the exercise's client).
Assumed: Lean basics.
-/
import Mathlib

namespace H235Guide

/-- Toy state: `camp` is the height of the base camp, `stops` are the heights of the stops made
above it, oldest first. -/
structure Climb where
  camp : ℕ
  stops : List ℕ

/-- Where the climber is: at the last stop, or in the camp if there is none. -/
def Climb.height (c : Climb) : ℕ :=
  match c.stops.getLast? with
  | none => c.camp
  | some x => x

/-- What a climber can do. `up`: make a new stop, `d` above the current height. `move`: move the camp
up to the oldest stop, which is then no longer a stop. -/
inductive Can : Climb → Prop
  | start : Can ⟨0, []⟩
  | up (c : Climb) (d : ℕ) (h : Can c) : Can { c with stops := c.stops ++ [c.height + d] }
  | move (m x : ℕ) (l : List ℕ) (h : Can ⟨m, x :: l⟩) : Can ⟨x, l⟩

/-- The heights in `l` never go down, starting from height `m`. The recursive call compares the next
stop with `x`, no longer with `m`. -/
def Up (m : ℕ) (l : List ℕ) : Prop :=
  match l with
  | [] => True
  | x :: l => m ≤ x ∧ Up x l

/-- `n` stops, each 3 higher than the one before, starting from height `m`. -/
def up3 : ℕ → ℕ → List ℕ
  | _, 0 => []
  | m, n + 1 => (m + 3) :: up3 (m + 3) n

/-- The powers of 3. -/
def pow3 : ℕ → ℕ
  | 0 => 1
  | k + 1 => pow3 k * 3

/-! # Part R · Reference entries -/

/-! ## Taking hypotheses apart -/

/-! ### R1. `induction hr with | …` · goal → one goal per rule of an inductive predicate
Each rule that starts from an older state gets an induction hypothesis (IH) about that state. -/
example (Q : Climb → Prop) (c : Climb) (hr : Can c) (h1 : Q ⟨0, []⟩)
    (h2 : ∀ c d, Q c → Q { c with stops := c.stops ++ [c.height + d] })
    (h3 : ∀ m x l, Q ⟨m, x :: l⟩ → Q ⟨x, l⟩) : Q c := by
  induction hr
  case start => exact h1
  case up c d h ih => exact h2 c d ih
  case move m x l h ih => exact h3 m x l ih

/-! ### R2. `obtain ⟨h1, h2⟩ := h` · context: a fact that unfolds to `A ∧ B` → its two parts
Lean unfolds a definition here by itself; `Up m (x :: l)` is `m ≤ x ∧ Up x l`. -/
example (m x : ℕ) (l : List ℕ) (G : Prop) (g : m ≤ x → Up x l → G) (h : Up m (x :: l)) : G := by
  obtain ⟨h1, h2⟩ := h
  exact g h1 h2

/-! ### R3. `obtain ⟨m, l⟩ := c` · context and goal: a structure variable → its fields as variables -/
example (Q : Climb → Prop) (c : Climb) (h : ∀ m l, Q ⟨m, l⟩) : Q c := by
  obtain ⟨m, l⟩ := c
  exact h m l

/-! ### R4. `dsimp only at h` · context: a field of a state that is written out → its value -/
example (m : ℕ) (l : List ℕ) (Q : List ℕ → Prop) (G : Prop) (g : Q l → G)
    (h : Q (Climb.mk m l).stops) : G := by
  dsimp only at h
  exact g h

/-! ## Unfolding and rewriting -/

/-! ### R5. `refine ⟨h1, ?_⟩` · goal: a claim that unfolds to `A ∧ B`, with `A` known → `B`
`trivial` closes `Up m []`, which unfolds to `True`. `rfl` can stand for a part that holds by
computation. -/
example (m x : ℕ) (l : List ℕ) (h1 : m ≤ x) (h2 : Up x l) : Up m (x :: l) := by
  refine ⟨h1, ?_⟩
  exact h2

example (m : ℕ) : Up m [] := by
  trivial

/-! ### R6. `simp only [D]` · goal: a defined name → its body; the `match` stays if its value is not known -/
example (m x : ℕ) (l : List ℕ) (P : ℕ → Prop)
    (h : P (match (x :: l).getLast? with | none => m | some y => y)) :
    P (Climb.mk m (x :: l)).height := by
  simp only [Climb.height]
  exact h

/-! With an equation `h0 : c.stops = []` and `List.getLast?_nil : [].getLast? = none` in the list, the
value is known, and the `match` becomes its branch. -/
example (c : Climb) (P : ℕ → Prop) (h0 : c.stops = []) (h : P c.camp) : P c.height := by
  simp only [Climb.height, h0, List.getLast?_nil]
  exact h

/-! ### R7. `rw [f]` · goal: a recursive function at `k + 1` → the right side of that equation -/
example (k : ℕ) (P : ℕ → Prop) (h : P (pow3 k * 3)) : P (pow3 (k + 1)) := by
  rw [pow3]
  exact h

/-! ### R8. `rw [← h]` · goal: the RIGHT side of the equation `h` → its left side -/
example {α : Type} (a b : α) (P : α → Prop) (h : a = b) (g : P a) : P b := by
  rw [← h]
  exact g

/-! ## Cases -/

/-! ### R9. `cases l with | nil => … | cons x l => …` · goal → one goal per shape of the list -/
example {α : Type} (P : List α → Prop) (l : List α) (h1 : P []) (h2 : ∀ x l, P (x :: l)) : P l := by
  cases l
  case nil => exact h1
  case cons x l => exact h2 x l

/-! ### R10. `cases e with | none => … | some q => …` · goal → one goal per value of an `Option` `e`
`e` need not be a variable: each copy of `l.getLast?` in the goal is replaced. -/
example {α : Type} (l : List α) (P : Option α → Prop) (h1 : P none) (h2 : ∀ q, P (some q)) :
    P l.getLast? := by
  cases l.getLast?
  case none => exact h1
  case some q => exact h2 q

/-! ### R11. `split` · goal: `if A then u else v` → a goal for `u` with `A`, a goal for `v` with `¬A`
Lean makes up the name of the new fact; `rename_i hA` renames it. -/
example {β : Type} (A : Prop) [Decidable A] (u v : β) (P : β → Prop) (h1 : A → P u)
    (h2 : ¬A → P v) : P (if A then u else v) := by
  split
  · rename_i hA
    exact h1 hA
  · rename_i hA
    exact h2 hA

/-! ## Induction with a changing start -/

/-! ### R12. `induction l generalizing m with | nil => … | cons x l ih => …` · goal → two goals
`generalizing m` makes the IH hold for EVERY `m`, not only for the one you started with. -/
example (Q : ℕ → List ℕ → Prop) (m : ℕ) (l : List ℕ) (h1 : ∀ m, Q m [])
    (h2 : ∀ m x l, (∀ m, Q m l) → Q m (x :: l)) : Q m l := by
  induction l generalizing m
  case nil => exact h1 m
  case cons x l ih => exact h2 m x l ih

/-! ### R13. `induction n generalizing m with | zero => … | succ n ih => …` · the same for a number -/
example (Q : ℕ → ℕ → Prop) (m n : ℕ) (h1 : ∀ m, Q m 0)
    (h2 : ∀ m n, (∀ m, Q m n) → Q m (n + 1)) : Q m n := by
  induction n generalizing m
  case zero => exact h1 m
  case succ n ih => exact h2 m n ih

/-! ### R14. `have h := ih v hv` · context gains the IH at a value `v` that YOU choose -/
example (A B : ℕ → Prop) (v : ℕ) (G : Prop) (g : B v → G) (ih : ∀ m, A m → B m) (hv : A v) : G := by
  have h := ih v hv
  exact g h

/-! ## Lists and frame numbers -/

/-! ### R15. `List.getLast?_cons` · goal: the last element of `x :: l` → that of `l`, or `x`
`o.getD x` is the value in the option `o`, or `x` if `o` is `none`. -/
example {α : Type} (x : α) (l : List α) (P : Option α → Prop) (h : P (some (l.getLast?.getD x))) :
    P (x :: l).getLast? := by
  rw [List.getLast?_cons]
  exact h

/-! ### R16. `List.length_cons` · goal: `(x :: l).length` → `l.length + 1` -/
example {α : Type} (x : α) (l : List α) (P : ℕ → Prop) (h : P (l.length + 1)) :
    P (x :: l).length := by
  rw [List.length_cons]
  exact h

/-! ### R17. `Nat.add_right_comm a b c` · goal: `a + b + c` → `a + c + b`
Lean compares `loc (a + 1 + n)` and `loc (a + n + 1)` as text: `ring` or `omega` cannot rewrite inside
`loc (…)`, this equation can. Give the arguments when several sums match. -/
example (a b c : ℕ) (P : ℕ → Prop) (h : P (a + c + b)) : P (a + b + c) := by
  rw [Nat.add_right_comm a b c]
  exact h

/-! `a + (n + 1)` is `a + n + 1` by computation; `← Nat.add_assoc` writes it that way. -/
example (a n : ℕ) (P : ℕ → Prop) (h : P (a + n + 1)) : P (a + (n + 1)) := by
  rw [← Nat.add_assoc]
  exact h

/-! ### R18. A fact about all positions of `x :: l`, used at `0` and at `j + 1` · context gains facts
Position `0` is `x`, position `j + 1` is position `j` of `l`. Write the type you want: Lean checks
that it is the same by computation. -/
example {α : Type} (x : α) (l : List α) (Q : α → ℕ → Prop) (G : Prop)
    (g : Q x 0 → (∀ j (hj : j < l.length), Q l[j] (j + 1)) → G)
    (h : ∀ j (hj : j < (x :: l).length), Q (x :: l)[j] j) : G := by
  have h0 : Q x 0 := h 0 (Nat.succ_pos _)
  have h' : ∀ j (hj : j < l.length), Q l[j] (j + 1) := fun j hj => h (j + 1) (Nat.succ_lt_succ hj)
  exact g h0 h'

/-! # Part W · Worked combinations (the climber, not the exercise's client) -/

/-! ### W1. A true claim that is not inductive: "the camp is not above the climber"
It holds in every state that can occur. But this state satisfies it, and after `move` it fails: -/
example : (Climb.mk 0 [5, 2]).camp ≤ (Climb.mk 0 [5, 2]).height ∧
    ¬ (Climb.mk 5 [2]).camp ≤ (Climb.mk 5 [2]).height := by
  simp only [Climb.height, List.getLast?_cons]
  decide

/-! ### W2. A strong enough property survives `move` at once: `Up c.camp c.stops` (R2) -/
example (m x : ℕ) (l : List ℕ) (h : Up m (x :: l)) : Up x l := by
  obtain ⟨-, h2⟩ := h
  exact h2

/-! ### W3. Follow a list whose start value changes: R12, R2, R14
All stops lie at or above the start. The IH is used at the start value `x`, not `m`. -/
example (m : ℕ) (l : List ℕ) (h : Up m l) : ∀ y ∈ l, m ≤ y := by
  induction l generalizing m with
  | nil => simp
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := h
    have h3 := ih x h2
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact h1
    · exact h1.trans (h3 y hy)

/-! ### W4. A function that builds a list: first the step from `n` to `n + 1` (R7, R16, IH at `m + 3`) -/
example (m n : ℕ) (ih : ∀ m, (up3 m n).length = n) : (up3 m (n + 1)).length = n + 1 := by
  rw [up3]
  rw [List.length_cons]
  rw [ih (m + 3)]

/-! The whole proof is this step inside the induction on the number of stops (R13). -/
example (m n : ℕ) : (up3 m n).length = n := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    rw [up3]
    rw [List.length_cons]
    rw [ih (m + 3)]

end H235Guide
