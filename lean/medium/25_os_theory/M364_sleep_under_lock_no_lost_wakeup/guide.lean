/- Guide for M364 (Sleeping under the lock never loses the wakeup).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `k` in an entry is only there to finish the example; it shows what the goal became.
The entries that need a system with steps use the guide's own toy, a shop with a buyer and a clerk.
Part W: worked combinations on that toy, NOT on the exercise's threads.
Assumed: Lean basics.
-/
import Mathlib.Logic.Relation

namespace M364Guide

/-- Toy: the two people in the shop. -/
inductive Who | buyer | clerk

/-- Toy state: how far each person is, whether the coin is on the counter, and whether the parcel is. -/
structure Shop where
  buyer : Nat
  clerk : Nat
  coin : Bool
  parcel : Bool

/-- Toy start: nobody has done anything. -/
def opening : Shop := { buyer := 0, clerk := 0, coin := false, parcel := false }

/-- Toy actions. The buyer pays (0), then leaves with the parcel once it is there (1).
The clerk puts the parcel on the counter once the coin is there (0). -/
def act (x : Who) (t : Shop) : Shop :=
  match x with
  | .buyer => match t.buyer with
    | 0 => { t with buyer := 1, coin := true }
    | 1 => if t.parcel = true then { t with buyer := 2 } else t
    | _ => t
  | .clerk => match t.clerk with
    | 0 => if t.coin = true then { t with clerk := 1, parcel := true } else t
    | _ => t

/-- Toy step: one person does one action. -/
def Turn (t u : Shop) : Prop := ∃ x, u = act x t

/-- What we want in the toy: a buyer who has left has paid. It is not inductive (W1, W2). -/
def Paid (t : Shop) : Prop := t.buyer = 2 → t.coin = true

/-- The inductive invariant of the toy: also, a parcel on the counter has been paid for. -/
def Books (t : Shop) : Prop := (t.buyer = 2 → t.coin = true) ∧ (t.parcel = true → t.coin = true)

/-! # Part R · Reference entries -/

/-! ## One action, case by case -/

/-! ### R1. `cases x` · goal → one goal per constructor of `x` -/
example (x : Who) (t : Shop) (P : Shop → Prop) (k : ∀ y, P (act y t)) : P (act x t) := by
  cases x
  · exact k .buyer
  · exact k .clerk

/-! ### R2. `simp only [f]` · goal: `f` applied to a known constructor → that branch of its body
`{ t with clerk := 1 }` is printed with all its fields. -/
example (t : Shop) (P : Shop → Prop) (k : P (act .clerk t)) : P (act .clerk t) := by
  simp only [act]
  exact k

/-! ### R3. `split` · goal: a `match` → one goal per branch; the context says which branch it is -/
example (t : Shop) (a b : Nat) (P : Nat → Prop) (k0 : t.clerk = 0 → P a)
    (k1 : (t.clerk = 0 → False) → P b) : P (match t.clerk with | 0 => a | _ => b) := by
  split
  · next h0 => exact k0 h0
  · next h1 => exact k1 h1

/-! ### R4. `grind [D]` · closes a goal: unfolds `D`, splits every `if`, `∧`, `∨`, and uses the hypotheses -/
example (t : Shop) (h : Books t) :
    Books (if t.parcel = true then { t with buyer := 2 } else t) := by
  grind [Books]

/-! ### R5. `s <;> try u` · goal list: runs `u` on every goal that `s` makes; keeps those where `u` fails -/
example (n : Nat) (Q : Nat → Prop) (k : Q n) : n + 0 = n ∧ Q n := by
  constructor <;> try rfl
  exact k

/-! ## Induction over a run -/

/-! ### R6. `induction h with | refl => … | tail _ hs ih => …` · goal → two goals
`Relation.ReflTransGen r a b`: zero or more `r`-steps lead from `a` to `b`. `refl`: zero steps.
`tail`: a run to `b✝`, then one last step `hs : r b✝ c✝`; `ih` is the claim for `b✝`. -/
example {α : Type} (r : α → α → Prop) (P : α → Prop) (a b : α) (k0 : P a)
    (k : ∀ x y, r x y → P x → P y) (h : Relation.ReflTransGen r a b) : P b := by
  induction h with
  | refl => ?_
  | tail _ hs ih => ?_
  · exact k0
  · exact k _ _ hs ih

/-! ### R7. `obtain ⟨x, rfl⟩ := hs` · context: `hs : ∃ x, u = f x` → `x`; goal: `u` → `f x`
It looks through a definition: here `hs : Turn t u` is a name for `∃ x, u = act x t`. -/
example (t u : Shop) (P : Shop → Prop) (k : ∀ x, P (act x t)) (hs : Turn t u) : P u := by
  obtain ⟨x, rfl⟩ := hs
  exact k x

/-! ### R8. `simp [D, a]` · closes a goal about a concrete state: unfolds the names, then computes -/
example : Books opening := by
  simp [Books, opening]

/-! ### R9. `h.1` · the first part of `h : A ∧ B`, whatever `B` is -/
example (A B : Prop) (h : A ∧ B) : A := by
  have ha := h.1
  exact ha

/-! It also works when `h` is stated with a definition that unfolds to an `∧`. -/
example (t : Shop) (h : Books t) : t.buyer = 2 → t.coin = true := by
  exact h.1

/-! ## Giving a run -/

/-! ### R10. `refine ⟨a, ?_, rfl, rfl⟩` · goal: `∃ x, A x ∧ …` → `A a`; the equations are computed -/
example (P : Shop → Prop) (k : P ⟨1, 0, true, false⟩) : ∃ t, P t ∧ t.buyer = 1 ∧ t.coin = true := by
  refine ⟨⟨1, 0, true, false⟩, ?_, rfl, rfl⟩
  exact k

/-! ### R11. `refine .head hs ?_` · goal: a run from `a` → a run from `b`, for a first step `hs : r a b` -/
example {α : Type} (r : α → α → Prop) (a b c : α) (hs : r a b) (k : Relation.ReflTransGen r b c) :
    Relation.ReflTransGen r a c := by
  refine .head hs ?_
  exact k

/-! For a step that is an `∃ x, u = f x`, write `⟨x, rfl⟩`: who acts, and "the new state is what comes out". -/
example (t u : Shop) (k : Relation.ReflTransGen Turn (act .clerk t) u) :
    Relation.ReflTransGen Turn t u := by
  refine .head ⟨.clerk, rfl⟩ ?_
  exact k

/-! ### R12. `exact .refl` · closes a run between two states that are equal by computation -/
example : Relation.ReflTransGen Turn (act .buyer opening) ⟨1, 0, true, false⟩ := by
  exact .refl

/-! # Part W · Worked combinations (the shop, not the exercise's threads) -/

/-! ### W1. What an invariant that is too weak leaves open: R1, R2, R3, then R4 inside R5
Of five goals one is left. A parcel is on the counter, and nothing in `Paid t` says that it was paid for.
(`k` only finishes the example; the `Nat` in it keeps `grind` from using it.) -/
example (x : Who) (t : Shop) (h : Paid t)
    (k : ∀ _ : Nat, Paid (if t.parcel = true then { t with buyer := 2 } else t)) :
    Paid (act x t) := by
  cases x <;> simp only [act] <;> split <;> try grind [Paid]
  exact k 0

/-! ### W2. The state that breaks it: `Paid` holds before the action, and not after it
No run reaches this state: a parcel, but no coin. -/
example : Paid ⟨1, 0, false, true⟩ ∧ ¬ Paid (act .buyer ⟨1, 0, false, true⟩) := by
  constructor
  · simp [Paid]
  · simp [Paid, act]

/-! ### W3. With the missing fact as a second clause, nothing is left: R1, R2, R3, R4 -/
theorem books_act (x : Who) (t : Shop) (h : Books t) : Books (act x t) := by
  cases x <;> simp only [act] <;> split <;> grind [Books]

/-! ### W4. From one action to every run: R6, R8, R7, then R9 -/
example (t : Shop) (h : Relation.ReflTransGen Turn opening t) : t.buyer = 2 → t.coin = true := by
  have hb : Books t := by
    induction h with
    | refl => simp [Books, opening]
    | tail _ hs ih =>
      obtain ⟨x, rfl⟩ := hs
      exact books_act x _ ih
  exact hb.1

/-! ### W5. A run of two steps, given step by step: R10, R11, R11, R12 -/
example : ∃ t, Relation.ReflTransGen Turn opening t ∧ t.parcel = true ∧ t.buyer = 1 := by
  refine ⟨⟨1, 1, true, true⟩, ?_, rfl, rfl⟩
  refine .head ⟨.buyer, rfl⟩ ?_
  refine .head ⟨.clerk, rfl⟩ ?_
  exact .refl

end M364Guide
