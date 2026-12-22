/- Guide for M365 (A seqlock reader never accepts a torn snapshot).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal". A hypothesis `k` or `g` in an entry is only there to finish the
example; it shows what the goal became.
Part W: worked combinations on an object that is NOT the exercise's: a swimmer in a 25 m pool.
Assumed: Lean basics.
-/
import Mathlib.Data.Int.Notation
import Mathlib.Data.Nat.Notation
import Mathlib.Logic.Relation

namespace M365Guide

/-- A swimmer in a 25 m pool: `side` is 0 at the start wall and 1 at the far wall. A lap is there and back. -/
structure Swim where
  side : ℕ
  meters : ℕ
  laps : ℕ

/-- Before the first lap. -/
def fresh : Swim := { side := 0, meters := 0, laps := 0 }

/-- The two steps: swim out, and swim back, which completes a lap. -/
inductive Leg (p : Swim) : Swim → Prop
  | out (h : p.side = 0) : Leg p { p with side := 1, meters := p.meters + 25 }
  | back (h : p.side = 1) : Leg p { p with side := 0, meters := p.meters + 25, laps := p.laps + 1 }

/-- The claim: at the start wall, the distance is 50 m per lap. -/
def Home (p : Swim) : Prop := p.side = 0 → p.meters = 50 * p.laps

/-- A stronger claim, which also says what holds at the far wall. -/
def Pool (p : Swim) : Prop :=
  p.side ≤ 1 ∧ (p.side = 0 → p.meters = 50 * p.laps) ∧ (p.side = 1 → p.meters = 50 * p.laps + 25)

/-- What `Home` leaves out. -/
def Far (p : Swim) : Prop := p.side = 1 → p.meters = 50 * p.laps + 25

/-! # Part R · Reference entries -/

/-! ## A fact about every reachable state -/

/-! ### R1. `induction h with | refl => … | tail hr hs ih => …` · goal → two goals: the start, one more step
`Relation.ReflTransGen S a b`: `b` is reached from `a` by zero or more `S`-steps. Write your tactics
in place of each `?_`. In `tail hr hs ih`, `hr` is the run so far, `hs` the last step, `ih` the claim before it. -/
example {α : Type} (S : α → α → Prop) (Q : α → Prop) (a b : α) (k : Q a)
    (g : ∀ y z, S y z → Q y → Q z) (h : Relation.ReflTransGen S a b) : Q b := by
  induction h with
  | refl => ?_
  | tail hr hs ih => ?_
  · exact k
  · exact g _ _ hs ih

/-! ### R2. `cases hs` · goal → one goal per action that `hs` can be; the new state is written out -/
example (P : Swim → Prop) (p q : Swim) (hs : Leg p q)
    (k : P { p with side := 1, meters := p.meters + 25 })
    (g : P { p with side := 0, meters := p.meters + 25, laps := p.laps + 1 }) : P q := by
  cases hs
  · exact k
  · exact g

/-! ### R3. `grind [D]` · closes a goal: unfolds `D`, tries the cases of `→`, `∧`, `↔`, does the arithmetic -/
example (p : Swim) (h : p.side = 0) (ih : Pool p) :
    Pool { p with side := 1, meters := p.meters + 25 } := by
  grind [Pool]

/-! ### R4. `simp only [D] at h ⊢` · context and goal: the name `D` → its body, fields of a written-out state
are read. `at h` changes only `h`; `⊢` is the goal. -/
example (p : Swim) (P : Prop → Prop) (h : Home p)
    (k : (p.side = 0 → p.meters = 50 * p.laps) → P (1 = 0 → p.meters + 25 = 50 * p.laps)) :
    P (Home { p with side := 1, meters := p.meters + 25 }) := by
  simp only [Home] at h ⊢
  exact k h

/-! ### R5. `t <;> try u` · goal list: runs `u` on every goal that `t` makes; keeps the goals where `u` fails
Here one goal is closed and the other stays. -/
example (A B : Prop) (ha : A) (g : B) : A ∧ B := by
  constructor <;> try exact ha
  exact g

/-! ### R6. `have hw := thm hr` · context gains what the theorem `thm` says about the run `hr` -/
example {α : Type} (S : α → α → Prop) (Q : α → Prop) (G : Prop) (a b : α)
    (thm : ∀ {c : α}, Relation.ReflTransGen S a c → Q c) (hr : Relation.ReflTransGen S a b)
    (g : Q b → G) : G := by
  have hw := thm hr
  exact g hw

/-! ## Giving a witness -/

/-! ### R7. `refine ⟨e, ?_, ?_⟩` · goal: `∃ n, A n ∧ B n` → `A e` and `B e`
`e` is a number you compute from what you have. One `?_` per part of the `∧`. -/
example (A B : ℕ → Prop) (m : ℕ) (k : A (m / 3)) (g : B (m / 3)) : ∃ n, A n ∧ B n := by
  refine ⟨m / 3, ?_, ?_⟩
  · exact k
  · exact g

/-! ### R8. `omega` · closes linear arithmetic over `ℕ` and `ℤ`, with `/` and `%` by numerals
It uses the hypotheses, also those of the form `p → q` and `p ∧ q`. It does not unfold definitions. -/
example (m k : ℕ) (z : ℤ) (h : m ≤ k) (g : m % 3 = 0 → z = m / 3) (e : m % 3 = 0) :
    3 * z ≤ k := by
  omega

/-! ### R9. `refine ⟨t, ?_, rfl, ?_⟩` · goal: `∃ x, A x ∧ f x = v ∧ B x` → `A t` and `B t`
`rfl` proves the middle part, when `f t = v` holds by computing. A state is written `⟨side, meters, laps⟩`. -/
example (A B : Swim → Prop) (k : A ⟨1, 25, 0⟩) (g : B ⟨1, 25, 0⟩) :
    ∃ p, A p ∧ p.side = 1 ∧ B p := by
  refine ⟨⟨1, 25, 0⟩, ?_, rfl, ?_⟩
  · exact k
  · exact g

/-! ## Building a run -/

/-! ### R10. `refine .head hs ?_` · goal: a run from `a` → the rest of the run, from `b`, for a step `hs : S a b`
`.head` is short for `Relation.ReflTransGen.head`. -/
example {α : Type} (S : α → α → Prop) (a b c : α) (hs : S a b) (k : Relation.ReflTransGen S b c) :
    Relation.ReflTransGen S a c := by
  refine .head hs ?_
  exact k

/-! The same with `(b := t)`, which names the next state: Lean prints `t` instead of the update. -/
example (p : Swim) (k : Relation.ReflTransGen Leg ⟨1, 25, 0⟩ p) : Relation.ReflTransGen Leg fresh p := by
  refine .head (b := ⟨1, 25, 0⟩) (.out rfl) ?_
  exact k

/-! ### R11. `.out rfl` · closes a goal `Leg a b`: names the action; `rfl` proves its condition by computing
An action with two conditions takes two arguments. -/
example : Leg fresh ⟨1, 25, 0⟩ := by
  exact .out rfl

/-! ### R12. `exact .refl` · closes a run of zero steps, between two states that are equal by computing -/
example : Relation.ReflTransGen Leg ⟨0 + 1, 0, 0⟩ ⟨1, 0, 0⟩ := by
  exact .refl

/-! ### R13. `simp only [ne_eq]` · goal: fields of a written-out state are read, `a ≠ b` → `¬a = b` -/
example (z : ℕ) (k : ¬z + 1 = z) : (⟨0, z + 1, z⟩ : Swim).meters ≠ (⟨0, z + 1, z⟩ : Swim).laps := by
  simp only [ne_eq]
  exact k

/-! # Part W · Worked combinations (the swimmer) -/

/-! ### W1. A claim that is too weak: R2 with R5, then R4 to read what is missing
`Home` says nothing about a swimmer at the far wall, so the case `back` stays open. The last line uses the
missing fact `k`. -/
example (p q : Swim) (hs : Leg p q) (k : Far p) : Home p → Home q := by
  intro ih
  cases hs <;> try grind [Home]
  simp only [Home] at ih ⊢
  grind [Far]

/-! ### W2. The stronger claim holds in every reachable state: R1, R3, R2 -/
theorem pool_run {p : Swim} (hr : Relation.ReflTransGen Leg fresh p) : Pool p := by
  induction hr with
  | refl => grind [Pool, fresh]
  | tail _ hs ih => cases hs <;> grind [Pool]

/-! ### W3. From the invariant to a claim with `∃`: R6, R4, R7, R8 -/
example {p : Swim} (hr : Relation.ReflTransGen Leg fresh p) (h : p.side = 1) :
    ∃ n, n ≤ p.meters ∧ p.meters = 25 * n := by
  have hi := pool_run hr
  simp only [Pool] at hi
  refine ⟨p.meters / 25, ?_, ?_⟩
  · omega
  · omega

/-! ### W4. A run to a state you chose: R9, R10 with R11, R12, then R13, R8 -/
example : ∃ p, Relation.ReflTransGen Leg fresh p ∧ p.laps = 1 ∧ p.meters ≠ 50 * p.laps := by
  refine ⟨⟨1, 75, 1⟩, ?_, rfl, ?_⟩
  · refine .head (b := ⟨1, 25, 0⟩) (.out rfl) ?_
    refine .head (b := ⟨0, 50, 1⟩) (.back rfl) ?_
    refine .head (b := ⟨1, 75, 1⟩) (.out rfl) ?_
    exact .refl
  · simp only [ne_eq]
    omega

end M365Guide
