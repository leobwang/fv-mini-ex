/- Guide for M363 (Check-then-sleep without the lock loses the wakeup).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
A hypothesis `k` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on an object that is NOT the exercise's (a kettle).
Assumed: Lean basics.
-/
import Mathlib.Logic.Relation

namespace M363Guide

/-! # Part R · Reference entries -/

/-! ## The guide's own step relation: a kettle
`water` is the number of cups in the kettle, 0 to 2, and `on` says whether it is switched on. -/
structure Kettle where
  water : Fin 3
  on : Bool

/-- One action on the kettle `k`. The switch of an empty kettle has no effect. -/
inductive Act (k : Kettle) : Kettle → Prop
  | fill (h : k.on = false) : Act k { k with water := 2 }
  | switch (h : k.on = false) : Act k { k with on := if k.water = 0 then false else true }
  | pour (h : k.water = 2) : Act k { k with water := 0 }

/-! ## Giving a run, step by step -/

/-! ### R1. `refine ⟨a, ?_, rfl⟩` · goal: `∃ x, P x ∧ f x = v` → `P a`, when `f a = v` holds by computing -/
example (P : Kettle → Prop) (k : P { water := 1, on := true }) : ∃ x, P x ∧ x.on = true := by
  refine ⟨{ water := 1, on := true }, ?_, rfl⟩
  exact k

/-! ### R2. `refine .head hab ?_` · goal: a run from `a` → the rest of that run, from `b`
`.head` is short for `Relation.ReflTransGen.head`. -/
example {α : Type} (r : α → α → Prop) (a b c : α) (hab : r a b) (k : Relation.ReflTransGen r b c) :
    Relation.ReflTransGen r a c := by
  refine .head hab ?_
  exact k

/-! ### R3. `.fill rfl` · closes a goal `Act a b`: names the action and proves its condition `h`
`.fill` is short for `Act.fill`. `rfl` computes both the condition and the state after the action. -/
example : Act { water := 0, on := false } { water := 2, on := false } := by
  exact .fill rfl
example : Act { water := 0, on := false } { water := 0, on := false } := by
  exact .switch rfl

/-! ### R4. `.head (b := …)` · goal: as in R2, but the next state is printed the way you wrote it -/
example (c : Kettle) (k : Relation.ReflTransGen Act { water := 1, on := true } c) :
    Relation.ReflTransGen Act { water := 1, on := false } c := by
  refine .head (.switch rfl) ?_
  exact k
example (c : Kettle) (k : Relation.ReflTransGen Act { water := 1, on := true } c) :
    Relation.ReflTransGen Act { water := 1, on := false } c := by
  refine .head (b := { water := 1, on := true }) (.switch rfl) ?_
  exact k

/-! ### R5. `exact .refl` · closes a run from a state to itself (zero steps) -/
example {α : Type} (r : α → α → Prop) (a : α) : Relation.ReflTransGen r a a := by
  exact .refl

/-! ## Taking a run apart -/

/-! ### R6. `rcases h.cases_head with rfl | ⟨b, hb, hr⟩` · goal → two goals: no step, or a first step `hb`
In the first goal, `rfl` replaces one end of the run by the other. -/
example {α : Type} (r : α → α → Prop) (a c : α) (Q : α → Prop) (h : Relation.ReflTransGen r a c)
    (k1 : Q a) (k2 : ∀ b, r a b → Q c) : Q c := by
  rcases h.cases_head with rfl | ⟨b, hb, hr⟩
  · exact k1
  · exact k2 b hb

/-! ### R7. `cases hb` · goal → one goal per action that `hb` may be; context gains its condition
The next state is replaced everywhere by what that action produces. The condition's name prints as `h✝`;
`‹_›` stands for "the hypothesis that fits here". -/
example (a b : Kettle) (Q : Kettle → Prop) (hb : Act a b)
    (k1 : a.on = false → Q { a with water := 2 })
    (k2 : a.on = false → Q { a with on := if a.water = 0 then false else true })
    (k3 : a.water = 2 → Q { a with water := 0 }) : Q b := by
  cases hb
  · exact k1 ‹_›
  · exact k2 ‹_›
  · exact k3 ‹_›

/-! ### R8. `simp_all` · closes a goal whose hypotheses contradict each other
It rewrites the hypotheses with one another: `h` becomes `1 = 2`, which is false. -/
example (a : Kettle) (G : Prop) (hw : a.water = 1) (h : a.water = 2) : G := by
  simp_all

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A run of three actions: R1, then R2 with R3 and R4 for each action, then R5 -/
example : ∃ x, Relation.ReflTransGen Act { water := 0, on := false } x ∧ x.water = 2 ∧ x.on = true := by
  refine ⟨{ water := 2, on := true }, ?_, rfl, rfl⟩
  refine .head (b := { water := 0, on := false }) (.switch rfl) ?_
  refine .head (b := { water := 2, on := false }) (.fill rfl) ?_
  refine .head (b := { water := 2, on := true }) (.switch rfl) ?_
  exact .refl

/-! ### W2. An action that is impossible: R7, then R8 on every goal with `<;>` -/
example (a b : Kettle) (hon : a.on = true) (hw : a.water = 1) : ¬Act a b := by
  intro hb
  cases hb <;> simp_all

end M363Guide
