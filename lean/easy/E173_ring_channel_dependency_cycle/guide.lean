/- Guide for E173 (A unidirectional 4-ring has a cyclic channel dependency graph).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
The entries use the guide's own objects below, NOT the exercise's `dep` and `Acyclic`: `NoLoops r`
(no element is related to itself) and `hop2` (a 6-node ring where every hop skips one node).
Part W: worked combinations on objects that are NOT the exercise's.
Assumed: Lean basics up to E033, in particular `intro`, `apply`, `exact` and `inductive`.
-/

namespace E173Guide

/-- `NoLoops r`: no `c` is related to itself by `r` (a definition hiding a `∀ … ¬ …`). -/
def NoLoops {C : Type} (r : C → C → Prop) : Prop := ∀ c, ¬ r c c

/-- A 6-node ring where a packet at node `c` always jumps to node `c + 2` (`Fin 6` wraps: `4 + 2 = 0`). -/
def hop2 (c c' : Fin 6) : Prop := c' = c + 2

/-! # Part R · Reference entries -/

/-! ## Using a "no cycle" assumption -/

/-! ### R1. `intro h` · goal `¬ Q` → context gains `h : Q`, goal `False`
`¬ Q` means `Q → False`, even when `Q` is a defined name such as `NoLoops r`. -/
example {C : Type} (r : C → C → Prop) (c : C) (hc : r c c) : ¬ NoLoops r := by
  intro h
  exact h c hc

/-! ### R2. `apply h c` · goal `False` → the thing `h` says cannot happen at `c`
`h : NoLoops r` unfolds to `∀ c, ¬ r c c`, so `h c : r c c → False`; `apply` leaves `r c c`. -/
example {C : Type} (r : C → C → Prop) (c : C) (hc : r c c) (h : NoLoops r) : False := by
  apply h c
  exact hc

/-! ## Building a chain: the two constructors of `Relation.TransGen` -/

/-! ### R3. `apply Relation.TransGen.single` · goal: a chain of one step → that step
`Relation.TransGen.single : r a b → Relation.TransGen r a b`. -/
example {C : Type} (r : C → C → Prop) (a b : C) (hab : r a b) : Relation.TransGen r a b := by
  apply Relation.TransGen.single
  exact hab

/-! ### R4. `refine Relation.TransGen.tail (b := m) ?_ hmc` · goal: a chain to `c` → a chain to `m`
`Relation.TransGen.tail : Relation.TransGen r a b → r b c → Relation.TransGen r a c` peels off the
last step `m → c`. The node `m` before it is not in the goal, so name it: `(b := m)`. -/
example {C : Type} (r : C → C → Prop) (a m c : C) (hmc : r m c) (ham : Relation.TransGen r a m) :
    Relation.TransGen r a c := by
  refine Relation.TransGen.tail (b := m) ?_ hmc
  exact ham

/-! ### R5. `apply Relation.TransGen.tail` without `(b := …)` · goal list: two goals with a hole `?b`
Nothing fixes the node before the last step: it stays the hole `?b` until a proof fills it. -/
example {C : Type} (r : C → C → Prop) (a m c : C) (hmc : r m c) (ham : Relation.TransGen r a m) :
    Relation.TransGen r a c := by
  apply Relation.TransGen.tail
  exact ham
  exact hmc

/-! ## Proving one hop -/

/-! ### R6. `rfl` · closes a hop such as `hop2 4 0`: it unfolds `hop2` and computes in `Fin 6`
`hop2 4 0` is `0 = 4 + 2`, true because `Fin 6` arithmetic wraps. Inline, write `(by rfl)`. -/
example : hop2 4 0 := by
  rfl

/-! ### R7. `unfold hop2` · goal: the name `hop2` → its body, an equation in `Fin 6`
Not needed for the proof; it shows what a hop says. `decide` works only after it. -/
example : hop2 4 0 := by
  unfold hop2
  decide

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. The cycle 0 → 2 → 4 → 0 of `hop2`, peeled from its end: R4 twice, then R3 with R6 -/
example : Relation.TransGen hop2 0 0 := by
  refine Relation.TransGen.tail (b := 4) ?_ (by rfl)
  refine Relation.TransGen.tail (b := 2) ?_ (by rfl)
  exact Relation.TransGen.single (by rfl)

/-! ### W2. The same chain as one term, built from the inside out
Read from the innermost `single`: each `rfl` fixes the next node, so no `(b := …)` is needed. -/
example : Relation.TransGen hop2 0 0 := by
  exact .tail (.tail (.single rfl) rfl) rfl

/-! ### W3. A hop stated as a `have` needs its type: `show hop2 0 2 from rfl` (see Traps) -/
example : Relation.TransGen hop2 0 2 := by
  have h02 := Relation.TransGen.single (show hop2 0 2 from rfl)
  exact h02

end E173Guide
