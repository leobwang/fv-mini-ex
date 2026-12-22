/- Guide for M217 (Consistent cuts form a lattice).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
The entries use the guide's own objects below, NOT the exercise's `Exec`, `Step`, `HB`, `InCut` and
`Consistent`: a road network `Roads`, its one-move relation `Move`, its chains `Reach`, the property
`Past` of a position and the property `Climbs` of a network.
Part W: worked combinations on objects that are NOT the exercise's.
Assumed: Lean basics (E001–E033) and `Relation.TransGen` from E136.
-/
import Mathlib

namespace M217Guide

/-- A position: street `s` (one of three) and block `b` along it. -/
abbrev Pos := Fin 3 × ℕ

/-- A road network: `ferry q = some p` means a ferry runs from `p` to `q`; `none` means no ferry
arrives at `q`. -/
structure Roads where
  ferry : Pos → Option Pos

/-- One move: drive one block along street `s`, or take a ferry. The ferry's premise is named `hf`. -/
inductive Move (R : Roads) : Pos → Pos → Prop
  | drive (s : Fin 3) (b : ℕ) : Move R (s, b) (s, b + 1)
  | sail (p q : Pos) (hf : R.ferry q = some p) : Move R p q

/-- `Reach R p q`: a chain of one or more moves leads from `p` to `q`. -/
def Reach (R : Roads) : Pos → Pos → Prop := Relation.TransGen (Move R)

/-- Position `p` lies past block `m` of its street. -/
def Past (m : ℕ) (p : Pos) : Prop := m < p.2

/-- No ferry of `R` goes to a lower block number. -/
def Climbs (R : Roads) : Prop := ∀ p q, R.ferry q = some p → p.2 ≤ q.2

/-! # Part R · Reference entries -/

/-! ## Opening statements -/

/-! ### R1. `constructor` on `A ↔ B` · goal list: `A → B` (case `mp`), then `B → A` (case `mpr`) -/
example (A B : Prop) (f : A → B) (g : B → A) : A ↔ B := by
  constructor
  exact f
  exact g

/-! ### R2. `intro` on a defined name · goal: a name whose body is `∀ … → …` → its conclusion; the
variables and premises go to the context
`intro` looks inside the definition `Climbs` by itself, so no `unfold` is needed. On a plain `A → B` it
moves only the premise `A` (first example). -/
example (A B : Prop) (f : A → B) : A → B := by
  intro h
  exact f h

example (R : Roads) (h : ∀ p q, R.ferry q = some p → p.2 ≤ q.2) : Climbs R := by
  intro p q hf
  exact h p q hf

/-! ### R3. `cases h with` on one step · goal list: one goal per constructor
The ends `p`, `q` are replaced by what the constructor says: `(s, b)` and `(s, b + 1)` for `drive`.
`| drive s b` and `| sail _ _ hf` name the constructor's arguments. For `sail` the two points stay `p`
and `q`, so write `_` for them. `?_` leaves a goal open; normally a tactic block follows `=>`. -/
example (R : Roads) (Q : Pos → Pos → Prop) (p q : Pos) (h : Move R p q)
    (h1 : ∀ s b, Q (s, b) (s, b + 1)) (h2 : ∀ x y, R.ferry y = some x → Q x y) : Q p q := by
  cases h with
    | drive s b => ?_
    | sail _ _ hf => ?_
  exact h1 s b
  exact h2 p q hf

/-! ### R4. `simp only [D] at h ⊢` · context and goal: the name `D` → its body, and `(s, b).2` → `b`
`⊢` in the location list means "the goal too". -/
example (m : ℕ) (s : Fin 3) (b : ℕ) (h : Past m (s, b)) : Past m (s, b + 1) := by
  simp only [Past] at h ⊢
  omega

/-! ### R5. `omega` · closes a linear (in)equality over `ℕ` or `ℤ` that follows from the hypotheses
Anything it cannot read, such as `u s`, is an unknown number. -/
example (u : Fin 3 → ℕ) (s : Fin 3) (b : ℕ) (h : b + 3 < u s) : b < u s := by
  omega

/-! ### R6. `h x y hxy` · a hypothesis `h : ∀ x y, A x y → B x y`, or a name for one, is a function
Give it the two points, then a proof of the premise. `have` shows the result in the context; at the
end of a proof, write `exact h x y hxy`. -/
example (R : Roads) (G : Prop) (p q : Pos) (h : Climbs R) (hf : R.ferry q = some p)
    (g : p.2 ≤ q.2 → G) : G := by
  have hpq := h p q hf
  exact g hpq

/-! ## Chains of steps: `Relation.TransGen` -/

/-! ### R7. `induction h with | single hab => … | tail _ hbc ih => …` · goal list: a chain of one step,
and a chain with a last step `hbc`
`h` is a chain from `a` to `b`; the START `a` stays fixed and the END `b` changes. So a hypothesis about
the end (here `hT : T b`) changes too: it is about the new end in each goal, and it becomes a premise of
the induction hypothesis `ih`. -/
example {α : Type} (r : α → α → Prop) (T : α → Prop) (G : Prop) (a b : α)
    (h : Relation.TransGen r a b) (hT : T b) (h1 : ∀ x, r a x → T x → G)
    (h2 : ∀ x y, r x y → (T x → G) → T y → G) : G := by
  induction h with
    | single hab => ?_
    | tail _ hbc ih => ?_
  exact h1 _ hab hT
  exact h2 _ _ hbc ih hT

/-! ### R8. `apply ih` · goal: `B` → `A`, when `ih : A → B`
An induction hypothesis with a premise is a function. `exact ih h` does it in one go when `h : A`. -/
example (A B : Prop) (ih : A → B) (h : A) : B := by
  apply ih
  exact h

/-! ### R9. `apply Relation.TransGen.single` · goal: a chain → one step · then a constructor closes it
`Relation.TransGen.single : r a b → Relation.TransGen r a b`. It also applies when the goal is a defined
name for the chain (`Reach R p q`). `Move.sail p q hf` is a proof of `Move R p q`: a constructor is a
function from its premise. As one term: `Relation.TransGen.single (Move.sail p q hf)`. -/
example (R : Roads) (p q : Pos) (hf : R.ferry q = some p) : Reach R p q := by
  apply Relation.TransGen.single
  exact Move.sail p q hf

/-! ## Pointwise maximum and minimum of functions -/

/-! ### R10. `rw [Pi.sup_apply]`, `rw [Pi.inf_apply]` · goal: `(u ⊔ v) i` → `max (u i) (v i)`, and
`(u ⊓ v) i` → `min (u i) (v i)`
For functions, `⊔` and `⊓` work one argument at a time. Add `at h ⊢` to rewrite `h` and the goal. -/
example {ι : Type} (u v : ι → ℕ) (i : ι) (P : ℕ → Prop) (h : P (max (u i) (v i))) :
    P ((u ⊔ v) i) := by
  rw [Pi.sup_apply]
  exact h

example {ι : Type} (u v : ι → ℕ) (i : ι) (P : ℕ → Prop) (h : P (min (u i) (v i))) :
    P ((u ⊓ v) i) := by
  rw [Pi.inf_apply]
  exact h

/-! ### R11. `rw [lt_max_iff]` · goal: `a < max b c` → `a < b ∨ a < c` -/
example (a b c : ℕ) (h : a < b ∨ a < c) : a < max b c := by
  rw [lt_max_iff]
  exact h

/-! ### R12. `rw [lt_min_iff]` · goal: `a < min b c` → `a < b ∧ a < c` -/
example (a b c : ℕ) (h : a < b ∧ a < c) : a < min b c := by
  rw [lt_min_iff]
  exact h

/-! ### R13. `rcases h with h | h` · goal list: a hypothesis `h : A ∨ B` → one goal with `h : A`, one
with `h : B` -/
example (A B G : Prop) (h : A ∨ B) (f : A → G) (g : B → G) : G := by
  rcases h with h | h
  exact f h
  exact g h

/-! ### R14. `left`, `right` · goal: `A ∨ B` → `A`, or → `B` -/
example (A B : Prop) (h : A) : A ∨ B := by
  left
  exact h

example (A B : Prop) (h : B) : A ∨ B := by
  right
  exact h

/-! ### R15. `exact ⟨ha, hb⟩`, `h.1`, `h.2` · closes `A ∧ B` from its two parts; takes a hypothesis
`h : A ∧ B` apart -/
example (A B : Prop) (h : A ∧ B) : B ∧ A := by
  exact ⟨h.2, h.1⟩

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. From one step to a chain: if no ferry goes to a lower block, no chain does
First the fact `hmove` about ONE move, by cases (R3, R4, R5, R6), then the chain by induction (R7).
Here `ih : p.2 ≤ b✝.2` has no premise, because the context holds nothing about the end `q`. -/
example (R : Roads) (hR : Climbs R) (p q : Pos) (h : Reach R p q) : p.2 ≤ q.2 := by
  have hmove : ∀ x y, Move R x y → x.2 ≤ y.2 := by
    intro x y hxy
    cases hxy with
    | drive s b =>
      simp only
      omega
    | sail _ _ hf => exact hR x y hf
  induction h with
    | single hab => ?_
    | tail _ hbc ih => ?_
  · exact hmove _ _ hab
  · have hlast := hmove _ _ hbc
    omega

/-! ### W2. A pointwise maximum in a hypothesis and in the goal: R10, R11, R13, R14
`u`, `v`, `u'`, `v'` give a price on each street. On street `s`, if `u` is above 5 then `u'` is above 2;
the same for `v` and `v'`. -/
example (u v u' v' : Fin 3 → ℕ) (s : Fin 3) (hu : 5 < u s → 2 < u' s) (hv : 5 < v s → 2 < v' s)
    (h : 5 < (u ⊔ v) s) : 2 < (u' ⊔ v') s := by
  rw [Pi.sup_apply, lt_max_iff] at h ⊢
  rcases h with h | h
  · left
    exact hu h
  · right
    exact hv h

end M217Guide
