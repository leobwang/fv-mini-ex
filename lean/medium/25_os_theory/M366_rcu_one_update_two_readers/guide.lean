/- Guide for M366 (RCU: one update, two readers, one grace period).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal". A hypothesis `k` in an entry is only there to finish the
example; it shows what the goal became.
Part W: worked combinations on an object that is NOT the exercise's (a swimming pool).
Assumed: Lean basics.
-/
import Mathlib.Logic.Relation
import Mathlib.Logic.Function.Basic
import Mathlib.Data.Fintype.Basic

namespace M366Guide

/-! ## The guide's own step relation: a swimming pool with three guests
`wet g` says that guest `g` is in the water, `bands` holds the guests who wear a wristband, and
`shut` says that the pool has closed for the day. -/
structure Pool where
  wet : Fin 3 → Bool
  bands : Finset (Fin 3)
  shut : Bool

def morning : Pool := { wet := fun _ => false, bands := ∅, shut := false }

/-- The guests in the water. -/
def swimmers (p : Pool) : Finset (Fin 3) := Finset.univ.filter (fun g => p.wet g = true)

/-- One action at the pool `p`. A guest needs a wristband to dive, and hands it back on leaving. -/
inductive Act (p : Pool) : Pool → Prop
  | pay (g : Fin 3) (h : p.shut = false) : Act p { p with bands := insert g p.bands }
  | dive (g : Fin 3) (h : g ∈ p.bands) : Act p { p with wet := Function.update p.wet g true }
  | leave (g : Fin 3) (h : p.wet g ≠ false) :
      Act p { p with wet := Function.update p.wet g false, bands := p.bands.erase g }
  | close (h : p.bands = ∅) : Act p { p with shut := true }

/-- A pool without an attendant: the same actions, but a guest may also dive without a wristband. -/
inductive LaxAct (p : Pool) : Pool → Prop
  | usual {q : Pool} (h : Act p q) : LaxAct p q
  | sneak (g : Fin 3) : LaxAct p { p with wet := Function.update p.wet g true }

/-! # Part R · Reference entries -/

/-! ## Giving a run, step by step -/

/-! ### R1. `have h1 : … := h0.tail hbc` · context gains a run that is one step longer
`h0.tail` is short for `Relation.ReflTransGen.tail h0`. -/
example {α : Type} (r : α → α → Prop) (a b c : α) (G : Prop) (h0 : Relation.ReflTransGen r a b)
    (hbc : r b c) (k : Relation.ReflTransGen r a c → G) : G := by
  have h1 : Relation.ReflTransGen r a c := h0.tail hbc
  exact k h1

/-! ### R2. `.pay 0 rfl` · closes a goal `Act p q`: names the action, its guest, and proves its condition
`.pay` is short for `Act.pay`. An action inside another relation is wrapped: `.usual (.pay 0 rfl)`. -/
example : Act { wet := fun _ => false, bands := ∅, shut := false }
    { wet := fun _ => false, bands := {0}, shut := false } := by
  exact .pay 0 rfl
example : LaxAct { wet := fun _ => false, bands := ∅, shut := false }
    { wet := fun _ => false, bands := {0}, shut := false } := by
  exact .usual (.pay 0 rfl)

/-! ### R3. `Function.update_self` · goal: `f` changed at `a`, read at `a` → the new value
`simp` uses it by itself, so `by simp` proves a condition such as `Function.update f a true a ≠ false`. -/
example (f : Fin 3 → Bool) (a : Fin 3) (v : Bool) (P : Bool → Prop) (k : P v) :
    P (Function.update f a v a) := by
  rw [Function.update_self]
  exact k
example (f : Fin 3 → Bool) (a : Fin 3) : Function.update f a true a ≠ false := by
  simp

/-! ### R4. `exact ⟨_, h, by simp⟩` · closes `∃ x, R x ∧ Q x`: Lean reads the witness `_` off `h` -/
example (R : Pool → Prop) (h : R { wet := fun _ => false, bands := {1}, shut := true }) :
    ∃ x, R x ∧ 1 ∈ x.bands := by
  exact ⟨_, h, by simp⟩

/-! ## One action, every case -/

/-! ### R5. `cases hs` · goal → one goal per action that `hs` may be; context gains its condition `h`
The next state is replaced everywhere by what that action produces. -/
example (p q : Pool) (Q : Pool → Prop) (hs : Act p q)
    (k1 : ∀ g, p.shut = false → Q { p with bands := insert g p.bands })
    (k2 : ∀ g, g ∈ p.bands → Q { p with wet := Function.update p.wet g true })
    (k3 : ∀ g, p.wet g ≠ false →
      Q { p with wet := Function.update p.wet g false, bands := p.bands.erase g })
    (k4 : p.bands = ∅ → Q { p with shut := true }) : Q q := by
  cases hs
  case pay g h => exact k1 g h
  case dive g h => exact k2 g h
  case leave g h => exact k3 g h
  case close h => exact k4 h

/-! ### R6. `Function.update_apply` · goal: a read of a changed function → an `if` -/
example (f : Fin 3 → Bool) (a b : Fin 3) (v : Bool) (P : Bool → Prop) (k : P (if b = a then v else f b)) :
    P (Function.update f a v b) := by
  simp only [Function.update_apply]
  exact k

/-! ### R7. `Finset.mem_filter` · goal: membership in "all `g` with …" → the condition itself
Unfold the set first. `Finset.mem_univ` and `true_and` remove the part `g ∈ Finset.univ`. -/
example (p : Pool) (g : Fin 3) (k : p.wet g = true) : g ∈ swimmers p := by
  unfold swimmers
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact k

/-! ### R8. `Finset.mem_erase` · goal: `b ∈ S.erase a` → `b ≠ a ∧ b ∈ S` -/
example (S : Finset (Fin 3)) (a b : Fin 3) (k : b ≠ a ∧ b ∈ S) : b ∈ S.erase a := by
  rw [Finset.mem_erase]
  exact k

/-! ### R9. `grind [D]` · closes a goal that follows by unfolding `D`, using the hypotheses and splitting cases
It does the work of R6, R7 and R8 by itself. Here it unfolds `swimmers`. -/
example (p : Pool) (g b : Fin 3) (h : b ∈ swimmers p) :
    b ∈ swimmers { p with wet := Function.update p.wet g true } := by
  grind [swimmers]

/-! ## Every reachable state -/

/-! ### R10. `induction h with | refl => … | tail _ hs ih => …` · goal → two goals: zero steps, one more step
In the second goal, `hs` is the last step and `ih` says that the property held before it. The second
example stops inside that goal, so that you can read it. -/
example {α : Type} (r : α → α → Prop) (a c : α) (Q : α → Prop) (h : Relation.ReflTransGen r a c)
    (k0 : Q a) (k1 : ∀ x y, Q x → r x y → Q y) : Q c := by
  induction h with
  | refl => exact k0
  | tail _ hs ih => exact k1 _ _ ih hs
example {α : Type} (r : α → α → Prop) (a c : α) (Q : α → Prop) (h : Relation.ReflTransGen r a c)
    (k0 : Q a) (k1 : ∀ x y, Q x → r x y → Q y) : Q c := by
  induction h
  · exact k0
  rename_i b d _ hs ih
  exact k1 b d ih hs

/-! ### R11. `cases o` · goal → one goal per constructor of the type of `o` -/
inductive Lane | slow | fast
example (Q : Lane → Prop) (ks : Q .slow) (kf : Q .fast) (o : Lane) : Q o := by
  cases o
  exacts [ks, kf]

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A run of two actions in the lax pool: guest 0 swims after closing time. R1–R4 -/
example : ∃ q, Relation.ReflTransGen LaxAct morning q ∧ q.wet 0 = true ∧ q.shut = true := by
  have h0 : Relation.ReflTransGen LaxAct morning morning := .refl
  have h1 : Relation.ReflTransGen LaxAct morning
      { wet := Function.update morning.wet 0 true, bands := ∅, shut := false } := h0.tail (.sneak 0)
  have h2 : Relation.ReflTransGen LaxAct morning
      { wet := Function.update morning.wet 0 true, bands := ∅, shut := true } :=
    h1.tail (.usual (.close rfl))
  exact ⟨_, h2, by simp, by simp⟩

/-! ### W2. An invariant for the proper pool. Claim: when it is shut, nobody is in the water.
The claim alone is not kept by `dive`: in a shut pool, a guest with a wristband could dive. No such guest
exists, but the claim does not say so. `Linked` does, through the wristbands. -/
def Linked (p : Pool) : Prop :=
  (∀ g, p.wet g = true → g ∈ p.bands) ∧ (p.shut = true → p.bands = ∅)

theorem linked_act {p q : Pool} (hI : Linked p) (hs : Act p q) : Linked q := by
  cases hs <;> grind [Linked]

/-! ### W3. From the invariant to the claim: R10, then R9 -/
example (p : Pool) (h : Relation.ReflTransGen Act morning p) (g : Fin 3) :
    p.shut = true → p.wet g = false := by
  have hI : Linked p := by
    induction h with
    | refl => simp [Linked, morning]
    | tail _ hs ih => exact linked_act ih hs
  grind [Linked]

end M366Guide
