/- Guide for H136 (Token-ring mutual exclusion is starvation-free).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
A hypothesis such as `h` or `next` in an entry is only there to finish the example; it shows what the
goal or the context became.
Part W: worked combinations on objects that are NOT the exercise's (a kitchen, a lamp, a dial).
Assumed: Lean basics (E001–E033).
-/
import Mathlib

open Fin.NatCast

namespace H136Guide

/-! ## The toy: a kitchen with a kettle and four cups -/

/-- `k.hot`: the water is hot. `k.cup q`: cup `q` is full. -/
structure Kitchen where
  hot : Bool
  cup : Fin 4 → Bool

/-- Heat the water. The guard is that it is cold. -/
def Heat (k k' : Kitchen) : Prop := k.hot = false ∧ k' = { k with hot := true }
/-- Fill cup `q`. The guard is that the water is hot. -/
def Pour (q : Fin 4) (k k' : Kitchen) : Prop :=
  k.hot = true ∧ k' = { k with cup := Function.update k.cup q true }
/-- Empty cup `q`. No guard. -/
def Drink (q : Fin 4) (k k' : Kitchen) : Prop := k' = { k with cup := Function.update k.cup q false }

/-- One thing happens in the kitchen. -/
inductive Act (k : Kitchen) : Kitchen → Prop
  | heat (k' : Kitchen) (h : Heat k k') : Act k k'
  | pour (q : Fin 4) (k' : Kitchen) (h : Pour q k k') : Act k k'
  | drink (q : Fin 4) (k' : Kitchen) (h : Drink q k k') : Act k k'

/-- The action `A` is possible in the kitchen `k`. -/
def Can (A : Kitchen → Kitchen → Prop) (k : Kitchen) : Prop := ∃ k', A k k'

/-- A day `x` (`x t` is the kitchen at time `t`) on which `A` is not put off forever. -/
def Keen (A : Kitchen → Kitchen → Prop) (x : ℕ → Kitchen) : Prop :=
  ∀ t, (∀ u ≥ t, Can A (x u)) → ∃ u ≥ t, A (x u) (x (u + 1))

/-! # Part R · Reference entries -/

/-! ## A fact about every time from `s` on -/

/-! ### R1. `induction k, hk using Nat.le_induction with …` · goal → two goals: at `s`, and from `k` to `k + 1`
`?_` leaves a case as a goal for later. You can also write its tactics right there, below `| base =>`. -/
example (P : ℕ → Prop) (s k : ℕ) (hk : k ≥ s) (h0 : P s) (hstep : ∀ j ≥ s, P j → P (j + 1)) : P k := by
  induction k, hk using Nat.le_induction with | base => ?_ | succ k hk ih => ?_
  · exact h0
  · exact hstep k hk ih

/-! ### R2. `rcases hr _ hp with h | h` · goal → two goals, one for each side of the rule's `∨`
`_` is an argument that Lean finds by itself, here `m`, from the type of `hp`. -/
example (P Q R : ℕ → Prop) (G : Prop) (hr : ∀ m, P m → Q m ∨ R m) (m : ℕ) (hp : P m)
    (hq : Q m → G) (hr' : R m → G) : G := by
  rcases hr _ hp with h | h
  · exact hq h
  · exact hr' h

/-! ### R3. `exact absurd h hn` · closes any goal from `h : A` and `hn : ¬A` -/
example (A G : Prop) (h : A) (hn : ¬A) : G := by
  exact absurd h hn

/-! ### R4. `omega` · closes a linear (in)equality over `ℕ`; `(by omega)` proves one inside a term -/
example (a b c : ℕ) (h₁ : b ≥ a) (h₂ : c ≥ b) : c + 1 ≥ a := by
  omega

example (P : ℕ → Prop) (t k : ℕ) (hk : k ≥ t) (hn : ∀ m ≥ t, ¬P m) : ¬P (k + 1) := by
  exact hn (k + 1) (by omega)

/-! ## Proof by contradiction, and fairness -/

/-! ### R5. `by_contra hc` · goal: `G` → `False`; context gains `hc : ¬G` -/
example (G : Prop) (next : ¬G → False) : G := by
  by_contra hc
  exact next hc

/-! ### R6. `have hn : ∀ k ≥ t, ¬P k := fun k hk h => hc ⟨k, hk, h⟩` · context gains "never", from "there is no time" -/
example (P : ℕ → Prop) (t : ℕ) (G : Prop) (hc : ¬∃ t' ≥ t, P t') (next : (∀ k ≥ t, ¬P k) → G) : G := by
  have hn : ∀ k ≥ t, ¬P k := fun k hk h => hc ⟨k, hk, h⟩
  exact next hn

/-! ### R7. `obtain ⟨u, hu, h⟩ := hf t (fun k hk => …)` · context gains the time `u` of a fair action
The function proves the premise of the fairness rule: possible at every time `k ≥ t`. -/
example (A : Kitchen → Kitchen → Prop) (x : ℕ → Kitchen) (hf : Keen A x) (t : ℕ) (G : Prop)
    (hcan : ∀ k ≥ t, Can A (x k)) (next : ∀ u ≥ t, A (x u) (x (u + 1)) → G) : G := by
  obtain ⟨u, hu, h⟩ := hf t (fun k hk => hcan k hk)
  exact next u hu h

/-! ## Phases of a run -/

/-! ### R8. `generalize hi : e = i` · goal: every `e` → a new name `i`; context gains `hi : e = i` -/
example (f : ℕ → ℕ) (t : ℕ) (P : ℕ → Prop) (h : ∀ i, f t = i → P (i + 1)) : P (f t + 1) := by
  generalize hi : f t = i
  exact h i hi

/-! ### R9. `apply rule (fun s => …) (fun s => …)` · goal → one goal per premise of the rule
You give the rule its two properties. Lean puts them into the premises. -/
example (x : ℕ → ℕ) (rule : ∀ (P Q : ℕ → Prop), (∀ s, P s → P (s + 1) ∨ Q (s + 1)) →
      (∀ s, P s → s < 9) → ∀ t, P (x t) → ∃ t' ≥ t, Q (x t')) :
    ∀ a, x a = 3 → ∃ b ≥ a, x b = 4 := by
  apply rule (fun s => s = 3) (fun s => s = 4)
  · intro s hs
    omega
  · intro s hs
    omega

/-! ### R10. `rcases h with ⟨_, h1, rfl⟩ | …` · goal → one goal per action; `rfl` puts the new state in place of `k'`
One pattern per constructor of `Act`, in order: the constructor's arguments, then the parts of its
action. `_` is the new state, which `rfl` removes. -/
example (k k' : Kitchen) (P : Kitchen → Prop) (h : Act k k')
    (a : P { k with hot := true }) (b : ∀ q, P { k with cup := Function.update k.cup q true })
    (c : ∀ q, P { k with cup := Function.update k.cup q false }) : P k' := by
  rcases h with ⟨_, h1, rfl⟩ | ⟨q, _, h1, rfl⟩ | ⟨q, _, rfl⟩
  · exact a
  · exact b q
  · exact c q

/-! ### R11. `grind` · closes a goal about fields of a new state
It computes the fields (`Function.update` too), splits the cases and uses the hypotheses. Your own
definitions stay closed to it: name the ones it should unfold, `grind [Heat]`. -/
example (k : Kitchen) (q r : Fin 4) (h : k.cup r = true) :
    { k with cup := Function.update k.cup q true }.cup r = true := by
  grind

example (k k' : Kitchen) (h : Heat k k') : k'.hot = true := by
  grind [Heat]

/-! ### R12. `exact ⟨_, h, rfl⟩` · closes "the action is possible": the guard, then `rfl`
Lean finds the new state `_` from the `rfl`, because the action says `k' = …`. -/
example (k : Kitchen) (q : Fin 4) (h : k.hot = true) : Can (Pour q) k := by
  exact ⟨_, h, rfl⟩

/-! ### R13. `cases hb : b with …` · goal → two goals, with `hb : b = true` and with `hb : b = false` -/
example (b : Bool) (G : Prop) (h1 : b = true → G) (h2 : b = false → G) : G := by
  cases hb : b with | true => ?_ | false => ?_
  · exact h1 hb
  · exact h2 hb

/-! ### R14. `obtain ⟨a, ha, h | h⟩ := hx t` · context gains a time `a`; one goal per possibility
Without `∨`, write `⟨a, ha, h⟩`. The other way round, `exact ⟨a, by omega, h⟩` proves `∃ t' ≥ t, P t'`. -/
example (P Q : ℕ → Prop) (t : ℕ) (G : Prop) (hx : ∀ t, ∃ t' ≥ t, P t' ∨ Q t')
    (n1 : ∀ a ≥ t, P a → G) (n2 : ∀ a ≥ t, Q a → G) : G := by
  obtain ⟨a, ha, h | h⟩ := hx t
  · exact n1 a ha h
  · exact n2 a ha h

example (P : ℕ → Prop) (t a b : ℕ) (ha : a ≥ t) (hb : b ≥ a) (h : P b) : ∃ t' ≥ t, P t' := by
  exact ⟨b, by omega, h⟩

/-! ## Counting around the ring `Fin n` -/

/-! ### R15. `push_cast` · goal: `↑(k + 1)` → `↑k + 1`, the cast moves inside the sum -/
example {n : ℕ} [NeZero n] (i : Fin n) (k : ℕ) (P : Fin n → Prop) (h : P (i + ((k : Fin n) + 1))) :
    P (i + ((k + 1 : ℕ) : Fin n)) := by
  push_cast
  exact h

/-! ### R16. `abel` · closes an equation that only rearranges `+` and `-`, in `Fin n` too -/
example {n : ℕ} [NeZero n] (a b : Fin n) : a + b + 1 = a + (b + 1) := by
  abel

example {n : ℕ} [NeZero n] (a b : Fin n) : a + (b - a) = b := by
  abel

/-! ### R17. `rw [Fin.cast_val_eq_self]` · goal: `↑↑a` → `a`, from `Fin n` to `ℕ` and back -/
example {n : ℕ} [NeZero n] (a : Fin n) (P : Fin n → Prop) (h : P a) : P ((a.val : ℕ) : Fin n) := by
  rw [Fin.cast_val_eq_self]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A lamp that is never switched off stays on: R1, R2, R3, R4
In each time step the lamp keeps its state, or somebody presses `off`. -/
example (lamp off : ℕ → Bool) (s : ℕ) (hr : ∀ k, lamp (k + 1) = lamp k ∨ off k = true)
    (h0 : lamp s = true) (hn : ∀ k ≥ s, ¬off k = true) : ∀ k ≥ s, lamp k = true := by
  intro k hk
  induction k, hk using Nat.le_induction with | base => ?_ | succ k hk ih => ?_
  · exact h0
  · rcases hr k with h | h
    · rw [h]
      exact ih
    · exact absurd h (hn k hk)

/-! ### W2. If heating is not put off forever, the water is hot at some time: R5, R6, R7, R12, R11
Suppose it is never hot. Then heating is always possible, so it happens. Then the water is hot. -/
example (x : ℕ → Kitchen) (hf : Keen Heat x) (t : ℕ) : ∃ u ≥ t, (x u).hot = true := by
  by_contra hc
  have hn : ∀ k ≥ t, ¬(x k).hot = true := fun k hk h => hc ⟨k, hk, h⟩
  have hcan : ∀ k ≥ t, Can Heat (x k) := by
    intro k hk
    have h1 := hn k hk
    exact ⟨_, by grind, rfl⟩
  obtain ⟨u, hu, h⟩ := hf t hcan
  have h2 : (x (u + 1)).hot = true := by grind [Heat]
  exact hn (u + 1) (by omega) h2

/-! ### W3. What one step can do to "the water is cold and cup `q` is full": R10, R11
Heating ends it, and so does drinking from cup `q`. The result must name both. -/
example (q : Fin 4) (k k' : Kitchen) (hP : k.hot = false ∧ k.cup q = true) (h : Act k k') :
    (k'.hot = false ∧ k'.cup q = true) ∨ k'.hot = true ∨ k'.cup q = false := by
  rcases h with ⟨_, h1, rfl⟩ | ⟨r, _, h1, rfl⟩ | ⟨r, _, rfl⟩
  all_goals grind

/-! ### W4. A dial that always goes one back later goes `k` back later: R14, R4, R15, R16 -/
example {n : ℕ} [NeZero n] (x : ℕ → Fin n) (h : ∀ t, ∃ t' ≥ t, x t' = x t - 1) (t k : ℕ) :
    ∃ t' ≥ t, x t' = x t - (k : Fin n) := by
  induction k with | zero => ?_ | succ k ih => ?_
  · exact ⟨t, by omega, by simp⟩
  · obtain ⟨a, ha, h1⟩ := ih
    obtain ⟨b, hb, h2⟩ := h a
    refine ⟨b, by omega, ?_⟩
    rw [h2, h1]
    push_cast
    abel

end H136Guide
