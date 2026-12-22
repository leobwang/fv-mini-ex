/- Guide for H216 (RCU grace periods: no reader touches freed memory).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal". A hypothesis `k` in an entry is only there to finish the
example; it shows what the goal became.
Part W: worked combinations on an object that is NOT the exercise's (a shop with numbered tickets).
Assumed: Lean basics.
-/
import Mathlib.Logic.Relation
import Mathlib.Logic.Function.Basic
import Mathlib.Data.Fintype.Card

namespace H216Guide

/-! ## The guide's own step relation: a shop where customers draw numbered tickets
`next` is the number on the next ticket, `waiting` holds the tickets of the customers in the shop, and
`served` the tickets that are done. -/
structure Shop where
  next : ℕ
  waiting : Finset ℕ
  served : Finset ℕ

def opening : Shop := { next := 0, waiting := ∅, served := ∅ }

/-- One action in the shop `p`: a customer draws the next ticket, or the clerk serves the ticket `t`. -/
inductive Act (p : Shop) : Shop → Prop
  | take : Act p { p with next := p.next + 1, waiting := insert p.next p.waiting }
  | serve (t : ℕ) (h : t ∈ p.waiting) :
      Act p { p with waiting := p.waiting.erase t, served := insert t p.served }

/-! # Part R · Reference entries -/

/-! ## Giving a run, step by step -/

/-! ### R1. `have h1 : … := h0.tail hbc` · context gains a run that is one step longer
`h0.tail` is short for `Relation.ReflTransGen.tail h0`. -/
example {α : Type} (r : α → α → Prop) (a b c : α) (G : Prop) (h0 : Relation.ReflTransGen r a b)
    (hbc : r b c) (k : Relation.ReflTransGen r a c → G) : G := by
  have h1 : Relation.ReflTransGen r a c := h0.tail hbc
  exact k h1

/-! ### R2. `.serve 0 (by simp)` · closes a goal `Act p q`: names the action, its ticket, and proves its condition
`.serve` is short for `Act.serve`. An action without a condition is just its name: `.take`. -/
example : Act { next := 1, waiting := {0}, served := ∅ }
    { next := 1, waiting := ({0} : Finset ℕ).erase 0, served := insert 0 ∅ } := by
  exact .serve 0 (by simp)

/-! ### R3. `Function.update_self` · goal: `f` changed at `a`, read at `a` → the new value
`simp` uses it by itself, so `by simp` proves a condition such as `Function.update f a true a ≠ false`. -/
example (f : Fin 3 → Bool) (a : Fin 3) (v : Bool) (P : Bool → Prop) (k : P v) :
    P (Function.update f a v a) := by
  rw [Function.update_self]
  exact k
example (f : Fin 3 → Bool) (a : Fin 3) : Function.update f a true a ≠ false := by
  simp

/-! ### R4. `exact ⟨_, h, by simp⟩` · closes `∃ x, R x ∧ Q x`: Lean reads the witness `_` off `h` -/
example (R : Shop → Prop) (h : R { next := 2, waiting := {1}, served := {0} }) :
    ∃ x, R x ∧ 1 ∈ x.waiting := by
  exact ⟨_, h, by simp⟩

/-! ## One action, every case -/

/-! ### R5. `cases hs` · goal → one goal per action that `hs` may be; context gains its condition `h`
The next state is replaced everywhere by what that action produces. -/
example (p q : Shop) (Q : Shop → Prop) (hs : Act p q)
    (k1 : Q { p with next := p.next + 1, waiting := insert p.next p.waiting })
    (k2 : ∀ t, t ∈ p.waiting → Q { p with waiting := p.waiting.erase t, served := insert t p.served }) :
    Q q := by
  cases hs
  case take => exact k1
  case serve t h => exact k2 t h

/-! ### R6. `Function.update_apply` · goal: a read of a changed function → an `if` -/
example (f : ℕ → Finset ℕ) (a b : ℕ) (S : Finset ℕ) (P : Finset ℕ → Prop) (k : P (if b = a then S else f b)) :
    P (Function.update f a S b) := by
  simp only [Function.update_apply]
  exact k

/-! ### R7. `Finset.mem_filter` · goal: membership in "all `i` with …" → the condition itself
`Finset.mem_univ` and `true_and` remove the part `i ∈ Finset.univ`. -/
example (f : Fin 3 → Bool) (i : Fin 3) (k : f i ≠ false) :
    i ∈ Finset.univ.filter (fun j => f j ≠ false) := by
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact k

/-! ### R8. `Finset.mem_erase`, `Finset.mem_insert` · goal: membership after a change → `∧` or `∨` -/
example (S : Finset ℕ) (a b : ℕ) (k : b ≠ a ∧ b ∈ S) : b ∈ S.erase a := by
  rw [Finset.mem_erase]
  exact k
example (S : Finset ℕ) (a b : ℕ) (k : b = a ∨ b ∈ S) : b ∈ insert a S := by
  rw [Finset.mem_insert]
  exact k

/-! ### R9. `grind [D]` · closes a goal that follows by unfolding `D`, using the hypotheses and splitting cases
It does the work of R6, R7 and R8 by itself. Here it unfolds `Small`. -/
def Small (p : Shop) : Prop := ∀ t ∈ p.waiting, t < p.next
example (p : Shop) (t : ℕ) (hp : Small p) :
    Small { p with waiting := p.waiting.erase t, served := insert t p.served } := by
  grind [Small]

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

/-! ## Reaching a state from here -/

/-! ### R11. `obtain ⟨h1, h2, h3⟩ := hI` · context: a conjunction → its parts, by name -/
example (A B C G : Prop) (hI : A ∧ B ∧ C) (k : B → G) : G := by
  obtain ⟨h1, h2, h3⟩ := hI
  exact k h2

/-! ### R12. `induction k generalizing p with | zero => … | succ k ih => …` · goal → `0` and `k + 1`
`generalizing p` puts `∀ p` into `ih`, so that `ih` can be used at another state. The second example stops
inside the second goal. -/
example (Q : Shop → Prop) (m : Shop → ℕ) (k : ℕ) (p : Shop) (hk : m p = k)
    (k0 : ∀ q, m q = 0 → Q q) (k1 : ∀ j, (∀ q, m q = j → Q q) → ∀ q, m q = j + 1 → Q q) : Q p := by
  induction k generalizing p with
  | zero => exact k0 p hk
  | succ k ih => exact k1 k ih p hk
example (Q : Shop → Prop) (m : Shop → ℕ) (k : ℕ) (p : Shop) (hk : m p = k)
    (k0 : ∀ q, m q = 0 → Q q) (k1 : ∀ j, (∀ q, m q = j → Q q) → ∀ q, m q = j + 1 → Q q) : Q p := by
  induction k generalizing p
  · exact k0 p hk
  rename_i k ih
  exact k1 k ih p hk

/-! ### R13. `Finset.card_eq_zero.mp hk` · context gains: a set with 0 elements is empty -/
example {α : Type} (S : Finset α) (G : Prop) (hk : S.card = 0) (k : S = ∅ → G) : G := by
  have he := Finset.card_eq_zero.mp hk
  exact k he

/-! ### R14. `rw [← Finset.card_pos]` · goal: `S.Nonempty` → `0 < S.card`, which `omega` can prove -/
example {α : Type} (S : Finset α) (j : ℕ) (hk : S.card = j + 1) : S.Nonempty := by
  rw [← Finset.card_pos]
  omega

/-! ### R15. `obtain ⟨i, hi⟩ := hn` · context: `S.Nonempty` → an element `i` with `hi : i ∈ S`
`obtain ⟨i, hi⟩ : S.Nonempty := by …` proves the fact and takes it apart in one step. -/
example {α : Type} (S : Finset α) (G : Prop) (hn : S.Nonempty) (k : ∀ i ∈ S, G) : G := by
  obtain ⟨i, hi⟩ := hn
  exact k i hi

/-! ### R16. `Finset.card_erase_of_mem` · goal: the size after an `erase` → the old size minus 1 -/
example (S : Finset ℕ) (a : ℕ) (P : ℕ → Prop) (ha : a ∈ S) (k : P (S.card - 1)) : P (S.erase a).card := by
  rw [Finset.card_erase_of_mem ha]
  exact k

/-! ### R17. `.head hab hbc`, `.single hab` · close a goal `ReflTransGen r a c`: put a step in front of a run, or
use one step as a run -/
example {α : Type} (r : α → α → Prop) (a b c : α) (hab : r a b) (hbc : Relation.ReflTransGen r b c) :
    Relation.ReflTransGen r a c := by
  exact .head hab hbc
example {α : Type} (r : α → α → Prop) (a b : α) (hab : r a b) : Relation.ReflTransGen r a b := by
  exact .single hab

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A run of two actions, then a third one from there: ticket 0 is served while ticket 1 waits. R1–R4 -/
example : ∃ p q, Relation.ReflTransGen Act opening p ∧ p.served = ∅ ∧ Act p q ∧ q.served = {0} ∧ 1 ∈ q.waiting := by
  have h0 : Relation.ReflTransGen Act opening opening := .refl
  have h1 : Relation.ReflTransGen Act opening { next := 1, waiting := {0}, served := ∅ } := h0.tail .take
  have h2 : Relation.ReflTransGen Act opening { next := 2, waiting := {1, 0}, served := ∅ } := h1.tail .take
  exact ⟨_, _, h2, rfl, .serve 0 (by simp), by simp, by simp⟩

/-! ### W2. An invariant for the shop. Claim: no ticket is waiting and served at the same time.
The claim alone is not kept by `take`: the next number could be one that was served long ago. No such state is
reachable, because `next` only grows, but the claim does not say so. `Tidy` does. -/
def Tidy (p : Shop) : Prop :=
  (∀ t ∈ p.waiting, t ∉ p.served) ∧ (∀ t ∈ p.waiting, t < p.next) ∧ (∀ t ∈ p.served, t < p.next)

theorem tidy_act {p q : Shop} (hI : Tidy p) (hs : Act p q) : Tidy q := by
  cases hs <;> grind [Tidy]

/-! ### W3. From the invariant to the claim: R10, then R9 -/
example (p : Shop) (h : Relation.ReflTransGen Act opening p) (t : ℕ) : t ∈ p.waiting → t ∉ p.served := by
  have hI : Tidy p := by
    induction h with
    | refl => simp [Tidy, opening]
    | tail _ hs ih => exact tidy_act ih hs
  grind [Tidy]

/-! ### W4. From every state the clerk can empty the shop: one action per ticket, so induct on their number.
R12–R17. The case `k + 1` is a lemma of its own, so that you can step through it. -/
theorem empty_succ (k : ℕ)
    (ih : ∀ p : Shop, p.waiting.card = k → ∃ q, Relation.ReflTransGen Act p q ∧ q.waiting = ∅)
    (p : Shop) (hk : p.waiting.card = k + 1) : ∃ q, Relation.ReflTransGen Act p q ∧ q.waiting = ∅ := by
  obtain ⟨t, ht⟩ : p.waiting.Nonempty := by
    rw [← Finset.card_pos]
    omega
  have hs := Act.serve t ht
  have hc : (p.waiting.erase t).card = k := by
    rw [Finset.card_erase_of_mem ht]
    omega
  obtain ⟨q, hq, he⟩ := ih { p with waiting := p.waiting.erase t, served := insert t p.served } hc
  exact ⟨q, .head hs hq, he⟩
example (k : ℕ) (p : Shop) (hk : p.waiting.card = k) :
    ∃ q, Relation.ReflTransGen Act p q ∧ q.waiting = ∅ := by
  induction k generalizing p with
  | zero => exact ⟨p, .refl, Finset.card_eq_zero.mp hk⟩
  | succ k ih => exact empty_succ k ih p hk

end H216Guide
