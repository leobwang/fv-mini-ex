/- Guide for M393 (STRIPS planning and the delete relaxation).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. In a step that
changes the context, the goal is `G`, and `g` is only there to finish the example.
Part W: worked combinations on a cash machine (`take`, `takeAll`), which is NOT the exercise's planner.
Assumed: Lean basics.
-/
import Mathlib

namespace M393Guide

/-- Take `k` coins out of `n`; `none` if there are too few. -/
def take (k n : ℕ) : Option ℕ :=
  if k ≤ n then some (n - k) else none

/-- Take several amounts, one after the other. -/
def takeAll (ks : List ℕ) (n : ℕ) : Option ℕ :=
  ks.foldlM (fun n k => take k n) n

/-- A filter that throws away the elements of `drop`. -/
structure Filter (ι : Type) where
  size : ℕ
  drop : Finset ι

/-- The same filter, throwing away nothing. -/
def keepAll {ι : Type} (c : Filter ι) : Filter ι := { c with drop := ∅ }

/-! # Part R · Reference entries -/

/-! ## Runs of a list -/

/-! ### R1. `induction xs generalizing s with …` · goal → one goal for `[]`, one for `a :: xs`
`generalizing s` makes `ih` hold for every `s`, not only for the current one. In your proof, write
`induction xs generalizing s with | nil => … | cons a xs ih => …`: that names `a`, `xs` and `ih`. Here
`rename_i` names them afterwards, so that each goal shows up on its own in the infoview. -/
example {α σ : Type} (P : List α → σ → Prop) (h0 : ∀ s, P [] s)
    (h1 : ∀ a xs, (∀ s, P xs s) → ∀ s, P (a :: xs) s) (xs : List α) (s : σ) : P xs s := by
  induction xs generalizing s
  exact h0 s
  rename_i a xs ih
  exact h1 a xs ih s

/-! ### R2. `rw [List.foldlM_nil, Option.pure_def] at h` · context: a run of `[]` ends where it starts -/
example {α σ : Type} (f : σ → α → Option σ) (s t : σ) (G : Prop) (g : some s = some t → G)
    (h : List.foldlM f s [] = some t) : G := by
  rw [List.foldlM_nil] at h
  rw [Option.pure_def] at h
  exact g h

/-! ### R3. `obtain rfl := Option.some.inj h` · `h : some x = some y` → `y` is replaced by `x` everywhere -/
example {σ : Type} (P : σ → Prop) (x y : σ) (hx : P x) (h : some x = some y) : P y := by
  obtain rfl := Option.some.inj h
  exact hx

/-! ### R4. `exact ⟨v, rfl, hv⟩` · closes `∃ y, e = some y ∧ Q y` when `e` computes to `some v` -/
example (Q : ℕ → Prop) (n : ℕ) (hv : Q n) : ∃ m, takeAll [] n = some m ∧ Q m := by
  exact ⟨n, rfl, hv⟩

/-! ### R5. `rw [List.foldlM_cons, Option.bind_eq_bind] at h` · context: first step, then the rest -/
example {α σ : Type} (f : σ → α → Option σ) (a : α) (xs : List α) (s t : σ) (G : Prop)
    (g : ((f s a).bind fun u => List.foldlM f u xs) = some t → G)
    (h : List.foldlM f s (a :: xs) = some t) : G := by
  rw [List.foldlM_cons, Option.bind_eq_bind] at h
  exact g h

/-! ### R6. `rw [Option.bind_eq_some_iff] at h`, then `obtain` · context: the value in the middle, named -/
example {σ τ : Type} (x : Option σ) (k : σ → Option τ) (t : τ) (G : Prop)
    (g : ∀ u, x = some u → k u = some t → G) (h : x.bind k = some t) : G := by
  rw [Option.bind_eq_some_iff] at h
  obtain ⟨u, hu, hrest⟩ := h
  exact g u hu hrest

/-! ## One step with an `if` -/

/-! ### R7. `split_ifs at h with hc` · one goal per branch; `none = some y` is impossible, so it is closed -/
example {σ : Type} (c : Prop) [Decidable c] (x y : σ) (G : Prop) (g : c → some x = some y → G)
    (h : (if c then some x else none) = some y) : G := by
  split_ifs at h with hc
  exact g hc h

/-! ### R8. `refine ⟨_, if_pos hc, ?_⟩` · goal: the `if` takes its first branch, which fills in the witness -/
example (Q : ℕ → Prop) (k n : ℕ) (hk : k ≤ n) (h : Q (n - k)) : ∃ m, take k n = some m ∧ Q m := by
  refine ⟨_, if_pos hk, ?_⟩
  exact h

/-! ## Finite sets -/

/-! ### R9. `h₁.trans h₂`, `Finset.Subset.rfl` · chain two inclusions; every set is included in itself -/
example {ι : Type} (A B C : Finset ι) (h₁ : A ⊆ B) (h₂ : B ⊆ C) : A ⊆ C := by
  exact h₁.trans h₂

example {ι : Type} (A : Finset ι) : A ⊆ A := by
  exact Finset.Subset.rfl

/-! ### R10. `simp only [keepAll, Finset.sdiff_empty]` · goal: open a definition, then `B \ ∅` → `B` -/
example {ι : Type} [DecidableEq ι] (P : Finset ι → Prop) (B : Finset ι) (c : Filter ι) (h : P B) :
    P (B \ (keepAll c).drop) := by
  simp only [keepAll]
  simp only [Finset.sdiff_empty]
  exact h

/-! ### R11. `Finset.union_subset_union_left`, `Finset.sdiff_subset` · goal: compare the left parts only -/
example {ι : Type} [DecidableEq ι] (A D C : Finset ι) : A \ D ∪ C ⊆ A ∪ C := by
  refine Finset.union_subset_union_left ?_
  exact Finset.sdiff_subset

/-! ## Running forward, and negations -/

/-! ### R12. `rw [List.foldlM_cons, hu, Option.bind_eq_bind, Option.bind_some]` · goal: run a known first step
`List.map_cons` first brings a mapped list into the form `_ :: _`. -/
example {α β σ : Type} (f : σ → β → Option σ) (r : α → β) (a : α) (xs : List α) (s u : σ)
    (P : Option σ → Prop) (hu : f s (r a) = some u) (h : P (List.foldlM f u (List.map r xs))) :
    P (List.foldlM f s (List.map r (a :: xs))) := by
  rw [List.map_cons]
  rw [List.foldlM_cons, hu, Option.bind_eq_bind, Option.bind_some]
  exact h

/-! ### R13. `rintro x hx ⟨t, h₁, h₂⟩` · goal `∀ x, A x → ¬ ∃ t, …` → `False`; context gains all the parts -/
example {α β : Type} (A : α → Prop) (B C : α → β → Prop) (g : ∀ x t, A x → B x t → C x t → False) :
    ∀ x, A x → ¬ ∃ t, B x t ∧ C x t := by
  rintro x hx ⟨t, h₁, h₂⟩
  exact g x t hx h₁ h₂

/-! ### R14. `decide` · runs a concrete computation and closes the goal; `∧` is fine too -/
example : takeAll [3, 4] 10 = some 3 ∧ takeAll [8, 4] 10 = none := by
  decide

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. One step backwards: `unfold`, then R7, R3 -/
theorem take_le (k n m : ℕ) (h : take k n = some m) : m ≤ n := by
  unfold take at h
  split_ifs at h with hk
  obtain rfl := Option.some.inj h
  exact Nat.sub_le n k

/-! ### W2. The `k :: ks` case of an induction over a run: R5, R6, then one step (W1) and `ih` -/
theorem takeAll_cons_le (k : ℕ) (ks : List ℕ) (n m : ℕ) (ih : ∀ n, takeAll ks n = some m → m ≤ n)
    (h : takeAll (k :: ks) n = some m) : m ≤ n := by
  rw [takeAll, List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨u, hu, hrest⟩ := h
  have hle : u ≤ n := take_le k n u hu
  exact (ih u hrest).trans hle

/-! ### W3. The whole induction: R1, then R2 and R3 for `[]`, and W2 for `k :: ks` -/
example (ks : List ℕ) (n m : ℕ) (h : takeAll ks n = some m) : m ≤ n := by
  induction ks generalizing n with
  | nil =>
    rw [takeAll, List.foldlM_nil, Option.pure_def] at h
    obtain rfl := Option.some.inj h
    exact Nat.le_refl n
  | cons k ks ih => exact takeAll_cons_le k ks n m ih h

end M393Guide
