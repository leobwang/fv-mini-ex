/- Guide for M239 (A peephole optimizer for relational algebra is sound).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis such as `h` or `L` in an entry is only there to finish the example; it shows what the goal
became.
The entries on datatypes use a toy language of signals (`Sig n`, its value `val`, a smart constructor
`mkGain`, that is, a function that builds a node but simplifies it first, and an optimizer `fuse`),
NOT the exercise's queries; every tactic behaves the same on both.
Part W: worked combinations on the toy language and on plain sets.
Assumed: Lean basics.
-/
import Mathlib

namespace M239Guide

/-! ## Toy objects used by the entries (not the exercise's) -/

/-- Signals with `n` channels: an input, an amplifier, two signals side by side. The index `n` is a
part of the type, and `join` changes it. -/
inductive Sig : ℕ → Type
  | inp (n : ℕ) : Sig n
  | gain {n : ℕ} (c : ℤ) (s : Sig n) : Sig n
  | join {n m : ℕ} (s : Sig n) (t : Sig m) : Sig (n + m)

/-- The channel values when every input channel carries `x`. -/
def val (x : ℤ) : {n : ℕ} → Sig n → List ℤ
  | _, .inp n => List.replicate n x
  | _, .gain c s => (val x s).map (fun y => c * y)
  | _, .join s t => val x s ++ val x t

/-- Smart constructor for `gain`: merges with a `gain` that is already on top. -/
def mkGain {n : ℕ} (c : ℤ) : Sig n → Sig n
  | .gain d s => .gain (c * d) s
  | s => .gain c s

/-- Merge stacked amplifiers, bottom-up. -/
def fuse : {n : ℕ} → Sig n → Sig n
  | _, .inp n => .inp n
  | _, .gain c s => mkGain c (fuse s)
  | _, .join s t => .join (fuse s) (fuse t)

/-! # Part R · Reference entries -/

/-! ## The helpers: a case split on the subterm -/

/-! ### R1. `cases s with | gain d s => … | _ => …` · goal list: one goal per constructor, no IH
`| _ => tac` runs `tac` on each constructor you did not name; its arguments get names with `✝`.
Lean finds the index by itself: in the `join` case `n` has become `n✝ + m✝`. -/
example (P : {n : ℕ} → Sig n → Prop) (hi : ∀ n, P (.inp n))
    (hg : ∀ {n : ℕ} (d : ℤ) (s : Sig n), P (.gain d s))
    (hj : ∀ {n m : ℕ} (s : Sig n) (t : Sig m), P (.join s t)) {n : ℕ} (s : Sig n) : P s := by
  cases s with
    | gain d s => ?_
    | _ => ?_
  exact hg d s
  exact hi n
  exact hj _ _

/-! ### R2. `rfl` · closes an equation whose two sides compute to the same term
On `.inp n` the match in `mkGain` takes its last arm. On a variable `s` it cannot choose: use R1 first. -/
example (x c : ℤ) (n : ℕ) : val x (mkGain c (.inp n)) = val x (.gain c (.inp n)) := by
  rfl

example {α β γ δ : Type} (t : α → β) (g : γ → α) (f : δ → γ) : (t ∘ g) ∘ f = t ∘ (g ∘ f) := by
  rfl

/-! ## Equality of sets -/

/-! ### R3. `ext a` (lemma `Set.ext`) · goal `S = T` → context gains `a`, goal is `a ∈ S ↔ a ∈ T` -/
example {α : Type} (S T : Set α) (h : ∀ a, a ∈ S ↔ a ∈ T) : S = T := by
  ext a
  exact h a

/-! ### R4. `simp only [f, Set.mem_setOf_eq, Bool.and_eq_true]` · goal: compute, one lemma at a time
`simp [f]` uses the last two by itself. -/
example (x c d : ℤ) {n : ℕ} (s : Sig n) (P : List ℤ → Prop)
    (h : P ((val x s).map (fun y => c * d * y))) : P (val x (mkGain c (.gain d s))) := by
  simp only [mkGain]
  simp only [val]
  exact h

example {α : Type} (p : α → Prop) (a : α) (P : Prop → Prop) (h : P (p a)) : P (a ∈ {x | p x}) := by
  simp only [Set.mem_setOf_eq]
  exact h

example (a b : Bool) (P : Prop → Prop) (h : P (a = true ∧ b = true)) : P ((a && b) = true) := by
  simp only [Bool.and_eq_true]
  exact h

/-! ### R5. `tauto` · closes a goal that holds by the logic of `∧ ∨ ¬ → ↔` alone -/
example (A B C : Prop) : (A ∧ B) ∧ C ↔ B ∧ C ∧ A := by
  tauto

/-! ### R6. `Set.image_image` · `g '' (f '' s) = (fun x => g (f x)) '' s` · goal: two images → one
`f '' s` is the set of all `f x` with `x ∈ s`. -/
example {α β γ : Type} (g : β → γ) (f : α → β) (s : Set α) (P : Set γ → Prop)
    (h : P ((fun x => g (f x)) '' s)) : P (g '' (f '' s)) := by
  rw [Set.image_image]
  exact h

/-! ## The optimizer: induction on the term -/

/-! ### R7. `induction s with | inp n => … | gain c s ih => … | join s t ihs iht => …` · goal list:
one goal per constructor, one IH per recursive argument, each at that argument's own index -/
example (P : {n : ℕ} → Sig n → Prop) (hi : ∀ n, P (.inp n))
    (hg : ∀ {n : ℕ} (c : ℤ) (s : Sig n), P s → P (.gain c s))
    (hj : ∀ {n m : ℕ} (s : Sig n) (t : Sig m), P s → P t → P (.join s t)) {n : ℕ} (s : Sig n) :
    P s := by
  induction s with
    | inp n => ?_
    | gain c s ih => ?_
    | join s t ihs iht => ?_
  exact hi n
  exact hg c s ih
  exact hj s t ihs iht

/-! ### R8. `simp only [f, L, g, ih]` · goal, shown one lemma at a time
`f`'s equation on a constructor (`fuse (.gain c s) = mkGain c (fuse s)`), then your own lemma `L` about
the smart constructor, then `g`'s equation (`val`), then the IH, which closes the goal. -/
example (x c : ℤ) {n : ℕ} (s : Sig n)
    (L : ∀ {k : ℕ} (d : ℤ) (r : Sig k), val x (mkGain d r) = val x (.gain d r))
    (ih : val x (fuse s) = val x s) : val x (fuse (.gain c s)) = val x (.gain c s) := by
  simp only [fuse]
  simp only [L]
  simp only [val]
  simp only [ih]

/-! ### R9. `simp only [f, g, ihs, iht]` · the same for a constructor that `f` only rebuilds -/
example (x : ℤ) {n m : ℕ} (s : Sig n) (t : Sig m) (ihs : val x (fuse s) = val x s)
    (iht : val x (fuse t) = val x t) : val x (fuse (.join s t)) = val x (.join s t) := by
  simp only [fuse]
  simp only [val]
  simp only [ihs, iht]

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Two set-builder sets with the same members: R3, R4, R5 -/
example (S : Set ℤ) (a b : ℤ → Bool) :
    {x | x ∈ {y | y ∈ S ∨ b y = true} ∧ a x = true} =
      {x | (x ∈ S ∧ a x = true) ∨ (a x && b x) = true} := by
  ext x
  simp only [Set.mem_setOf_eq, Bool.and_eq_true]
  tauto

/-! ### W2. Two prefixes in a row are one prefix: R6, then R2 -/
example (S : Set (List ℕ)) :
    (fun l => [1] ++ l) '' ((fun l => [2] ++ l) '' S) = (fun l => [1, 2] ++ l) '' S := by
  rw [Set.image_image]
  rfl

/-! ### W3. The smart constructor keeps the value, for EVERY `s`: R1; R4 on `gain`, R2 on the rest -/
theorem val_mkGain (x c : ℤ) {n : ℕ} (s : Sig n) : val x (mkGain c s) = val x (.gain c s) := by
  cases s with
  | gain d s => simp [mkGain, val]
  | _ => rfl

/-! ### W4. The optimizer keeps the value: R7; R2 on the leaf; R8 with W3 on `gain`; R9 on `join` -/
example (x : ℤ) {n : ℕ} (s : Sig n) : val x (fuse s) = val x s := by
  induction s with
  | inp n => rfl
  | gain c s ih => simp only [fuse, val_mkGain, val, ih]
  | join s t ihs iht => simp only [fuse, val, ihs, iht]

end M239Guide
