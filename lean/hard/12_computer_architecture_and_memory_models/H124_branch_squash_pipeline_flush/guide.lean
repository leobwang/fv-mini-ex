/- Guide for H124 (Burch-Dill flushing for a 2-stage pipeline with branch squash).
Part R: one reference entry per tactic the exercise needs, stated with typed placeholders. Put the
cursor before and after the step to see the proof state change in the infoview. `P` stands for "the
rest of your goal": the step changes only the part shown inside `P (…)`. A hypothesis `g` in an entry is
only there to finish the example; it shows what the goal became.
The entries use the guide's own objects below, NOT the exercise's machine: an office `Desk` with a tray
that holds at most one numbered paper.
Part W: worked combinations on objects that are NOT the exercise's, such as a hiker who rests on some days.
Assumed: Lean basics (E001–E033), in particular `structure`, `inductive`, `match` and `induction`.
-/
import Mathlib.Logic.Function.Basic

namespace H124Guide

/-- A paper is a memo or a form with two entries. -/
inductive Paper where
  | memo (w : Nat)
  | form (a b : Nat)

/-- A desk: how many papers have come in so far, and a tray with at most one paper and its number. -/
structure Desk where
  seen : Nat
  tray : Option (Nat × Paper)

/-- A form with two equal entries is urgent, and gets the number `n + 100`. Nothing else is. -/
def urgent : Option (Nat × Paper) → Option Nat
  | some (n, .form a b) => if a = b then some (n + 100) else none
  | _ => none

/-- The number on the paper in the tray; 0 for an empty tray. -/
def label (d : Desk) : Nat :=
  match d.tray with
  | some (n, _) => n
  | none => 0

/-- Papers are numbered from 0 as they come in, paper 0 never stays in the tray, and the tray holds the
newest paper. -/
def Numbered (d : Desk) : Prop := ∀ n x, d.tray = some (n, x) → 0 < n ∧ d.seen = n + 1

/-- 1 if the paper in the tray is urgent, and 0 otherwise. -/
def bell (d : Desk) : Nat :=
  match urgent d.tray with
  | some _ => 1
  | none => 0

/-- `twice n s` adds 2 to `s`, `n` times. The first addition is done first. -/
def twice : Nat → Nat → Nat
  | 0, s => s
  | n + 1, s => twice n (s + 2)

/-! # Part R · Reference entries -/

/-! ## Definitions by `match` -/

/-! ### R1. `unfold f` · goal: the name `f` → its body, here a `match` -/
example (d : Desk) (P : Nat → Prop)
    (g : P (match urgent d.tray with | some _ => 1 | none => 0)) : P (bell d) := by
  unfold bell
  exact g

/-! ### R2. `split`, then `rename_i` · goal list: one goal per branch of the `match`
Each goal gets an equation that says which branch it is. Its name has a `✝`, so you cannot type it;
`rename_i t ht` names the last two such hypotheses. All `match`es on the same expression, written
in the same way, are decided at once. -/
example (d : Desk) (P : Nat → Nat → Prop) (g₁ : ∀ t, urgent d.tray = some t → P t 0)
    (g₂ : urgent d.tray = none → P 7 1) :
    P (match urgent d.tray with | some t => t | none => 7)
      (match urgent d.tray with | some _ => 0 | none => 1) := by
  split
  rename_i t ht
  exact g₁ t ht
  rename_i ht
  exact g₂ ht

/-! ## A statement about the paper in the tray -/

/-! ### R3. `intro n x hx` · goal `∀ n x, A → B` → context gains `n x` and `hx : A`
`Numbered` is a name for such a statement. `intro` looks through the name; no `unfold` is needed. -/
example (m : Nat) (o : Option (Nat × Paper)) (g : ∀ n x, o = some (n, x) → 0 < n ∧ m = n + 1) :
    Numbered { seen := m, tray := o } := by
  intro n x hx
  exact g n x hx

/-! ### R4. `contradiction` · closes the goal when a hypothesis is impossible
It computes far enough to see that `none` is not `some _`, and that `1` is not `0`. -/
example (m n : Nat) (x : Paper) (G : Prop) (hx : (Desk.mk m none).tray = some (n, x)) : G := by
  contradiction
example (n w t : Nat) (G : Prop) (h : urgent (some (n, .memo w)) = some t) : G := by
  contradiction
example (G : Prop) (h : (1 : Nat) = 0) : G := by
  contradiction

/-! ### R5. `cases h` with `h : some (a, b) = some (c, d)` · context: `c` is `a` and `d` is `b` everywhere -/
example (m n : Nat) (x y : Paper) (P : Nat → Paper → Prop) (g : P m x)
    (h : some (m, x) = some (n, y)) : P n y := by
  cases h
  exact g

/-! ## Taking a state apart -/

/-! ### R6. `obtain ⟨m, _ | ⟨n, x⟩⟩ := d` · goal → one goal per possible tray
`⟨m, …⟩` names the fields; `_ | ⟨n, x⟩` splits the `Option` into `none` and `some (n, x)`. -/
example (P : Desk → Prop) (g₁ : ∀ m, P ⟨m, none⟩) (g₂ : ∀ m n x, P ⟨m, some (n, x)⟩) (d : Desk) :
    P d := by
  obtain ⟨m, _ | ⟨n, x⟩⟩ := d
  exact g₁ m
  exact g₂ m n x

/-! ### R7. `cases x with | form a b => … | _ => …` · goal → one goal per kind of paper
The branch `| _ =>` runs its tactics on every kind that is not listed. In the exercise, write the tactics
of each branch directly after its `=>`, in place of `?_`. -/
example (P : Paper → Prop) (g₁ : ∀ a b, P (.form a b)) (g₂ : ∀ w, P (.memo w)) (x : Paper) : P x := by
  cases x with | form a b => ?_ | _ => ?_
  · exact g₁ a b
  · exact g₂ _

/-! ### R8. `simp [f] at h` · context: `h` is evaluated
An equation `(if a = b then some s else none) = some t` becomes the two facts it means; one with
`= none` becomes the negated condition. -/
example (a b n t : Nat) (G : Prop) (h : urgent (some (n, .form a b)) = some t)
    (g : a = b ∧ n + 100 = t → G) : G := by
  simp [urgent] at h
  exact g h
example (a b n : Nat) (G : Prop) (h : urgent (some (n, .form a b)) = none) (g : ¬a = b → G) : G := by
  simp [urgent] at h
  exact g h

/-! ### R9. `obtain ⟨h₁, h₂⟩ := h` · context: `h : A ∧ B` → `h₁ : A`, `h₂ : B` -/
example (A B G : Prop) (h : A ∧ B) (g : A → B → G) : G := by
  obtain ⟨h₁, h₂⟩ := h
  exact g h₁ h₂

/-! ### R10. `simp [f, h]` · goal: `f` is evaluated, and `h` decides its `if` and rewrites -/
example (a b n t : Nat) (P : Option Nat → Prop) (hab : a = b) (ht : n + 100 = t) (g : P (some t)) :
    P (urgent (some (n, .form a b))) := by
  simp [urgent, hab, ht]
  exact g
example (a b n : Nat) (P : Option Nat → Prop) (hab : ¬a = b) (g : P none) :
    P (urgent (some (n, .form a b))) := by
  simp [urgent, hab]
  exact g

/-! ### R11. `obtain ⟨_, rfl⟩ := h n x rfl` · context: use a `∀`, then substitute the equation it gives
The `rfl` in `h n x rfl` proves the premise `some (n, x) = some (n, x)`. The pattern `rfl` stands for the
equation `m = n + 1`: `m` disappears and `n + 1` takes its place. The pattern `_` keeps a fact without a name. -/
example (m n : Nat) (x : Paper) (P : Desk → Prop) (h : Numbered ⟨m, some (n, x)⟩)
    (g : P ⟨n + 1, some (n, x)⟩) : P ⟨m, some (n, x)⟩ := by
  obtain ⟨_, rfl⟩ := h n x rfl
  exact g

/-! ### R12. `cases l[i]?` · goal → one goal for `none`, one for `some _`, in place of the expression
Unlike `split` (R2), it also finds the expression where it is written differently but computes to the same. -/
example (l : List Nat) (i : Nat) (P : Option Nat → Prop) (g₁ : P none) (g₂ : ∀ v, P (some v)) :
    P l[i]? := by
  cases l[i]?
  exact g₁
  exact g₂ _

/-! ## Rewriting with lemmas and equations -/

/-! ### R13. `rw [lem x h]` · goal: the left side of the lemma's equation → its right side
Give the lemma its arguments, premises included. `rw [lem x h] at h'` does the same in a hypothesis. -/
example (f f' : Desk → Nat) (Q : Desk → Prop) (lem : ∀ d, Q d → f d = f' d) (d : Desk) (h : Q d)
    (P : Nat → Prop) (g : P (f' d)) : P (f d) := by
  rw [lem d h]
  exact g

/-! ### R14. `unfold f at h`, then `split at h` · goal list: one goal per branch of the `match` in `h` -/
example (d : Desk) (G : Prop) (g : ∀ t, urgent d.tray = some t → G) (h : bell d = 1) : G := by
  unfold bell at h
  split at h
  rename_i t ht
  exact g t ht
  contradiction

/-! ### R15. `rw [h]` with `h : e = some t` · goal: the `match` on `e` now has a known value
`rfl` or the next tactic then computes it. `rw [h] at h'` works the same way in a hypothesis. -/
example (d : Desk) (t : Nat) (P : Nat → Prop) (h : urgent d.tray = some t) (g : P 1) :
    P (match urgent d.tray with | some _ => 1 | none => 0) := by
  rw [h]
  exact g

/-! ### R16. `exact Or.inl e` / `exact Or.inr e` · closes `A ∨ B` with a proof `e` of `A` / of `B` -/
example (A B : Prop) (a : A) : A ∨ B := by
  exact Or.inl a

/-! ## Induction over the number of cycles -/

/-! ### R17. `induction n generalizing s with` · goal → two goals; `ih` holds for every `s`
Without `generalizing s`, `ih` is about the one state `s`, not about the state after the first step.
As in R7, write each case's tactics in place of `?_`. -/
example {σ : Type} (P : Nat → σ → Prop) (g₀ : ∀ s, P 0 s) (g₁ : ∀ n, (∀ s, P n s) → ∀ s, P (n + 1) s)
    (n : Nat) (s : σ) : P n s := by
  induction n generalizing s with | zero => ?_ | succ n ih => ?_
  · exact g₀ s
  · exact g₁ n ih s

/-! ### R18. `obtain ⟨m, h1, h2⟩ := h a ha` · context gains the witness of an `∃` and its facts -/
example {σ : Type} (Q : σ → Prop) (A B : Nat → σ → Prop) (G : Prop) (a : σ) (ha : Q a)
    (h : ∀ s, Q s → ∃ m, A m s ∧ B m s) (g : ∀ m, A m a → B m a → G) : G := by
  obtain ⟨m, h1, h2⟩ := h a ha
  exact g m h1 h2

/-! ### R19. `rcases h with h0 | h0` · goal → one goal per side of an `∨` -/
example (A B G : Prop) (h : A ∨ B) (g₁ : A → G) (g₂ : B → G) : G := by
  rcases h with h0 | h0
  exact g₁ h0
  exact g₂ h0

/-! ### R20. `omega` · closes a goal that follows from linear facts about natural numbers
It treats anything it cannot read, here `f a` and `f b`, as an unknown number. -/
example {σ : Type} (f : σ → Nat) (a b : σ) (n m : Nat) (h2 : n + f b ≤ 3 * m) (h0 : f a = 0)
    (h4 : f b = 2) : n + 2 + f a ≤ 3 * m := by
  omega

/-! # Part W · Worked combinations -/

/-! ### W1. A fact about both branches (R1, R2, R16) -/
example (d : Desk) : bell d = 1 ∨ bell d = 0 := by
  unfold bell
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

/-! ### W2. An invariant re-established by a step (R1, R2, R3, R4, R5)
`refill l m` puts the paper at position `m` of the pile `l` in the tray, if there is one. -/
def refill (l : List Paper) (m : Nat) : Desk :=
  match l[m]? with
  | some x => ⟨m, some (m, x)⟩
  | none => ⟨m, none⟩

example (l : List Paper) (m : Nat) (n : Nat) (x : Paper) :
    (refill l m).tray = some (n, x) → l[n]? = some x := by
  unfold refill
  split
  rename_i y hy
  intro hx
  cases hx
  exact hy
  intro hx
  contradiction

/-! ### W3. Two functions that look up the same thing (R1, R12)
After the case split both sides are concrete, and `rfl` computes them. -/
def topNo (l : List Paper) (m : Nat) : Nat :=
  match l[m]? with
  | none => 0
  | some _ => m

example (l : List Paper) (m : Nat) : label (refill l m) = topNo l m := by
  unfold refill topNo
  cases l[m]?
  · rfl
  · rfl

/-- A hiker: the distance walked so far, and the plan: `true` for a walking day, `false` for a rest day. -/
structure Hiker where
  dist : Nat
  plan : List Bool

/-- One day. A walking day adds 2 to the distance. -/
def day (h : Hiker) : Hiker :=
  match h.plan with
  | true :: r => ⟨h.dist + 2, r⟩
  | false :: r => ⟨h.dist, r⟩
  | [] => h

/-- `n` days. -/
def days : Nat → Hiker → Hiker
  | 0, h => h
  | n + 1, h => days n (day h)

/-! ### W4. One day is 0 or 1 additions of 2 (R1, R2)
`rfl` computes `twice 0 s = s` and `twice 1 s = s + 2`. -/
theorem day_dist (h : Hiker) : (day h).dist = twice 0 h.dist ∨ (day h).dist = twice 1 h.dist := by
  unfold day
  split
  · exact Or.inr rfl
  · exact Or.inl rfl
  · exact Or.inl rfl

/-! ### W5. `n` days are at most `n` additions (R17, R18, R19, R13, R20)
`day_dist h` says what the first day adds. In the last case `h2` ends in `twice m (twice 1 h.dist)`, which
computes to `twice (m + 1) h.dist`, so `exact` accepts it. -/
example (n : Nat) (h : Hiker) : ∃ m, m ≤ n ∧ (days n h).dist = twice m h.dist := by
  induction n generalizing h with | zero => ?_ | succ n ih => ?_
  · exact ⟨0, by omega, rfl⟩
  obtain ⟨m, h1, h2⟩ := ih (day h)
  rcases day_dist h with h0 | h0
  · rw [h0] at h2
    exact ⟨m, by omega, h2⟩
  rw [h0] at h2
  exact ⟨m + 1, by omega, h2⟩

end H124Guide
