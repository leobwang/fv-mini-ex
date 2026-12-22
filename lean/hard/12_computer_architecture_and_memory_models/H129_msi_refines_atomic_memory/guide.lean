/- Guide for H129 (Snooping MSI coherence refines an atomic memory).
Part R: one reference entry per tactic or proof pattern the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
A hypothesis called `g`, `g₁`, `g₂`, … in an entry is only there to finish the example; it shows what the
goal became.
Part W: worked combinations. They use the guide's own toy, NOT the exercise's caches: two jars of coins, and
a simpler machine that knows only the total number of coins.
Assumed: Lean basics up to E033, in particular `structure`, `inductive`, `induction` and `cases`.
-/

namespace H129Guide

/-! ## The toy for the entries -/

/-- Toy machine: the number of coins in the left and in the right jar. -/
structure Jars where
  l : Nat
  r : Nat

/-- What a visitor sees: `k` coins put in, one coin taken out, or a count that says `k`. -/
inductive Act
  | put (k : Nat)
  | take
  | count (k : Nat)

/-- The two jars change places. No visitor sees this. -/
def swap (s : Jars) : Jars := { l := s.r, r := s.l }

/-- `k` coins go into the left jar. -/
def fill (k : Nat) (s : Jars) : Jars := { l := s.l + k, r := s.r }

/-- One coin leaves the left jar. -/
def grab (s : Jars) : Jars := { l := s.l - 1, r := s.r }

/-- One step of the jars. The label is `none` when no visitor sees anything. Only the left jar is open. -/
inductive JStep (s : Jars) : Option Act → Jars → Prop
  | swap : JStep s none (swap s)
  | put (k : Nat) : JStep s (some (.put k)) (fill k s)
  | take (h : s.l ≠ 0) : JStep s (some .take) (grab s)
  | count : JStep s (some (.count (s.l + s.r))) s

/-- One step of the simpler machine, whose whole state is the total `t`. -/
inductive TStep (t : Nat) : Option Act → Nat → Prop
  | idle : TStep t none t
  | put (k : Nat) : TStep t (some (.put k)) (t + k)
  | take (h : t ≠ 0) : TStep t (some .take) (t - 1)
  | count : TStep t (some (.count t)) t

/-- `Log R a l b`: a run of `R`-steps from `a` to `b` whose visible labels are the list `l`. -/
inductive Log {α β : Type} (R : α → Option β → α → Prop) (a : α) : List β → α → Prop
  | start : Log R a [] a
  | more {l : List β} {b c : α} {o : Option β} (g : Log R a l b) (hr : R b o c) :
      Log R a (l ++ o.toList) c

/-- The jars `s` stand for the total `t`, and there is room for the coins. -/
def Match (t : Nat) (s : Jars) : Prop := s.l + s.r = t ∧ s.l ≤ t

/-- A second toy, for functions on `Fin n`: `n` lamps and a meter. -/
structure Row (n : Nat) where
  lamp : Fin n → Bool
  meter : Nat

/-- Lamp `i` is switched on; the others keep their state. -/
def light {n : Nat} (i : Fin n) (s : Row n) : Row n where
  lamp k := if k = i then true else s.lamp k
  meter := s.meter + 1

/-! # Part R · Reference entries -/

/-! ## Taking facts apart, and one goal per step -/

/-! ### R1. `obtain ⟨x, hA, hB⟩ := h` · context: `h : ∃ x, A x ∧ B x` → a witness and one fact per part
The same pattern without the first name takes apart a plain `∧`, also behind a defined name. -/
example (A B : Nat → Prop) (G : Prop) (g : ∀ x, A x → B x → G) (h : ∃ x, A x ∧ B x) : G := by
  obtain ⟨x, hA, hB⟩ := h
  exact g x hA hB

/-! ### R2. `cases hs with | c h => ?_ | …` · goal list: one goal per constructor of the step relation
Label and new state are replaced by what the step says, everywhere. The guard enters the context. -/
example (s s' : Jars) (o : Option Act) (P : Option Act → Jars → Prop) (hs : JStep s o s')
    (g₁ : P none (swap s)) (g₂ : ∀ k, P (some (.put k)) (fill k s))
    (g₃ : s.l ≠ 0 → P (some .take) (grab s)) (g₄ : P (some (.count (s.l + s.r))) s) : P o s' := by
  cases hs with
  | swap => ?_
  | put k => ?_
  | take h => ?_
  | count => ?_
  · exact g₁
  · exact g₂ k
  · exact g₃ h
  · exact g₄

/-! ## The simulating step -/

/-! ### R3. `refine ⟨t, .idle, ?_, ?_⟩` · goal: the new value and the step are given; one goal per clause is left
`.idle` is short for `TStep.idle`: Lean knows the relation from the goal. -/
example (t : Nat) (s' : Jars) (A B : Nat → Jars → Prop) (g₁ : A t s') (g₂ : B t s') :
    ∃ t', TStep t none t' ∧ A t' s' ∧ B t' s' := by
  refine ⟨t, .idle, ?_, ?_⟩
  · exact g₁
  · exact g₂

/-! ### R4. `grind [f]` · closes a goal that follows from the context and the definition of `f`
It uses hypotheses that start with `∀` and splits each `if`. -/
example {n : Nat} (s : Row n) (i : Fin n) (c : Nat) (h : ∀ k, s.lamp k = true → s.meter = c) :
    ∀ k, k ≠ i → (light i s).lamp k = true → (light i s).meter = c + 1 := by
  grind [light]

/-! ### R5. `intro hM` · goal: a premise moves into the context
`refine ⟨…, fun hM => ?_⟩` does it for one component, inside R3. -/
example {n : Nat} (f : Fin n → Bool) (G : Prop) (g : (∀ k, f k ≠ true) → G) :
    (∀ k, f k ≠ true) → G := by
  intro hM
  exact g hM

/-! ### R6. `have hMi := hM i` · context: the fact `hM`, which holds for all `k`, at the one index `i`
`grind` does not try an index by itself unless a fitting term is already there. -/
example {n : Nat} (s : Row n) (i : Fin n) (hM : ∀ k, (light i s).lamp k ≠ true) : s.meter = 0 := by
  have hMi := hM i
  grind [light]

/-! ### R7. `simp only [f] at hM ⊢` · context and goal: the fields of the new state are evaluated
`⊢` stands for the goal. It works under `∀` too. -/
example {n : Nat} (s : Row n) (i : Fin n) (c : Nat)
    (g : (∀ k, (if k = i then true else s.lamp k) = true) → s.meter + 1 = c)
    (hM : ∀ k, (light i s).lamp k = true) : (light i s).meter = c := by
  simp only [light] at hM ⊢
  exact g hM

/-! ### R8. `rw [h2 i h]` · goal: a value inside the label is replaced by the value it equals
`h2` is a fact for all `i` with a condition; `h` proves the condition. The result is an equation. -/
example {n : Nat} (d : Fin n → Nat) (A : Fin n → Prop) (t : Nat) (P : Option Act → Prop)
    (h2 : ∀ i, A i → d i = t) (i : Fin n) (h : A i) (g : P (some (.count t))) :
    P (some (.count (d i))) := by
  rw [h2 i h]
  exact g

/-! ### R9. `exact absurd h h'` · closes any goal, from `h : A` and `h' : ¬A`
`a ≠ b` is `¬(a = b)`. Here `Ne.symm hki : i ≠ k` turns `hki : k ≠ i` around. -/
example {n : Nat} (f : Fin n → Bool) (i k : Fin n) (G : Prop) (h1 : ∀ a b, a ≠ b → f b = false)
    (hki : k ≠ i) (hk : f k ≠ false) : G := by
  exact absurd (h1 i k (Ne.symm hki)) hk

/-! ### R10. `by_cases h : c` · goal list: one goal with `h : c`, one with `h : ¬c` -/
example {n : Nat} (i k : Fin n) (G : Prop) (g₁ : k = i → G) (g₂ : ¬k = i → G) : G := by
  by_cases h : k = i
  · exact g₁ h
  · exact g₂ h

/-! ### R11. `simp [D, f, h]` · closes a goal by unfolding `D` and `f` and computing, with the fact `h` -/
example {n : Nat} (s : Row n) (i k : Fin n) (h : k = i) : (light i s).lamp k = true := by
  simp [light, h]

/-- The same, for "not equal": the fact `h` names another value. -/
example {n : Nat} (s : Row n) (i : Fin n) (h : s.lamp i = true) : s.lamp i ≠ false := by
  simp [h]

/-! ## Labels and runs -/

/-! ### R12. `cases ha` with a known label · context: only fitting constructors are left; `t'` is replaced -/
example (t t' : Nat) (P : Nat → Prop) (ha : TStep t none t') (g : P t) : P t' := by
  cases ha
  exact g

/-! ### R13. `have ht := h.more hs`, then `simp at ht` · context: a longer run, then a clean list
`none.toList` is `[]`, and `l ++ []` is `l`. Plain `simp` does the same in the goal. -/
example (l : List Act) (s s' : Jars) (G : Prop) (h : Log JStep ⟨0, 0⟩ l s) (hs : JStep s none s')
    (g : Log JStep ⟨0, 0⟩ l s' → G) : G := by
  have ht := h.more hs
  simp at ht
  exact g ht

/-! ### R14. `by_cases hj : ∃ j, A j` · goal list: some `j` has the property, or none has
In the second case `fun j h => hj ⟨j, h⟩` proves `∀ j, ¬A j`. -/
example {n : Nat} (f : Fin n → Bool) (G : Prop) (g₁ : ∀ j, f j = true → G)
    (g₂ : (∀ j, f j ≠ true) → G) : G := by
  by_cases hj : ∃ j, f j = true
  · obtain ⟨j, h⟩ := hj
    exact g₁ j h
  · exact g₂ fun j h => hj ⟨j, h⟩

/-! ### R15. `exact ⟨_, ht, …⟩` · closes `∃ s', …`: Lean reads the state `_` off the proof `ht`
`by simp [f]` proves a part about that state on the spot. -/
example {n : Nat} (s : Row n) (i : Fin n) (A : Row n → Prop) (ht : A (light i s)) :
    ∃ s', A s' ∧ s'.lamp i = true := by
  exact ⟨_, ht, by simp [light]⟩

/-! ### R16. `have hsim : ∃ x, A x ∧ B x := by …` · context gains a stronger statement than the goal
A `-` in the pattern of R1 drops the part that is no longer needed. -/
example (A B : Nat → Prop) (g₁ : A 3) (g₂ : B 3) : ∃ x, A x := by
  have hsim : ∃ x, A x ∧ B x := ⟨3, g₁, g₂⟩
  obtain ⟨x, hA, -⟩ := hsim
  exact ⟨x, hA⟩

/-! ### R17. `induction h with | start => ?_ | more _ hr ih => ?_` · goal list: no step yet, or one more step
The `_` skips the run up to the last step. `ih` is the goal for that shorter run. -/
example {α β : Type} (R : α → Option β → α → Prop) (a b : α) (l : List β) (P : List β → α → Prop)
    (g₀ : P [] a) (g : ∀ l b o c, P l b → R b o c → P (l ++ o.toList) c) (h : Log R a l b) : P l b := by
  induction h with
  | start => ?_
  | more _ hr ih => ?_
  · exact g₀
  · exact g _ _ _ _ ih hr

/-! ### R18. `exact ⟨t', .more ht ha, hB⟩` · closes the `more` case: the run `ht`, longer by the step `ha` -/
example (t t' : Nat) (l : List Act) (o : Option Act) (B : Nat → Prop) (ht : Log TStep 0 l t)
    (ha : TStep t o t') (hB : B t') : ∃ x, Log TStep 0 (l ++ o.toList) x ∧ B x := by
  exact ⟨t', .more ht ha, hB⟩

/-! ### R19. `have hw : ∀ w, Q w := by …` · context gains a fact for every value; `hw _` uses it
After `cases`, a value may print with a `✝`, here `val✝`. You cannot write that name, but `_` finds it. -/
example (Q : Nat → Prop) (o : Option Nat) (g : ∀ w, 0 ≤ w → Q w) : Q (o.getD 0) := by
  have hw : ∀ w, Q w := by
    intro w
    exact g w (Nat.zero_le w)
  cases o
  · exact hw _
  · exact hw _

/-! ### R20. `have hl := JStep.count (s := s)`, then `rw [h1] at hl` · context gains a step; its label is rewritten
`(s := s)` names the state, which Lean could not guess here. -/
example (s : Jars) (t : Nat) (G : Prop) (h1 : s.l + s.r = t) (g : JStep s (some (.count t)) s → G) :
    G := by
  have hl := JStep.count (s := s)
  rw [h1] at hl
  exact g hl

/-! # Part W · Worked combinations (on the jars, not the exercise's caches) -/

/-! ### W1. The simulation step for the jars: R1, R2, then R3 and R4 per step; `count` uses the label (R8) -/
theorem jars_step {t : Nat} {s s' : Jars} {o : Option Act} (hm : Match t s) (hs : JStep s o s') :
    ∃ t', TStep t o t' ∧ Match t' s' := by
  obtain ⟨h1, h2⟩ := hm
  cases hs with
  | swap => refine ⟨t, .idle, ?_, ?_⟩ <;> grind [swap]
  | put k => refine ⟨t + k, .put k, ?_, ?_⟩ <;> grind [fill]
  | take h => refine ⟨t - 1, .take (by omega), ?_, ?_⟩ <;> grind [grab]
  | count =>
    rw [h1]
    exact ⟨t, .count, h1, h2⟩

/-! ### W2. Every log of the jars is a log of the total: R16, R17, W1, R18 -/
example (l : List Act) (s : Jars) (h : Log JStep ⟨0, 0⟩ l s) : ∃ t, Log TStep 0 l t := by
  have hsim : ∃ t, Log TStep 0 l t ∧ Match t s := by
    induction h with
    | start => exact ⟨0, .start, by simp [Match]⟩
    | more _ hs ih =>
      obtain ⟨t, ht, hm⟩ := ih
      obtain ⟨t', ha, hm'⟩ := jars_step hm hs
      exact ⟨t', .more ht ha, hm'⟩
  obtain ⟨t, ht, -⟩ := hsim
  exact ⟨t, ht⟩

/-! ### W3. A silent step first, when the guard needs it: R10, R13, R15
The total is not 0, but the open jar may be empty. Then the jars change places. -/
example (t : Nat) (l : List Act) (s : Jars) (h : Log JStep ⟨0, 0⟩ l s) (hm : Match t s) (h0 : t ≠ 0) :
    ∃ s', Log JStep ⟨0, 0⟩ l s' ∧ s'.l ≠ 0 := by
  obtain ⟨h1, h2⟩ := hm
  by_cases hl : s.l = 0
  · have ht := h.more .swap
    simp at ht
    exact ⟨_, ht, by simp [swap]; omega⟩
  · exact ⟨s, h, hl⟩

end H129Guide
