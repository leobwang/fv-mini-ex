/- Guide for H133 (Paxos voting: chosen values agree).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis named `g` in an entry is only there to finish the example; it shows what the goal became.
The entries that need a protocol use the guide's own toy, NOT the exercise's voting protocol: four
water tanks and one shared limit. `Pump` is its step relation and `CanReach` its reachable states.
Part W: worked combinations on that toy, on sets of nodes out of 10, and on a function `f : ℕ → ℕ`.
Assumed: Lean basics (E001–E033), in particular `structure`, `inductive`, `induction` and `cases`.
-/
import Mathlib

namespace H133Guide

/-- A set of nodes out of 10 is `Big` when it has more than 5 members. -/
def Big (S : Finset (Fin 10)) : Prop := 5 < S.card

/-- Toy state: a shared limit, and the water level of each of four tanks. -/
structure Tanks where
  limit : ℕ
  level : Fin 4 → ℕ

/-- Toy start: limit 5, all tanks empty. -/
def Start (t : Tanks) : Prop := t.limit = 5 ∧ ∀ i, t.level i = 0

/-- Toy steps: add one unit to tank `k` while it is below the limit, or raise the limit. -/
inductive Pump (t : Tanks) : Tanks → Prop
  | fill (k : Fin 4) (h : t.level k < t.limit) :
      Pump t { limit := t.limit, level := Function.update t.level k (t.level k + 1) }
  | raise (h : t.limit < 100) : Pump t { limit := t.limit + 1, level := t.level }

/-- A run of zero or more steps leads from a start state to `t`. -/
def CanReach (t : Tanks) : Prop := ∃ t₀, Start t₀ ∧ Relation.ReflTransGen Pump t₀ t

/-- For every amount below `m`, some set of three or more tanks holds more than that amount. -/
def Stocked (t : Tanks) (m : ℕ) : Prop :=
  ∀ x < m, ∃ S : Finset (Fin 4), 2 < S.card ∧ ∀ i ∈ S, x < t.level i

/-- Toy invariant with two parts: no tank is above the limit, and the limit is at least 5. -/
def Sound (t : Tanks) : Prop := (∀ i, t.level i ≤ t.limit) ∧ 5 ≤ t.limit

/-! # Part R · Reference entries -/

/-! ## Two sets that must overlap -/

/-! ### R1. `unfold D at h` · context: in hypothesis `h`, the defined name `D` → its body -/
example (S : Finset (Fin 10)) (G : Prop) (hS : Big S) (g : 5 < S.card → G) : G := by
  unfold Big at hS
  exact g hS

/-! ### R2. `apply Finset.inter_nonempty_of_card_lt_card_add_card hts hus` · goal: `(t ∩ u).Nonempty`
→ `s.card < t.card + u.card`
The lemma: `t ⊆ s → u ⊆ s → s.card < t.card + u.card → (t ∩ u).Nonempty`. -/
example {α : Type} [DecidableEq α] (s t u : Finset α) (hts : t ⊆ s) (hus : u ⊆ s)
    (g : s.card < t.card + u.card) : (t ∩ u).Nonempty := by
  apply Finset.inter_nonempty_of_card_lt_card_add_card hts hus
  exact g

/-! ### R3. `Finset.subset_univ s` · proves `s ⊆ Finset.univ` · closes the goal
`Finset.univ` is the set of all elements of a finite type such as `Fin n`. -/
example {α : Type} [Fintype α] (s : Finset α) : s ⊆ Finset.univ := by
  exact Finset.subset_univ s

/-! ### R4. `rw [Finset.card_univ]` · goal: `Finset.univ.card` → `Fintype.card α` -/
example {α : Type} [Fintype α] (P : ℕ → Prop) (g : P (Fintype.card α)) :
    P (Finset.univ : Finset α).card := by
  rw [Finset.card_univ]
  exact g

/-! ### R5. `rw [Fintype.card_fin]` · goal: `Fintype.card (Fin n)` → `n` -/
example (n : ℕ) (P : ℕ → Prop) (g : P n) : P (Fintype.card (Fin n)) := by
  rw [Fintype.card_fin]
  exact g

/-! ### R6. `omega` · closes a linear (in)equality over `ℕ` or `ℤ` that follows from the hypotheses -/
example (a b c : ℕ) (h₁ : c < 2 * a) (h₂ : c < 2 * b) : c < a + b := by
  omega

/-! ### R7. `obtain ⟨a, ha⟩ := h` · context: `h : s.Nonempty` → an element `a` and `ha : a ∈ s` -/
example {α : Type} (s : Finset α) (G : Prop) (h : s.Nonempty) (g : ∀ a, a ∈ s → G) : G := by
  obtain ⟨a, ha⟩ := h
  exact g a ha

/-! ### R8. `Finset.mem_inter.1 ha` · from `ha : a ∈ s ∩ t`, a proof of `a ∈ s ∧ a ∈ t` -/
example {α : Type} [DecidableEq α] (s t : Finset α) (a : α) (G : Prop) (ha : a ∈ s ∩ t)
    (g : a ∈ s ∧ a ∈ t → G) : G := by
  have hb := Finset.mem_inter.1 ha
  exact g hb

/-! ## Using `∀` and `∃` hypotheses -/

/-! ### R9. `obtain ⟨x, hx, hall⟩ := h c hc` · context gains the witness that `h` promises for `c`
`∀ c < b, …` is short for `∀ c, c < b → …`, so `h` takes the number `c` and the proof `hc : c < b`. -/
example {α : Type} (b c : ℕ) (A : α → Prop) (B : ℕ → α → Prop) (G : Prop)
    (h : ∀ c < b, ∃ x, A x ∧ B c x) (hc : c < b) (g : ∀ x, A x → B c x → G) : G := by
  obtain ⟨x, hx, hall⟩ := h c hc
  exact g x hx hall

/-! `obtain` also looks through a defined name: `Stocked t m` is a name for such a `∀`. -/
example (t : Tanks) (m c : ℕ) (G : Prop) (h : Stocked t m) (hc : c < m)
    (g : ∀ S : Finset (Fin 4), 2 < S.card → (∀ i ∈ S, c < t.level i) → G) : G := by
  obtain ⟨S, hS, hall⟩ := h c hc
  exact g S hS hall

/-! ### R10. `have h₁ := hall a ha` · context gains the fact `hall` at one member `a`
`∀ a ∈ s, …` is short for `∀ a, a ∈ s → …`. -/
example {α : Type} (s : Finset α) (B : α → Prop) (G : Prop) (a : α) (hall : ∀ a ∈ s, B a)
    (ha : a ∈ s) (g : B a → G) : G := by
  have h₁ := hall a ha
  exact g h₁

/-! ### R11. `grind` · closes a goal by case splits and equalities, from facts in the context
It knows that `some a = some b` means `a = b` and that `some a = none` is false. -/
example (x : Option ℕ) (a b : ℕ) (B : Prop) (h₁ : x = some a) (h₂ : x = some b ∨ (x = none ∧ B)) :
    a = b := by
  grind

/-! ## One step of a protocol -/

/-! ### R12. `intro x hx` · goal: a name for `∀ x < m, …` → context gains `x`, `hx : x < m`
`intro` looks through the name, so no `unfold` is needed. -/
example (t : Tanks) (m : ℕ)
    (g : ∀ x < m, ∃ S : Finset (Fin 4), 2 < S.card ∧ ∀ i ∈ S, x < t.level i) : Stocked t m := by
  intro x hx
  exact g x hx

/-! ### R13. `refine ⟨w, hw, ?_⟩` · goal: `∃ x, A x ∧ B x` → `B w`, for the witness `w` with `hw : A w` -/
example {α : Type} (A B : α → Prop) (w : α) (hw : A w) (g : B w) : ∃ x, A x ∧ B x := by
  refine ⟨w, hw, ?_⟩
  exact g

/-! ### R14. `cases hstep with | fill k h => ?_ | raise h => ?_` · goal list: one goal per action
The next state `t'` is replaced by what the action builds, and the guard enters the context.
You choose the names `k` and `h`: take names that are not in the context yet. -/
example (t t' : Tanks) (P : Tanks → Prop) (hstep : Pump t t')
    (g₁ : ∀ k, t.level k < t.limit →
      P { limit := t.limit, level := Function.update t.level k (t.level k + 1) })
    (g₂ : t.limit < 100 → P { limit := t.limit + 1, level := t.level }) : P t' := by
  cases hstep with
  | fill k h => ?_
  | raise h => ?_
  · exact g₁ k h
  · exact g₂ h

/-! ### R15. `simp only [Function.update_apply]` · goal: an updated function at `i` → an `if`
`Function.update f k v` is `f` with the value at `k` replaced by `v`. The lemma is
`Function.update f k v i = if i = k then v else f i`. -/
example {β : Type} (f : Fin 4 → β) (k i : Fin 4) (v : β) (P : β → Prop)
    (g : P (if i = k then v else f i)) : P (Function.update f k v i) := by
  simp only [Function.update_apply]
  exact g

/-! `simp only` also reads a field off a structure literal: `{ limit := m, level := f }.limit` is `m`. -/
example (f : Fin 4 → ℕ) (m v : ℕ) (k i : Fin 4) (g : (if i = k then v else f i) ≤ m) :
    ({ limit := m, level := Function.update f k v } : Tanks).level i
      ≤ ({ limit := m, level := Function.update f k v } : Tanks).limit := by
  simp only [Function.update_apply]
  exact g

/-! A table `f : Fin 4 → ℕ → β` changed in the one cell `(k, m)` is an update inside an update. Only
the outer one becomes an `if`; the inner one still waits for its argument. -/
example {β : Type} (f : Fin 4 → ℕ → β) (k i : Fin 4) (m j : ℕ) (v : β) (P : β → Prop)
    (g : P ((if i = k then Function.update (f k) m v else f i) j)) :
    P (Function.update f k (Function.update (f k) m v) i j) := by
  simp only [Function.update_apply]
  exact g

/-! ### R16. `grind` on such a table · closes the goal: it splits `i = k`, then `j = m`
Here cell `(i, j)` had no value, and one cell got the value `v`; so if `(i, j)` now has a value, it
is `v`. -/
example (f : Fin 4 → ℕ → Option ℕ) (k i : Fin 4) (m j v w : ℕ) (hf : f i j = none)
    (hw : (if i = k then Function.update (f k) m (some v) else f i) j = some w) : w = v := by
  grind

/-! ## Induction over a run -/

/-! ### R17. `induction hr with | refl => ?_ | tail _ hstep ih => ?_` · goal list: one goal per rule
`Relation.ReflTransGen r a b`: finitely many `r`-steps lead from `a` to `b`. Its two rules are `refl`
(zero steps) and `tail` (a run to `b✝`, then one step `r b✝ c✝`). `ih` is the goal for `b✝`. -/
example {α : Type} (r : α → α → Prop) (P : α → Prop) (a b : α) (g₀ : P a)
    (g : ∀ x y, r x y → P x → P y) (hr : Relation.ReflTransGen r a b) : P b := by
  induction hr with
  | refl => ?_
  | tail _ hstep ih => ?_
  · exact g₀
  · exact g _ _ hstep ih

/-! ### R18. `simp [D, h₁, h₂]` · closes a goal `D t` once the values in it are known
It unfolds `D` and rewrites with `h₁` and `h₂`. -/
example (t : Tanks) (h₁ : t.limit = 5) (h₂ : ∀ i, t.level i = 0) : Sound t := by
  simp [Sound, h₁, h₂]

/-! ### R19. `refine ⟨?_, ?_⟩` · goal: a name for `A ∧ B` → two goals, `A` and `B` -/
example (t : Tanks) (g₁ : ∀ i, t.level i ≤ t.limit) (g₂ : 5 ≤ t.limit) : Sound t := by
  refine ⟨?_, ?_⟩
  exacts [g₁, g₂]

/-! ### R20. `apply lem hstep` · goal: a fact about the new state → the same fact about the old one
`lem` is a lemma you proved before: one step keeps `P`. -/
example (t t' : Tanks) (P : Tanks → Prop) (hstep : Pump t t')
    (lem : ∀ {u u' : Tanks}, Pump u u' → P u → P u') (g : P t) : P t' := by
  apply lem hstep
  exact g

/-! ### R21. `simp only [Function.update_apply] at h` · context: R15 inside the hypothesis `h` -/
example (f : Fin 4 → ℕ) (k i : Fin 4) (v w : ℕ) (G : Prop) (h : Function.update f k v i = w)
    (g : (if i = k then v else f i) = w → G) : G := by
  simp only [Function.update_apply] at h
  exact g h

/-! ## Comparing two numbers -/

/-! ### R22. `rcases Nat.lt_or_eq_of_le hle with hlt | heq` · goal → two goals: from `m ≤ k`, `<` and `=` -/
example (m k : ℕ) (G : Prop) (hle : m ≤ k) (g₁ : m < k → G) (g₂ : m = k → G) : G := by
  rcases Nat.lt_or_eq_of_le hle with hlt | heq
  · exact g₁ hlt
  · exact g₂ heq

/-! ### R23. `subst heq` · goal and context: `k` is replaced by `m` everywhere, and `heq` disappears -/
example (m k : ℕ) (P Q : ℕ → Prop) (heq : m = k) (h : Q k) (g : Q m → P m) : P k := by
  subst heq
  exact g h

/-! ### R24. `rcases le_total m k with hle | hle` · goal → two goals: `m ≤ k` and `k ≤ m` -/
example (m k : ℕ) (G : Prop) (g₁ : m ≤ k → G) (g₂ : k ≤ m → G) : G := by
  rcases le_total m k with hle | hle
  · exact g₁ hle
  · exact g₂ hle

/-! ### R25. `apply Eq.symm` · goal: `a = b` → `b = a`
For a proof term `e : b = a`, the same step is written `exact e.symm`. -/
example {α : Type} (a b : α) (g : b = a) : a = b := by
  apply Eq.symm
  exact g

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A common member of two sets inside a set `S` of at most 8 nodes: R1, R2, R6, R7, R8 -/
example (S A B : Finset (Fin 10)) (hS : S.card ≤ 8) (hAS : A ⊆ S) (hBS : B ⊆ S)
    (hA : Big A) (hB : 3 ≤ B.card) : ∃ a, a ∈ A ∧ a ∈ B := by
  unfold Big at hA
  have hne : (A ∩ B).Nonempty := by
    apply Finset.inter_nonempty_of_card_lt_card_add_card hAS hBS
    omega
  obtain ⟨a, ha⟩ := hne
  exact ⟨a, Finset.mem_inter.1 ha⟩

/-! ### W2. A fact about the state that no step can destroy: R12, R9, R13, R10, R14, R15, `omega`
The same three tanks do it after the step, because levels only grow. -/
theorem stocked_step {t t' : Tanks} (hstep : Pump t t') {m : ℕ} (h : Stocked t m) :
    Stocked t' m := by
  intro x hx
  obtain ⟨S, hS, hall⟩ := h x hx
  refine ⟨S, hS, ?_⟩
  intro i hi
  have hold := hall i hi
  cases hstep with
  | fill k h => ?_
  | raise h => ?_
  · simp only [Function.update_apply]
    grind
  · exact hold

/-! ### W3. An invariant with two parts holds in every reachable state: R17–R19, R14, R15 -/
theorem sound_of_canReach (t : Tanks) (ht : CanReach t) : Sound t := by
  obtain ⟨t₀, h₀, hr⟩ := ht
  induction hr with
  | refl => ?_
  | tail _ hstep ih => ?_
  · obtain ⟨hl, hz⟩ := h₀
    simp [Sound, hl, hz]
  obtain ⟨ihlevel, ihlimit⟩ := ih
  refine ⟨?_, ?_⟩
  · intro i
    have hi := ihlevel i
    cases hstep with
    | fill k h =>
      simp only [Function.update_apply]
      grind
    | raise h =>
      simp only
      omega
  · cases hstep with
    | fill k h => exact ihlimit
    | raise h =>
      simp only
      omega

/-! ### W4. From `<` to `≤`: R22, R23 -/
theorem level_of_le (f : ℕ → ℕ) (lem : ∀ {m k : ℕ}, m < k → f m = f k) {m k : ℕ} (hle : m ≤ k) :
    f m = f k := by
  rcases Nat.lt_or_eq_of_le hle with hlt | heq
  · exact lem hlt
  · subst heq
    rfl

/-! ### W5. From `≤` to any two numbers: R24, R25. In the second case W4 applies with the roles exchanged -/
example (f : ℕ → ℕ) (lem : ∀ {m k : ℕ}, m < k → f m = f k) (m k : ℕ) : f m = f k := by
  rcases le_total m k with hle | hle
  · exact level_of_le f lem hle
  · exact (level_of_le f lem hle).symm

end H133Guide
