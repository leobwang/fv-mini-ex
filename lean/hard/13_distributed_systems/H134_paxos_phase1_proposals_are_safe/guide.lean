/- Guide for H134 (Paxos: the phase-1 max-vote rule proposes safe values).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis whose name starts with `g` in an entry is only there to finish the example.
The entries that need a protocol use the guide's own toy, NOT the exercise's protocol: a site with four
water tanks and a wall of signs. `Work` is its step relation and `CanReach` its reachable states.
`Deep t c` says that at least two tanks hold `c` units, and `Honest t` that every sign on the wall is true.
Part W: worked combinations, on that toy and on plain numbers.
Assumed: Lean basics up to E033, in particular `structure`, `inductive`, `induction` and `cases`.
-/
import Mathlib

namespace H134Guide

/-- Toy state: the water level of each of four tanks; `sign c = true` when sign `c` is on the wall. -/
structure Site where
  level : Fin 4 → ℕ
  sign : ℕ → Bool

/-- Toy start: empty tanks, no signs. -/
def Start (t : Site) : Prop := (∀ i, t.level i = 0) ∧ ∀ c, t.sign c = false

/-- At least two tanks hold `c` units or more. -/
def Deep (t : Site) (c : ℕ) : Prop := ∃ S : Finset (Fin 4), 1 < S.card ∧ ∀ i ∈ S, c ≤ t.level i

/-- Toy steps: add one unit to tank `k`, or put up sign `c` after checking `Deep t c`. -/
inductive Work (t : Site) : Site → Prop
  | fill (k : Fin 4) (h : t.level k < 100) :
      Work t { t with level := Function.update t.level k (t.level k + 1) }
  | post (c : ℕ) (h : Deep t c) : Work t { t with sign := Function.update t.sign c true }

/-- A run of zero or more steps leads from a start state to `t`. -/
def CanReach (t : Site) : Prop := ∃ t₀, Start t₀ ∧ Relation.ReflTransGen Work t₀ t

/-- Toy invariant: every sign on the wall is true. -/
def Honest (t : Site) : Prop := ∀ c, t.sign c = true → Deep t c

/-- A set of nodes out of 10 is `Big` when it has more than 5 members. -/
def Big (S : Finset (Fin 10)) : Prop := 5 < S.card

/-! # Part R · Reference entries -/

/-! ## Two sets that must overlap -/

/-! ### R1. `unfold D at h` · context: in hypothesis `h`, the defined name `D` → its body -/
example (S : Finset (Fin 10)) (G : Prop) (hS : Big S) (g : 5 < S.card → G) : G := by
  unfold Big at hS
  exact g hS

/-! ### R2. `apply Finset.inter_nonempty_of_card_lt_card_add_card (Finset.subset_univ _) (Finset.subset_univ _)`
goal: `(S ∩ T).Nonempty` → `Finset.univ.card < S.card + T.card`
The lemma: `t ⊆ s → u ⊆ s → s.card < t.card + u.card → (t ∩ u).Nonempty`. Here `s` is `Finset.univ`,
the set of all elements of a finite type, and `Finset.subset_univ S` proves `S ⊆ Finset.univ`. -/
example {α : Type} [Fintype α] [DecidableEq α] (S T : Finset α)
    (g : (Finset.univ : Finset α).card < S.card + T.card) : (S ∩ T).Nonempty := by
  apply Finset.inter_nonempty_of_card_lt_card_add_card (Finset.subset_univ _) (Finset.subset_univ _)
  exact g

/-! ### R3. `rw [Finset.card_univ, Fintype.card_fin]` · goal: `Finset.univ.card` → `n`, for `Fin n` -/
example (n : ℕ) (P : ℕ → Prop) (g : P n) : P (Finset.univ : Finset (Fin n)).card := by
  rw [Finset.card_univ]
  rw [Fintype.card_fin]
  exact g

/-! ### R4. `omega` · closes a linear (in)equality over `ℕ` or `ℤ` that follows from the hypotheses
Anything that is not `+`, `-`, `*` by a numeral, `<`, `≤` or `=` is an unknown, such as `S.card`. -/
example (S T : Finset (Fin 10)) (h : 3 < S.card) (h' : 2 * S.card ≤ T.card) : 7 < T.card := by
  omega

/-! ### R5. `obtain ⟨x, ha, hb⟩ := h` · context: `h : ∃ x, A x ∧ B x` → `x`, `ha : A x`, `hb : B x` -/
example {α : Type} (A B : α → Prop) (G : Prop) (h : ∃ x, A x ∧ B x) (g : ∀ x, A x → B x → G) : G := by
  obtain ⟨x, ha, hb⟩ := h
  exact g x ha hb

/-! `obtain` also looks through a definition: `Deep t c` is a name for an `∃`. -/
example (t : Site) (c : ℕ) (G : Prop) (h : Deep t c)
    (g : ∀ S : Finset (Fin 4), 1 < S.card → (∀ i ∈ S, c ≤ t.level i) → G) : G := by
  obtain ⟨S, hS, hall⟩ := h
  exact g S hS hall

/-! A nonempty set gives a member: `S.Nonempty` is a name for `∃ x, x ∈ S`. -/
example {α : Type} (S : Finset α) (G : Prop) (h : S.Nonempty) (g : ∀ x, x ∈ S → G) : G := by
  obtain ⟨x, hx⟩ := h
  exact g x hx

/-! `have ⟨…⟩ := h` does the same, and keeps `h`. -/
example (A B : Prop) (G : Prop) (h : A ∧ B) (g : A ∧ B → A → B → G) : G := by
  have ⟨ha, hb⟩ := h
  exact g h ha hb

/-! ### R6. `Finset.mem_inter.1 h` · turns `h : a ∈ S ∩ T` into `a ∈ S ∧ a ∈ T` · context -/
example {α : Type} [DecidableEq α] (S T : Finset α) (a : α) (G : Prop) (h : a ∈ S ∩ T)
    (g : a ∈ S ∧ a ∈ T → G) : G := by
  have h₁ := Finset.mem_inter.1 h
  exact g h₁

/-! ## Goals and hypotheses about ballots, sets and `Option` values -/

/-! ### R7. `intro c hc` · goal `∀ c, A c → B c` → context gains `c` and `hc : A c`, goal `B c`
It looks through a definition such as `Honest t`. `∀ c < b, …` is short for `∀ c, c < b → …`, and
`∀ a ∈ S, …` for `∀ a, a ∈ S → …`, so they also need two names. -/
example (t : Site) (g : ∀ c, t.sign c = true → Deep t c) : Honest t := by
  intro c hc
  exact g c hc

/-! ### R8. `rcases h with h₁ | ⟨k, hk, ⟨x, hx⟩, hmax⟩` · goal list: one goal for each side of an `∨`
The pattern of the right side takes `∃`, `∧` and the inner `∃` apart in one go. -/
example {α : Type} (A G : Prop) (B C : ℕ → Prop) (D : α → ℕ → Prop)
    (h : A ∨ ∃ k, B k ∧ (∃ x, D x k) ∧ C k) (g₁ : A → G)
    (g₂ : ∀ k x, B k → D x k → C k → G) : G := by
  rcases h with h₁ | ⟨k, hk, ⟨x, hx⟩, hmax⟩
  · exact g₁ h₁
  · exact g₂ k x hk hx hmax

/-! ### R9. `refine ⟨S, hS, ?_⟩` · goal: `∃ S, A S ∧ B S` → `B S`, for the `S` you name -/
example (t : Site) (c : ℕ) (S : Finset (Fin 4)) (hS : 1 < S.card) (g : ∀ i ∈ S, c ≤ t.level i) :
    Deep t c := by
  refine ⟨S, hS, ?_⟩
  exact g

/-! ### R10. `left` / `right` · goal: `A ∨ B` → `A` / `B` -/
example (A B : Prop) (g : A) : A ∨ B := by
  left
  exact g

example (A B : Prop) (g : B) : A ∨ B := by
  right
  exact g

/-! ### R11. `h.trans_le h'` · from `h : a < b` and `h' : b ≤ c`, a proof of `a < c` · closes the goal -/
example (a b c : ℕ) (h : a < b) (h' : b ≤ c) : a < c := by
  exact h.trans_le h'

/-! ### R12. `rcases lt_trichotomy a b with hlt | heq | hgt` · goal list: one goal per order of `a`, `b` -/
example (a b : ℕ) (G : Prop) (g₁ : a < b → G) (g₂ : a = b → G) (g₃ : b < a → G) : G := by
  rcases lt_trichotomy a b with hlt | heq | hgt
  · exact g₁ hlt
  · exact g₂ heq
  · exact g₃ hgt

/-! ### R13. `subst heq` · from `heq : a = b` with `b` a variable: replaces `b` by `a` everywhere -/
example (a b : ℕ) (P : ℕ → ℕ → Prop) (heq : a = b) (h : P b b) : P a b := by
  subst heq
  exact h

/-! ### R14. `cases hx : f a with | none => … | some w => …` · goal list: the two cases of an `Option`
`f a` is replaced in the goal, and `hx` records which case it is. Without `hx :` that fact is lost. -/
example {α V : Type} (f : α → Option V) (a : α) (P : Option V → Prop)
    (g₀ : f a = none → P none) (g₁ : ∀ w, f a = some w → P (some w)) : P (f a) := by
  cases hx : f a with
  | none => ?_
  | some w => ?_
  · exact g₀ hx
  · exact g₁ w hx

/-! ### R15. `rw [h] at h'` · context: the left side of `h` → its right side, inside `h'` -/
example {V : Type} (x y : Option V) (v : V) (G : Prop) (h : x = some v) (h' : x = y)
    (g : some v = y → G) : G := by
  rw [h] at h'
  exact g h'

/-! ### R16. `simpa using h` · closes the goal: simplifies `h` and the goal until they agree
`some a = some b` becomes `a = b`, and `some a = none` becomes `False`. -/
example {V : Type} (v w : V) (R : Prop) (h : some v = some w ∨ (some v = none ∧ R)) : v = w := by
  simpa using h

/-! ## One step of the protocol -/

/-! ### R17. `cases hstep with | fill k h => ?_ | post c h => ?_` · goal list: one goal per step
The next state `t'` is replaced by the state the step builds, and the guards enter the context. -/
example (t t' : Site) (P : Site → Prop) (hstep : Work t t')
    (g₁ : ∀ k, t.level k < 100 →
      P { level := Function.update t.level k (t.level k + 1), sign := t.sign })
    (g₂ : ∀ c, Deep t c → P { level := t.level, sign := Function.update t.sign c true }) : P t' := by
  cases hstep with
  | fill k h => ?_
  | post c h => ?_
  · exact g₁ k h
  · exact g₂ c h

/-! ### R18. `simp only [Function.update_apply]` · goal: an updated function at `i` → an `if`
`Function.update f k v` is `f` with the value at `k` replaced by `v`. The lemma is
`Function.update f k v i = if i = k then v else f i`. `simp only` also reads a field off a state. -/
example (f : Fin 4 → ℕ) (σ : ℕ → Bool) (k i : Fin 4) (v c : ℕ) (g : c ≤ (if i = k then v else f i)) :
    c ≤ ({ level := Function.update f k v, sign := σ } : Site).level i := by
  simp only [Function.update_apply]
  exact g

/-! The same in a hypothesis: `simp only [Function.update_apply] at h`. -/
example (f : Fin 4 → ℕ) (σ : ℕ → Bool) (c d : ℕ) (G : Prop)
    (h : ({ level := f, sign := Function.update σ c true } : Site).sign d = true)
    (g : (if d = c then true else σ d) = true → G) : G := by
  simp only [Function.update_apply] at h
  exact g h

/-! ### R19. `grind` · closes a goal by case splits, equalities and linear arithmetic
It splits every `if`, uses the hypotheses (also those that start with `∀`), and knows that `some a` is
never `none`. It does not unfold your definitions unless you name them: `grind [D]`. -/
example (f : Fin 4 → ℕ) (k i : Fin 4) (c : ℕ) (h : c ≤ f i) :
    c ≤ (if i = k then f k + 1 else f i) := by
  grind

/-! ### R20. `split_ifs at h with heq` · goal list: one goal per branch of the `if` in `h` -/
example {V : Type} (d c : ℕ) (x y z : Option V) (G : Prop) (h : (if d = c then x else y) = z)
    (g₁ : d = c → x = z → G) (g₂ : ¬d = c → y = z → G) : G := by
  split_ifs at h with heq
  · exact g₁ heq h
  · exact g₂ heq h

/-! ## The induction over a run -/

/-! ### R21. `induction hr with | refl => ?_ | tail _ hstep ih => ?_` · goal list: one goal per rule
`Relation.ReflTransGen r a b`: finitely many `r`-steps lead from `a` to `b`. Its two rules are `refl`
(zero steps) and `tail` (a run to `b✝`, then one step `r b✝ c✝`). `ih` is the goal for `b✝`. -/
example {α : Type} (r : α → α → Prop) (P : α → Prop) (a b : α) (g₀ : P a)
    (g : ∀ x y, r x y → P x → P y) (hr : Relation.ReflTransGen r a b) : P b := by
  induction hr with
  | refl => ?_
  | tail _ hstep ih => ?_
  · exact g₀
  · exact g _ _ hstep ih

/-! ### R22. `simp [D, h₁, h₂, …]` · closes the start state: unfolds `D`, then uses the facts about it
`false = true` is false, so the implication in `Honest` holds. -/
example (t : Site) (hs : ∀ c, t.sign c = false) : Honest t := by
  simp [Honest, hs]

/-! ### R23. `apply l hstep` · goal: `B t'` → `B t`, with a lemma `l : r t t' → B t → B t'`
The goal moves from the new state back to the old one. -/
example {α : Type} (r : α → α → Prop) (B : α → Prop) (t t' : α) (l : ∀ {x y}, r x y → B x → B y)
    (hstep : r t t') (g : B t) : B t' := by
  apply l hstep
  exact g

/-! # Part W · Worked combinations -/

/-! ### W1. Two sets inside a set `S` of at most 8 nodes have a common member: R1, R2, R4, R5, R6
Here the subset facts are hypotheses, and `hS` bounds the size of `S`. The block after `:= by` proves
`hne`; it is indented further than `have`. -/
example (S A B : Finset (Fin 10)) (hS : S.card ≤ 8) (hAS : A ⊆ S) (hBS : B ⊆ S)
    (hA : Big A) (hB : 3 ≤ B.card) : ∃ i, i ∈ A ∧ i ∈ B := by
  unfold Big at hA
  have hne : (A ∩ B).Nonempty := by
    apply Finset.inter_nonempty_of_card_lt_card_add_card hAS hBS
    omega
  obtain ⟨i, hi⟩ := hne
  exact ⟨i, Finset.mem_inter.1 hi⟩

/-! ### W2. A claim for all `c < b`, proved in three zones around a special `k`: R7, R12, R13
Each zone has its own reason. -/
example (f : ℕ → ℕ) (b k : ℕ) (hlow : ∀ c < k, f c ≤ 5) (hk : f k = 9)
    (hhigh : ∀ c, k < c → c < b → f c = 0) : ∀ c < b, f c ≤ 9 := by
  intro c hc
  rcases lt_trichotomy c k with hlt | heq | hgt
  · have h := hlow c hlt
    omega
  · subst heq
    omega
  · have h := hhigh c hgt hc
    omega

/-! ### W3. A step keeps `Deep`: the same set `S` still works: R5, R9, R7, R17, R18, R19
Fix the witness and the member first, and split the step last. -/
theorem deep_step {t t' : Site} (hstep : Work t t') {c : ℕ} (h : Deep t c) : Deep t' c := by
  obtain ⟨S, hS, hall⟩ := h
  refine ⟨S, hS, ?_⟩
  intro i hi
  have hold := hall i hi
  cases hstep <;> simp only [Function.update_apply] <;> grind

/-! ### W4. The invariant holds in every reachable state: R5, R21, R22, then W3 with R23, R17, R18, R20
Each sign is old or new. For an old sign, `ih` gives `Deep` in the old state. For a new sign, the guard
of `post` gives it. W3 carries both over to the new state. -/
theorem honest_of_canReach (t : Site) (ht : CanReach t) : Honest t := by
  obtain ⟨t₀, h₀, hr⟩ := ht
  induction hr with
  | refl => ?_
  | tail _ hstep ih => ?_
  · obtain ⟨hl, hs⟩ := h₀
    simp [Honest, hs]
  intro d hd
  apply deep_step hstep
  cases hstep with
  | fill k h => ?_
  | post c h => ?_
  · exact ih d hd
  simp only [Function.update_apply] at hd
  split_ifs at hd with heq
  · rw [heq]
    exact h
  · exact ih d hd

/-! ### W5. A symmetric claim: prove it for `c < d` as `key`, then use `key` twice: R12, R13
In the third case `key` gives the equation the other way round, and `h.symm : a = b` turns
`h : b = a` around. -/
example (f : ℕ → ℕ) (g : ∀ c d, c < d → f c ≤ f d ∧ f d ≤ f c) (a b : ℕ) : f a = f b := by
  have key : ∀ c d, c < d → f c = f d := by
    intro c d hlt
    have h := g c d hlt
    omega
  rcases lt_trichotomy a b with hlt | heq | hgt
  · exact key a b hlt
  · subst heq
    rfl
  · have h := key b a hgt
    exact h.symm

end H134Guide
