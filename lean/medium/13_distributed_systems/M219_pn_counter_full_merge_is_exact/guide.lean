/- Guide for M219 (PN-counter: the full merge is exact, a single replica is not).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis named `g`, `g₁` or `g₂` in an entry is only there to finish the example.
The entries that need a protocol use the guide's own toy, NOT the exercise's counter: four water
tanks and one shared limit. `Pump` is its step relation, `CanReach` its reachable states, and `Capped`
its invariant.
Part W: worked combinations on that toy, and on a list of heights.
Assumed: Lean basics (E001–E033) and E138 (induction over a run, on the same toy).
-/
import Mathlib

namespace M219Guide

/-- Toy state: a shared limit, and the water level of each of four tanks. -/
structure Tanks where
  limit : ℕ
  level : Fin 4 → ℕ

/-- Toy start: limit 5, all tanks empty. -/
def tanks₀ : Tanks := { limit := 5, level := fun _ => 0 }
def Start (t : Tanks) : Prop := t = tanks₀

/-- Toy steps: add one unit to tank `k` while it is below the limit, or raise the limit. -/
inductive Pump (t : Tanks) : Tanks → Prop
  | fill (k : Fin 4) (h : t.level k < t.limit) :
      Pump t { limit := t.limit, level := Function.update t.level k (t.level k + 1) }
  | raise (h : t.limit < 100) : Pump t { limit := t.limit + 1, level := t.level }

/-- A run of zero or more steps leads from the start to `t`. -/
def CanReach (t : Tanks) : Prop := ∃ t₀, Start t₀ ∧ Relation.ReflTransGen Pump t₀ t

/-- Toy invariant: no tank and no limit is above 100. W1 shows how the second part was found. -/
def Capped (t : Tanks) : Prop := (∀ i, t.level i ≤ 100) ∧ t.limit ≤ 100

/-! # Part R · Reference entries -/

/-! ## Induction over a run -/

/-! ### R1. `obtain ⟨x, ha, hb⟩ := h` · context: `h : ∃ x, A x ∧ B x` → `x`, `ha : A x`, `hb : B x` -/
example {α : Type} (A B : α → Prop) (G : Prop) (h : ∃ x, A x ∧ B x) (g : ∀ x, A x → B x → G) : G := by
  obtain ⟨x, ha, hb⟩ := h
  exact g x ha hb

/-! `obtain` also looks through a definition: `Capped t` is a name for an `∧`. -/
example (t : Tanks) (G : Prop) (h : Capped t) (g : (∀ i, t.level i ≤ 100) → t.limit ≤ 100 → G) :
    G := by
  obtain ⟨hlev, hlim⟩ := h
  exact g hlev hlim

/-! ### R2. `induction hr with | refl => ?_ | tail _ hstep ih => ?_` · goal list: one goal per rule
`Relation.ReflTransGen r a b`: finitely many `r`-steps lead from `a` to `b`. Its two rules are `refl`
(zero steps) and `tail` (a run to `b✝`, then one step `r b✝ c✝`). `ih` is the goal for `b✝`. -/
example {α : Type} (r : α → α → Prop) (P : α → Prop) (a b : α) (g₁ : P a)
    (g₂ : ∀ x y, r x y → P x → P y) (hr : Relation.ReflTransGen r a b) : P b := by
  induction hr with
  | refl => ?_
  | tail _ hstep ih => ?_
  · exact g₁
  · exact g₂ _ _ hstep ih

/-! ### R3. `subst h` · context loses `h : x = a` and `x`; goal: `x` → `a`
It looks through a definition too: `Start t` is a name for `t = tanks₀`. -/
example (t : Tanks) (P : Tanks → Prop) (h : Start t) (g : P tanks₀) : P t := by
  subst h
  exact g

/-! ## One action, one conjunct of the invariant -/

/-! ### R4. `cases hstep with | fill k h => ?_ | raise h => ?_` · goal list: one goal per action
The next state `t'` is replaced by what the action builds. -/
example (t t' : Tanks) (P : Tanks → Prop) (hstep : Pump t t')
    (g₁ : ∀ k, t.level k < t.limit →
      P { limit := t.limit, level := Function.update t.level k (t.level k + 1) })
    (g₂ : t.limit < 100 → P { limit := t.limit + 1, level := t.level }) : P t' := by
  cases hstep with
  | fill k h => ?_
  | raise h => ?_
  · exact g₁ k h
  · exact g₂ h

/-! Actions whose proofs are the same can share one: list their patterns before a single `=>`. A
proof written after that `=>` runs once per action. Here `?_` leaves the two goals open, to show them. -/
example (t t' : Tanks) (hstep : Pump t t') : t.limit ≤ t'.limit := by
  cases hstep with
  | fill k h | raise h => ?_
  · grind
  · grind

/-! ### R5. `constructor` · goal list: an invariant that is a name for `A ∧ B` → goals `A` and `B`
No `unfold` is needed. -/
example (t : Tanks) (g₁ : ∀ i, t.level i ≤ 100) (g₂ : t.limit ≤ 100) : Capped t := by
  constructor
  · exact g₁
  · exact g₂

/-! ### R6. `simp only [Function.update_apply]` · goal: an updated function at `i` → an `if`
`Function.update f k v` is `f` with the value at `k` replaced by `v`. The lemma is
`Function.update f k v i = if i = k then v else f i`. -/
example {β : Type} (f : Fin 4 → β) (k i : Fin 4) (v : β) (P : β → Prop)
    (g : P (if i = k then v else f i)) : P (Function.update f k v i) := by
  simp only [Function.update_apply]
  exact g

/-! ### R7. `split_ifs with h` · goal list: a goal with `if c` → one goal with `h : c`, one with `h : ¬c`
It also works when a field is read off the `if`, as in `(if c then t else u).limit`. -/
example (c : Prop) [Decidable c] (t u : Tanks) (P : ℕ → Prop) (g₁ : c → P t.limit)
    (g₂ : ¬c → P u.limit) : P (if c then t else u).limit := by
  split_ifs with h
  · exact g₁ h
  · exact g₂ h

/-! ### R8. `grind` · closes a goal; it picks the instances of `∀ i, …` hypotheses by itself
Here it uses `h` at `i` and `hk`, reads the field off the structure literal, and does the arithmetic. -/
example (f : Fin 4 → Tanks) (i k : Fin 4) (h : ∀ i, (f i).limit ≤ 9) (hk : (f k).limit ≤ 8) :
    ({ limit := (f k).limit + 1, level := (f i).level } : Tanks).limit ≤ 9 ∧ (f i).limit ≤ 9 := by
  grind

/-! ### R9. `grind [Pi.sup_apply]` · the same, and it may use the lemma in the brackets
`Pi.sup_apply : (f ⊔ g) i = f i ⊔ g i`: a `⊔` of functions is computed index by index. On numbers `⊔` is
`max`. -/
example {ι : Type} (f g : ι → ℕ) (i : ι) (m : ℕ) (hf : f i ≤ m) (hg : g i ≤ m) :
    (f ⊔ g) i ≤ m := by
  grind [Pi.sup_apply]

/-! ## The least upper bound of finitely many things -/

/-! ### R10. `apply le_antisymm` · goal list: `a = b` → `a ≤ b` and `b ≤ a` -/
example {α : Type} [PartialOrder α] (a b : α) (g₁ : a ≤ b) (g₂ : b ≤ a) : a = b := by
  apply le_antisymm
  · exact g₁
  · exact g₂

/-! ### R11. `apply Finset.sup_le` · goal: `s.sup f ≤ a` → every `f b` with `b ∈ s` is `≤ a`
`s.sup f` is the least upper bound of the values `f b`, for `b` in the finite set `s`. -/
example {α β : Type} [SemilatticeSup α] [OrderBot α] (s : Finset β) (f : β → α) (a : α)
    (g : ∀ b ∈ s, f b ≤ a) : s.sup f ≤ a := by
  apply Finset.sup_le
  exact g

/-! ### R12. `intro j` · goal: `f ≤ g` between functions → `f j ≤ g j`
`f ≤ g` is a name for `∀ j, f j ≤ g j`. -/
example {ι : Type} (f g : ι → ℕ) (h : ∀ j, f j ≤ g j) : f ≤ g := by
  intro j
  exact h j

/-! Read the other way: a hypothesis `h : f ≤ g` can be applied to an index. -/
example {ι : Type} (f g : ι → ℕ) (j : ι) (G : Prop) (h : f ≤ g) (g₁ : f j ≤ g j → G) : G := by
  have hj := h j
  exact g₁ hj

/-! ### R13. `have h := Finset.le_sup (f := f) hb` · context gains `h : f b ≤ s.sup f`
`hb : b ∈ s`. For `s = Finset.univ`, the set of all elements, `hb` is `Finset.mem_univ b`. -/
example {α β : Type} [SemilatticeSup α] [OrderBot α] [Fintype β] (f : β → α) (b : β) (G : Prop)
    (g : f b ≤ Finset.univ.sup f → G) : G := by
  have h := Finset.le_sup (f := f) (Finset.mem_univ b)
  exact g h

/-! ## Using your own lemmas -/

/-! ### R14. `apply foo` · goal list: the conclusion of `foo` → one goal per hypothesis of `foo`
Lean finds the values of `x` and `y` by comparing the goal with the conclusion of `foo`. -/
example {α : Type} (A B : α → Prop) (C : α → α → Prop) (a b : α)
    (foo : ∀ x y, A x → B y → C x y) (g₁ : A a) (g₂ : B b) : C a b := by
  apply foo
  · exact g₁
  · exact g₂

/-! ### R15. `exact (h i j).1` · closes the goal with the first half of an `∧` under `∀`; `.2` is the second -/
example {ι : Type} (A B : ι → ι → Prop) (i j : ι) (h : ∀ i j, A i j ∧ B i j) : A i j := by
  exact (h i j).1

/-! ### R16. `unfold D E` · goal: the defined names `D` and `E` → their bodies -/
def total (t : Tanks) : ℕ := ∑ i, t.level i
def spare (t : Tanks) : ℕ := 4 * t.limit - total t
example (t : Tanks) (P : ℕ → Prop) (g : P (4 * t.limit - ∑ i, t.level i)) : P (spare t) := by
  unfold spare total
  exact g

/-! ## A concrete run -/

/-! ### R17. `refine ⟨_, h, ?_⟩` · goal: `∃ x, A x ∧ B x` → `B a`, when `h : A a`
You do not write the witness: Lean reads it off the type of `h`. -/
example {α : Type} (A B : α → Prop) (a : α) (h : A a) (g : B a) : ∃ x, A x ∧ B x := by
  refine ⟨_, h, ?_⟩
  exact g

/-! ### R18. `.tail (.single h₁) h₂` · closes the goal: a run of two steps
`Relation.ReflTransGen.single : r a b → Relation.ReflTransGen r a b` is a run of one step, and
`Relation.ReflTransGen.tail` adds one step at the end of a run. When the expected type is a run, you
can write `.single` and `.tail` for them. -/
example {α : Type} (r : α → α → Prop) (a b c : α) (h₁ : r a b) (h₂ : r b c) :
    Relation.ReflTransGen r a c := by
  exact .tail (.single h₁) h₂

/-! ### R19. `decide` · closes a concrete statement by computing it
It unfolds your definitions, and it computes updates and sums over `Fin n`. -/
example : ∑ i, ((Function.update tanks₀.level 2 7 i : ℕ) : ℤ) < 8 := by
  decide

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Finding an invariant: read the goal that is stuck
Claim: no tank is ever above 100. Take the claim alone as the invariant (`hlev`) and try the action
`fill k`. After R6 and R7, the case `i = k` asks for `t.level k + 1 ≤ 100`. The guard gives only
`t.level k < t.limit`, and nothing bounds `t.limit`. So the invariant must say more: `t.limit ≤ 100`.
Here that missing fact is the hypothesis `hlim`; in `Capped` it is the second conjunct. -/
example (t : Tanks) (k i : Fin 4) (hlev : ∀ i, t.level i ≤ 100) (h : t.level k < t.limit)
    (hlim : t.limit ≤ 100) : Function.update t.level k (t.level k + 1) i ≤ 100 := by
  simp only [Function.update_apply]
  split_ifs with hik
  · grind
  · grind

/-! ### W2. The whole induction with the stronger invariant: R1, R2, R3, then R4, R5 and R6–R8 -/
theorem capped_of_canReach (t : Tanks) (ht : CanReach t) : Capped t := by
  obtain ⟨t₀, h₀, hr⟩ := ht
  induction hr with
  | refl => ?_
  | tail _ hstep ih => ?_
  · subst h₀
    simp [Capped, tanks₀]
  obtain ⟨hlev, hlim⟩ := ih
  cases hstep with
  | fill k h => ?_
  | raise h => ?_
  · constructor
    · intro i
      simp only [Function.update_apply]
      split_ifs <;> grind
    · exact hlim
  · constructor
    · exact hlev
    · grind

/-! ### W3. An updated function whose values are structures: R6, R7, then R8 on each goal
Tank system `k` gets one more unit in its tank `k`. Without `split_ifs`, `grind` fails here. On
simpler goals of this shape it can succeed without the split. -/
example (f : Fin 4 → Tanks) (k i j : Fin 4) (h : ∀ i j, (f i).level j ≤ 9)
    (hk : ∀ j, (f k).level j ≤ 8) :
    (Function.update f k
      { limit := (f k).limit
        level := Function.update (f k).level k ((f k).level k + 1) } i).level j ≤ 9 := by
  simp only [Function.update_apply]
  split_ifs with hik
  · grind
  · grind

/-! ### W4. A maximum that one member reaches: R10, R11, R13
No peak is above 8849 metres, and peak 2 is that high. -/
example (height : Fin 4 → ℕ) (hb : ∀ i, height i ≤ 8849) (h2 : height 2 = 8849) :
    Finset.univ.sup height = 8849 := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i hi
    exact hb i
  have h := Finset.le_sup (f := height) (Finset.mem_univ 2)
  rw [h2] at h
  exact h

/-! ### W5. A concrete run: raise the limit, then fill tank 2 (R17, R18, R19)
The guard of each action is proved in place by `(by decide)`. The exercise's actions have no guard. -/
example : ∃ t, CanReach t ∧ t.level 2 < t.limit ∧ t.level 0 < t.level 2 := by
  refine ⟨_, ⟨tanks₀, rfl, .tail (.single (.raise (by decide))) (.fill 2 (by decide))⟩, ?_, ?_⟩
  · decide
  · decide

end M219Guide
