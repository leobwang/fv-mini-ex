/- Guide for M352 (No look-ahead: non-anticipating strategies and backtest PnL).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Placeholders: `{α β : Type}`, with `α` playing the event type and `β` the action type; paths are
`u v : ℕ → α`, and `g : (ℕ → α) → ℕ → β` plays a strategy.
The guide's own objects, which are NOT the exercise's:
  `dbl`                 doubling, a one-line definition to unfold (R11);
  `pad`                 a path built from a three-step prefix `Fin 3 → ℤ`, then zeros (Part W);
  `tally`               the sum of squared moves of a path up to step `n` (Part W).
Part W: worked combinations on these objects.
Assumed: Lean basics (E001–E033), functions as values, `Finset.range` sums.
-/
import Mathlib

namespace M352Guide

/-! # Part R · Reference entries -/

/-! ## An `↔` with an `∃` on one side -/

/-! ### R1. `constructor` on `A ↔ B` · goal list: `A → B` (case `mp`), then `B → A` (case `mpr`) -/
example (A B : Prop) (hab : A → B) (hba : B → A) : A ↔ B := by
  constructor
  · exact hab
  · exact hba

/-! ### R2. `refine ⟨fun t x => …, ?_⟩` · goal: `∃ f, Q f` → `Q` of that function, NOT beta-reduced
The goal shows `(fun t x => g (t + 1) x) t x`: the function applied to arguments. Tactics such as
`apply`, `rw` and `exact` see through this (it is equal by computation, *beta reduction*). -/
example {α β : Type} (g : ℕ → α → β) (P : β → Prop) (h : ∀ t x, P (g (t + 1) x)) :
    ∃ f : ℕ → α → β, ∀ t x, P (f t x) := by
  refine ⟨fun t x => g (t + 1) x, ?_⟩
  intro t x
  exact h t x

/-! ## Extending a prefix to a whole path -/

/-! ### R3. `⟨s, proof⟩ : Fin (t + 1)` · an index below `t + 1` is a number and a proof of its bound
`refine ⟨s, ?_⟩` shows the bound as a goal; inside a term write `⟨s, by omega⟩`. -/
example (t s : ℕ) (hs : s ≤ t) : Fin (t + 1) := by
  refine ⟨s, ?_⟩
  omega

/-! ### R4. `if hs : c then a hs else b` and `default` · a dependent `if`: the `then` branch may use `hs`
`[Inhabited α]` gives a fixed element `default : α` (familiar types: `ℕ`, `ℤ`, `Bool`, functions
into them). Below, the path follows `p` up to step `t` and is `default` after it. -/
example {α : Type} [Inhabited α] (t : ℕ) (p : Fin (t + 1) → α) : ℕ → α := by
  intro s
  exact if hs : s ≤ t then p ⟨s, by omega⟩ else default

/-! ### R5. `apply h` · goal: the conclusion of `h` is matched, `h`'s hypothesis becomes the goal
The match works through beta reduction: `(fun k w => g w k) t v` is `g v t`. It also works when
`h`'s type is a definition whose body is a `∀ … → …` (Lean unfolds it). -/
example {α β : Type} (g : (ℕ → α) → ℕ → β)
    (h : ∀ (u v : ℕ → α) (t : ℕ), (∀ s ≤ t, u s = v s) → g u t = g v t) (u v : ℕ → α) (t : ℕ)
    (hag : ∀ s ≤ t, u s = v s) : g u t = (fun k w => g w k) t v := by
  apply h
  exact hag

/-! ### R6. `dif_pos` · `c → (if hc : c then a hc else b) = a _` · goal: take the `then` branch
`rw [dif_pos hs]` needs `hs : c` in hand. (`dif_neg` is the `else` branch.) If the two sides are
then equal by computation, `rw` closes the goal itself. -/
example {α : Type} [Inhabited α] (t s : ℕ) (p : Fin (t + 1) → α) (hs : s ≤ t) (P : α → Prop)
    (h : P (p ⟨s, Nat.lt_succ_of_le hs⟩)) :
    P (if hs : s ≤ t then p ⟨s, Nat.lt_succ_of_le hs⟩ else default) := by
  rw [dif_pos hs]
  exact h

/-! ## Comparing two applications of the same function -/

/-! ### R7. `rintro ⟨f, hf⟩ x hx` · context: unpacks an `∃` hypothesis and introduces the rest
`rintro` is `intro` with patterns; `⟨f, hf⟩` names the witness and its property. -/
example (g : ℕ → ℤ) : (∃ f : ℕ → ℤ, ∀ x, g x = f x) → ∀ x y, x = y → g x = g y := by
  rintro ⟨f, hf⟩ x y hxy
  rw [hxy]

/-! ### R8. `congr 1` · goal `f t a = f t b` → `a = b` (the equal arguments `t = t` close by themselves) -/
example {α β : Type} (f : (t : ℕ) → (Fin (t + 1) → α) → β) (t : ℕ) (a b : Fin (t + 1) → α)
    (h : ∀ i, a i = b i) : f t a = f t b := by
  congr 1
  exact funext h

/-! ### R9. `funext i` · goal: two functions are equal → their values at an arbitrary `i` are equal -/
example {α : Type} (t : ℕ) (a b : Fin (t + 1) → α) (h : ∀ i, a i = b i) : a = b := by
  funext i
  exact h i

/-! ### R10. `exact h i (by omega)` · closes `u ↑i = v ↑i` from `h : ∀ s ≤ t, u s = v s`
`↑i` is the number behind `i : Fin (t + 1)`; `omega` knows its bound `↑i < t + 1` by itself, so it
proves `↑i ≤ t`. (The bound is also available as `i.isLt`.) -/
example {α : Type} (u v : ℕ → α) (t : ℕ) (h : ∀ s ≤ t, u s = v s) (i : Fin (t + 1)) :
    u i = v i := by
  exact h i (by omega)

/-! ## Two sums with the same index set -/

/-- Doubling: a one-line definition to unfold. -/
def dbl (x : ℤ) : ℤ := 2 * x

/-! ### R11. `unfold d` · goal: the name `d` replaced by its body -/
example (x : ℤ) (P : ℤ → Prop) (h : P (2 * x)) : P (dbl x) := by
  unfold dbl
  exact h

/-! ### R12. `refine Finset.sum_congr rfl ?_` · goal: `∑ x ∈ s, f x = ∑ x ∈ s, g x` → termwise
`Finset.sum_congr : s₁ = s₂ → (∀ x ∈ s₂, f x = g x) → s₁.sum f = s₂.sum g`; `rfl` says the index
sets are the same. -/
example (f g : ℕ → ℤ) (n : ℕ) (h : ∀ x ∈ Finset.range n, f x = g x) :
    ∑ x ∈ Finset.range n, f x = ∑ x ∈ Finset.range n, g x := by
  refine Finset.sum_congr rfl ?_
  exact h

/-! ### R13. `Finset.mem_range` · `m ∈ Finset.range n ↔ m < n` · context, with `at ht` -/
example (t n : ℕ) (ht : t ∈ Finset.range n) (G : Prop) (hg : t < n → G) : G := by
  rw [Finset.mem_range] at ht
  exact hg ht

/-! ### R14. `fun s hs => h s (by omega)` · proves `∀ s ≤ t, …` from `h : ∀ s ≤ n, …` when `t < n`
A proof of `∀ s ≤ t, Q s` is a function taking `s` and `hs : s ≤ t`. Here it calls `h` and proves
`s ≤ n` by omega from `hs` and `ht`. Pass it straight to a hypothesis that wants it, or `have` it. -/
example {α : Type} (u v : ℕ → α) (t n : ℕ) (ht : t < n) (h : ∀ s ≤ n, u s = v s)
    (G : Prop) (hg : (∀ s ≤ t, u s = v s) → G) : G := by
  have h' : ∀ s ≤ t, u s = v s := fun s hs => h s (by omega)
  exact hg h'

/-! ### R15. `rw [h t (by omega)]` · goal: every `u t` becomes `v t`; `u (t + 1)` is untouched
`h t (by omega) : u t = v t`. `rw` rewrites the exact term `u t` only, so each point needs its own
rewrite; a hypothesis giving `g u t = g v t` is used the same way. -/
example {α : Type} (u v : ℕ → α) (t n : ℕ) (ht : t < n) (h : ∀ s ≤ n, u s = v s)
    (P : α → α → Prop) (hp : P (v t) (u (t + 1))) : P (u t) (u (t + 1)) := by
  rw [h t (by omega)]
  exact hp

/-! ## A counterexample -/

/-! ### R16. `intro h` on `¬ P` · `¬ P` is `P → False`: context gains `h : P`, goal is `False` -/
example (P : Prop) (hn : P → 1 = 2) : ¬ P := by
  intro h
  exact absurd (hn h) (by norm_num)

/-! ### R17. `have h0 := h a b (proof)` · context gains `h`'s conclusion at the arguments you chose
The arguments may be functions written on the spot, such as `fun _ => 0`. A hypothesis of `h`
can be proved inline with `(by …)`. -/
example (h : ∀ u : ℕ → ℤ, u 0 = u 1 → u 2 = u 3) : True := by
  have h0 := h (fun _ => 7) (by rfl)
  trivial

/-! ### R18. `Function.update_of_ne` · `a ≠ a' → Function.update f a' v a = f a` · goal
`Function.update f a' v` is `f` with the value at `a'` replaced by `v`. Away from `a'` it is `f`.
In `rw [Function.update_of_ne (by omega)]`, omega proves `a ≠ a'`. -/
example (P : ℤ → Prop) (s : ℕ) (hs : s ≤ 0) (h : P 0) :
    P (Function.update (fun _ : ℕ => (0 : ℤ)) 2 5 s) := by
  rw [Function.update_of_ne (by omega)]
  exact h

/-! ### R19. `Function.update_self` · `Function.update f a v a = v` · goal (a `simp` lemma) -/
example (P : ℤ → Prop) (h : P 5) : P (Function.update (fun _ : ℕ => (0 : ℤ)) 2 5 2) := by
  rw [Function.update_self]
  exact h

/-! ### R20. `simp at h0` · when `simp` turns `h0` into `False`, the goal is closed
Here `simp` evaluates the update (R19), and `0 = 5` is false in `ℤ`. -/
example (h0 : (0 : ℤ) = Function.update (fun _ : ℕ => (0 : ℤ)) 2 5 2) : False := by
  simp at h0

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. An `↔` with a witness on one side: R1; (→) R2, R5, `rfl`; (←) R7, `rw`.
A strategy that reads only the current event, two ways: as a property, and as a function `f` of the
step and the current event. -/
example {α β : Type} (g : (ℕ → α) → ℕ → β) :
    (∀ (u v : ℕ → α) (t : ℕ), u t = v t → g u t = g v t) ↔
      ∃ f : ℕ → α → β, ∀ u t, g u t = f t (u t) := by
  constructor
  · intro h
    refine ⟨fun t a => g (fun _ => a) t, ?_⟩
    intro u t
    apply h
    rfl
  · rintro ⟨f, hf⟩ u v t hag
    rw [hf u t, hf v t, hag]

/-- A path that follows the prefix `p` for steps 0, 1, 2 and is 0 after. -/
def pad (p : Fin 3 → ℤ) : ℕ → ℤ := fun s => if hs : s ≤ 2 then p ⟨s, by omega⟩ else 0

/-! ### W2. The padded path read back on its prefix is the prefix: R9, R11, R6 with omega. -/
example (p : Fin 3 → ℤ) : (fun i : Fin 3 => pad p i) = p := by
  funext i
  unfold pad
  rw [dif_pos (by omega)]

/-- The sum of squared moves of the path `a` over the steps `t < n`. -/
def tally (a : ℕ → ℤ) (n : ℕ) : ℤ := ∑ t ∈ Finset.range n, (a (t + 1) - a t) ^ 2

/-! ### W3. Two paths that agree up to step `n` have the same tally: R11, R12, R13, R15. -/
example (a b : ℕ → ℤ) (n : ℕ) (h : ∀ s ≤ n, a s = b s) : tally a n = tally b n := by
  unfold tally
  refine Finset.sum_congr rfl ?_
  intro t ht
  rw [Finset.mem_range] at ht
  rw [h t (by omega), h (t + 1) (by omega)]

/-! ### W4. Step 0 does not determine step 2: R16, R17 with R18, then R20. -/
example : ¬ ∀ u v : ℕ → ℤ, u 0 = v 0 → u 2 = v 2 := by
  intro h
  have h0 := h (fun _ => 0) (Function.update (fun _ => 0) 2 5) (by
    rw [Function.update_of_ne (by omega)])
  simp at h0

end M352Guide
