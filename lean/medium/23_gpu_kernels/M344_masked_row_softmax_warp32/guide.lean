/- Guide for M344 (Row softmax on a 32-lane warp with −∞ padding).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a vector with one live lane, a
zero-padded integer sum over 8 lanes, a max over 4 lanes).
Assumed: Lean basics (E001–E033) and E175 (`Real.exp`).
-/
import Mathlib

namespace M344Guide

/-! # Part R · Reference entries -/

/-! ## Part 1: a max is pinned by two inequalities -/

/-! ### R1. `apply le_antisymm` · goal `a = b` → two goals `a ≤ b` and `b ≤ a` -/
example {α : Type} [PartialOrder α] (a b : α) (h₁ : a ≤ b) (h₂ : b ≤ a) : a = b := by
  apply le_antisymm
  · exact h₁
  · exact h₂

/-! ### R2. `apply Finset.sup_le` · goal `s.sup f ≤ a` → `∀ b ∈ s, f b ≤ a` (every term is below)
`s.sup f` is the max of `f` over the finite set `s`, with `⊥` for an empty `s`; it needs an
`OrderBot` (a least element), which `WithBot ℝ` has and `ℝ` has not. Follow with `intro b hb`. -/
example {α β : Type} [SemilatticeSup α] [OrderBot α] (s : Finset β) (f : β → α) (a : α)
    (h : ∀ b ∈ s, f b ≤ a) : s.sup f ≤ a := by
  apply Finset.sup_le
  exact h

/-! ### R3. `unfold d` · goal: the name `d` → its body (here an `if … then … else …`) -/
def clip (n : ℕ) (k : ℕ) : ℕ := if k < n then k else n

example (n k : ℕ) (P : ℕ → Prop) (h : P (if k < n then k else n)) : P (clip n k) := by
  unfold clip
  exact h

/-! ### R4. `split` · goal with `if h : c then a else b` → two goals; the context gains `h✝ : c`,
resp. `h✝ : ¬c`. The `✝` marks a name you cannot type; `split_ifs with h` names it `h`. -/
example (c : Prop) [Decidable c] (a : c → ℕ) (b : ℕ) (P : ℕ → Prop) (ha : ∀ hc, P (a hc))
    (hb : P b) : P (if h : c then a h else b) := by
  split
  · exact ha _
  · exact hb

/-! ### R5. `WithBot.coe_le_coe` · `↑a ≤ ↑b ↔ a ≤ b` · goal: compare in `α` instead of `WithBot α`
`↑a : WithBot α` is `a` with a new bottom `⊥` (read: −∞) added below everything. -/
example (a b : ℝ) (h : a ≤ b) : (a : WithBot ℝ) ≤ (b : WithBot ℝ) := by
  rw [WithBot.coe_le_coe]
  exact h

/-! ### R6. `Finset.le_sup'` · `b ∈ s → f b ≤ s.sup' H f` (every term is below the max)
`s.sup' H f` is the max of `f` over `s`, where `H : s.Nonempty` proves `s` has an element; it needs
no `⊥`, so it works in `ℝ`. -/
example (n : ℕ) (H : (Finset.univ : Finset (Fin n)).Nonempty) (f : Fin n → ℝ) (i : Fin n) :
    f i ≤ Finset.univ.sup' H f := by
  exact Finset.le_sup' f (Finset.mem_univ i)

/-! ### R7. `bot_le` · `⊥ ≤ a`: a masked lane (`⊥`) is below everything -/
example (a : WithBot ℝ) : ⊥ ≤ a := by
  exact bot_le

/-! ### R8. `Finset.coe_sup'` · `↑(s.sup' H f) = s.sup (WithBot.some ∘ f)`
The max in `ℝ`, cast into `WithBot ℝ`, is the `WithBot` max of the cast terms. `WithBot.some` is the
cast `↑`. -/
example {β : Type} (s : Finset β) (H : s.Nonempty) (f : β → ℝ) (P : WithBot ℝ → Prop)
    (h : P (s.sup (WithBot.some ∘ f))) : P ↑(s.sup' H f) := by
  rw [Finset.coe_sup']
  exact h

/-! ### R9. `Function.comp_apply` · goal: `(f ∘ g) x` → `f (g x)` -/
example {α β γ : Type} (f : β → γ) (g : α → β) (x : α) (P : γ → Prop) (h : P (f (g x))) :
    P ((f ∘ g) x) := by
  rw [Function.comp_apply]
  exact h

/-! ### R10. `omega` · closes `↑i < 32` from `i : Fin n` and `n ≤ 32`
`omega` knows `↑i < n` for `i : Fin n` by itself. Use it inside an index: `⟨i.val, by omega⟩ : Fin 32`
is lane `i` of a warp. -/
example (n : ℕ) (hn : n ≤ 32) (i : Fin n) : i.val < 32 := by
  omega

/-! ### R11. `simp` on `if h : ↑i < n then f ⟨↑i, h⟩ else b` · goal → `f i`
`simp` proves the condition (`Fin.is_lt`), takes the `then` branch (`dif_pos`) and rebuilds
`⟨↑i, h⟩` into `i` (`Fin.eta`). Add your definition's name: `simp [d]`. -/
example (n : ℕ) (f : Fin n → ℝ) (b : ℝ) (i : Fin n) (P : ℝ → Prop) (h : P (f i)) :
    P (if h : i.val < n then f ⟨i.val, h⟩ else b) := by
  simp
  exact h

/-! ### R12. `Finset.le_sup` · `b ∈ s → f b ≤ s.sup f` (the `OrderBot` version of R6) -/
example (s : Finset ℕ) (f : ℕ → WithBot ℝ) (b : ℕ) (hb : b ∈ s) : f b ≤ s.sup f := by
  exact Finset.le_sup hb

/-! ## Part 2: splitting the 32 lanes into live and padded ones -/

/-! ### R13. `Nat.add_sub_cancel'` · `n ≤ m → n + (m - n) = m` -/
example (n : ℕ) (hn : n ≤ 8) (P : ℕ → Prop) (h : P 8) : P (n + (8 - n)) := by
  rw [Nat.add_sub_cancel' hn]
  exact h

/-! ### R14. `Fin.sum_congr'` · `h : a = b → ∑ i, f (Fin.cast h i) = ∑ i, f i`
Right to left, `rw [← Fin.sum_congr' _ h]` turns a sum over `Fin b` into a sum over `Fin a`. The
type of `h` fixes `b`, so of several sums only the one over `Fin b` is rewritten. -/
example (n : ℕ) (hn : n + (8 - n) = 8) (f : Fin 8 → ℝ) (P : ℝ → Prop)
    (h : P (∑ i : Fin (n + (8 - n)), f (Fin.cast hn i))) : P (∑ i : Fin 8, f i) := by
  rw [← Fin.sum_congr' _ hn]
  exact h

/-! ### R15. `Fin.sum_univ_add` · goal: a sum over `Fin (a + b)` → the first `a` terms + the last `b`
The first sum reads `f` at `Fin.castAdd b i` (value `i`), the second at `Fin.natAdd a i` (value
`a + i`). -/
example (a b : ℕ) (f : Fin (a + b) → ℝ) (P : ℝ → Prop)
    (h : P (∑ i : Fin a, f (Fin.castAdd b i) + ∑ i : Fin b, f (Fin.natAdd a i))) :
    P (∑ i, f i) := by
  rw [Fin.sum_univ_add]
  exact h

/-! ### R16. `simp` reads `Fin.cast`, `Fin.castAdd`, `Fin.natAdd` indices
Their values are `Fin.val_cast`, `Fin.val_castAdd`, `Fin.val_natAdd`: `i` and `a + j`. `simp` uses
these by itself, and then decides `↑i < a` (true, `Fin.is_lt`) and `a + ↑j < a` (false). -/
example (a b : ℕ) (hab : a + b = 8) (i : Fin a) (j : Fin b) (P : ℕ → ℕ → Prop)
    (h : P ↑i (a + ↑j)) :
    P (Fin.cast hab (Fin.castAdd b i)).val (Fin.cast hab (Fin.natAdd a j)).val := by
  simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]
  exact h

/-! ### R17. `simp [g]` for a `g` defined by cases on `WithBot` · evaluates `g ⊥` and `g ↑a`
`WithBot ℝ` has two kinds of elements: `⊥` and `↑a` for `a : ℝ`; a definition by `| ⊥ => … | (a : ℝ)
=> …` gets one equation for each. -/
noncomputable def g : WithBot ℝ → ℝ
  | ⊥ => 0
  | (a : ℝ) => Real.exp a

example (a : ℝ) (P : ℝ → Prop) (h : P (0 + Real.exp a)) : P (g ⊥ + g ↑a) := by
  simp only [g]
  exact h

/-! ## Part 3: the same pinning for `sup'` in `ℝ` -/

/-! ### R18. `apply Finset.sup'_le` · goal `s.sup' H f ≤ a` → `∀ b ∈ s, f b ≤ a` -/
example {β : Type} (s : Finset β) (H : s.Nonempty) (f : β → ℝ) (a : ℝ) (h : ∀ b ∈ s, f b ≤ a) :
    s.sup' H f ≤ a := by
  apply Finset.sup'_le
  exact h

/-! ### R19. `apply Finset.le_sup'_of_le _ hb` · goal `a ≤ s.sup' H f` → `a ≤ f b`
To show the max is at least `a`, name one term `f b` (with `hb : b ∈ s`) that is at least `a`. -/
example (n : ℕ) (H : (Finset.univ : Finset (Fin n)).Nonempty) (f : Fin n → ℝ) (i : Fin n) (a : ℝ)
    (h : a ≤ f i) : a ≤ Finset.univ.sup' H f := by
  apply Finset.le_sup'_of_le _ (Finset.mem_univ i)
  exact h

/-! ### R20. `norm_num` evaluates a max over `Fin 1` · goal: `Finset.univ.sup' H ![c]` → `c`
`![c]` is the vector with one entry `c` (`Fin 1 → ℝ`). `norm_num` (and `simp`) use
`Finset.univ_unique` (`univ = {default}`), `Matrix.cons_val_fin_one` (`![c] i = c`) and
`Finset.sup'_const` (the max of a constant is that constant). -/
example (c : ℝ) (H : (Finset.univ : Finset (Fin 1)).Nonempty) (P : ℝ → Prop) (h : P c) :
    P (Finset.univ.sup' H ![c]) := by
  norm_num
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A vector with one live lane: its `WithBot` max is at most that lane. R2–R4, R7
`oneLane a` holds `a` in lane 2 of 4 and `⊥` elsewhere. Together with W2 and R1 its max is `↑a`. -/
def oneLane (a : ℝ) (l : Fin 4) : WithBot ℝ := if l = 2 then ↑a else ⊥

example (a : ℝ) : Finset.univ.sup (oneLane a) ≤ ↑a := by
  apply Finset.sup_le
  intro l _
  unfold oneLane
  split
  · exact le_rfl
  · exact bot_le

/-! ### W2. ... and at least that lane: name the lane's value, rewrite back to it, R12
`rw [← hl]` turns the only `↑a` into `oneLane a 2`; `sup (oneLane a)` has no `↑a` in it, because
`oneLane a` is never applied there. -/
example (a : ℝ) : ↑a ≤ Finset.univ.sup (oneLane a) := by
  have hl : oneLane a 2 = ↑a := by simp [oneLane]
  rw [← hl]
  exact Finset.le_sup (Finset.mem_univ 2)

/-! ### W3. Zero padding is harmless for a SUM: 8 lanes, the first 3 live. R14, R15, then `simp`
(R16, R11): the live lanes read `v`, the padded ones add 0. -/
example (v : Fin 3 → ℤ) :
    ∑ l : Fin 8, (if h : l.val < 3 then v ⟨l.val, h⟩ else 0) = ∑ i, v i := by
  rw [← Fin.sum_congr' _ (show 3 + 5 = 8 by rfl)]
  rw [Fin.sum_univ_add]
  simp

/-! ### W4. A max over 4 lanes holding `-3, 0, 0, 0` is at most 0 (R18) and at least 0 (W5) -/
example : Finset.univ.sup' Finset.univ_nonempty ![(-3 : ℝ), 0, 0, 0] ≤ 0 := by
  apply Finset.sup'_le
  intro l _
  fin_cases l <;> simp

/-! ### W5. ... at least 0: lane 1 holds 0. R19 -/
example : 0 ≤ Finset.univ.sup' Finset.univ_nonempty ![(-3 : ℝ), 0, 0, 0] := by
  apply Finset.le_sup'_of_le _ (Finset.mem_univ 1)
  simp

end M344Guide
