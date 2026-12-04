/- Guide for H192 (Ring all-reduce is correct for every n).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a running total, a walk back
along the ring, a relay that copies a value down a line of nodes).
Assumed: Lean basics.
-/
import Mathlib

namespace H192Guide

/-! # Part R · Reference entries -/

/-! ## Recursion on the step number -/

/-! ### R1. `induction s with | zero => ?_ | succ s ih => ?_` · goal list and context: a goal
about `s` → one for `0` and one for `s + 1`, whose context gains `ih`, the statement for `s`.
In a proof, write each case's tactics after its `=>` instead of `?_`. -/
example (P : ℕ → Prop) (h0 : P 0) (hs : ∀ s, P s → P (s + 1)) (s : ℕ) : P s := by
  induction s with | zero => ?_ | succ s ih => ?_
  · exact h0
  exact hs s ih

/-! ### R2. `rw [f]` on a definition by recursion · goal: `f … (t + 1)` → one step of its body
At `0` the definition is its base case already: `rfl` closes `f … 0 = base`. -/
def acc (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | t + 1 => acc f t + f t

example (f : ℕ → ℤ) (t : ℕ) (P : ℤ → Prop) (h : P (acc f t + f t)) : P (acc f (t + 1)) := by
  rw [acc]
  exact h

example (f : ℕ → ℤ) : acc f 0 = 0 := rfl

/-! ### R3. `push_cast` · goal: a cast of a sum `↑(s + 1)` → a sum of casts `↑s + 1` -/
example {n : ℕ} (s : ℕ) (P : ZMod n → Prop) (h : P ((s : ZMod n) + 1)) :
    P ((s + 1 : ℕ) : ZMod n) := by
  push_cast
  exact h

/-! ## `if` guards -/

/-! ### R4. `rw [if_neg]` · goal: `if c then a else b` → `b`, plus the side goal `¬c` -/
example {α : Type} (c : Prop) [Decidable c] (a b : α) (P : α → Prop) (h : P b) (hc : ¬c) :
    P (if c then a else b) := by
  rw [if_neg]
  exact h
  exact hc

/-! ### R5. `rw [if_pos hc]` · goal: `if c then a else b` → `a`, with `hc : c` given
`if_pos rfl` when the guard is `u = u`, the same term on both sides. -/
example {α : Type} (c : Prop) [Decidable c] (a b : α) (P : α → Prop) (h : P a) (hc : c) :
    P (if c then a else b) := by
  rw [if_pos hc]
  exact h

/-! ## Two nodes or chunks are different: casts below n are injective -/

/-! ### R6. `sub_right_inj` · `a - b = a - c ↔ b = c` · goal: cancel the common left part -/
example {α : Type} [AddGroup α] (a b c : α) (P : Prop → Prop) (h : P (b = c)) :
    P (a - b = a - c) := by
  rw [sub_right_inj]
  exact h

/-! ### R7. `ZMod.natCast_eq_natCast_iff'` · `(a : ZMod c) = (b : ZMod c) ↔ a % c = b % c` -/
example (a b c : ℕ) (P : Prop → Prop) (h : P (a % c = b % c)) :
    P ((a : ZMod c) = (b : ZMod c)) := by
  rw [ZMod.natCast_eq_natCast_iff']
  exact h

/-! ### R8. `Nat.mod_eq_of_lt` · `a < b → a % b = a` · goal: drop a `% b` that does nothing -/
example (a b : ℕ) (hab : a < b) (P : ℕ → Prop) (h : P a) : P (a % b) := by
  rw [Nat.mod_eq_of_lt hab]
  exact h

/-! ### R9. `omega` · closes a goal of linear arithmetic over ℕ and ℤ, using the hypotheses
`¬a = b`, `≤`, `<`, `+`, `-` (truncated on ℕ) and multiplication by numerals are all understood. -/
example (s t : ℕ) (hst : s + 1 ≤ t) : ¬t + 1 = s + 1 := by
  omega

/-! ## Induction with a free node -/

/-! ### R10. `induction s generalizing j with | zero => ?_ | succ s ih => ?_` · as R1, but the
hypothesis `ih` holds for EVERY `j`.
Without `generalizing j`, `ih` is about the one `j` of the goal, and the step cannot use it at
another node. -/
example {α : Type} (P : ℕ → α → Prop) (h0 : ∀ j, P 0 j) (hs : ∀ s, (∀ j, P s j) → ∀ j, P (s + 1) j)
    (s : ℕ) (j : α) : P s j := by
  induction s generalizing j with | zero => ?_ | succ s ih => ?_
  · exact h0 j
  exact hs s ih j

/-! A hypothesis that mentions `s` (here `hsm : s ≤ m`) is moved into `ih` too, AHEAD of the
generalized `j`: `ih : s ≤ m → ∀ (j : α), P s j`. So `ih` takes the bound first, then the node:
`ih (by omega) j'`. -/
example {α : Type} (P : ℕ → α → Prop) (m : ℕ) (h0 : ∀ j, P 0 j)
    (hs : ∀ s, s < m → (∀ j, P s j) → ∀ j, P (s + 1) j) (s : ℕ) (hsm : s ≤ m) (j : α) : P s j := by
  induction s generalizing j with | zero => ?_ | succ s ih => ?_
  · exact h0 j
  exact hs s (by omega) (ih (by omega)) j

/-! A generalized variable keeps its binder: with `{d : ℕ}` the hypothesis is
`ih : ∀ (j : α) {d : ℕ}, d ≤ s → P s j d`. Give the node and the bound; Lean reads `d` off the
bound's type. Named arguments `ih (j := j') (d := d') h` also work. -/
example {α : Type} (P : ℕ → α → ℕ → Prop) (h0 : ∀ j, P 0 j 0)
    (hs : ∀ s j d, d ≤ s + 1 → (∀ j' d', d' ≤ s → P s j' d') → P (s + 1) j d)
    (s : ℕ) (j : α) {d : ℕ} (hd : d ≤ s) : P s j d := by
  induction s generalizing j d with | zero => ?_ | succ s ih => ?_
  · obtain rfl : d = 0 := by omega
    exact h0 j
  exact hs s j d hd (fun j' d' h => ih j' h)

/-! ## Sums over `Finset.range` -/

/-! ### R11. `Finset.sum_range_succ'` · `∑ i ∈ range (m + 1), f i = ∑ i ∈ range m, f (i + 1) + f 0`
It peels off the FIRST term and shifts the rest. (`Finset.sum_range_succ` peels off the last.) -/
example {β : Type} [AddCommMonoid β] (f : ℕ → β) (m : ℕ) (P : β → Prop)
    (h : P (∑ i ∈ Finset.range m, f (i + 1) + f 0)) : P (∑ i ∈ Finset.range (m + 1), f i) := by
  rw [Finset.sum_range_succ']
  exact h

/-! ### R12. `add_comm` · `a + b = b + a` · goal: swap the two sides of the first `+` -/
example {β : Type} [AddCommMonoid β] (a b : β) (P : β → Prop) (h : P (b + a)) : P (a + b) := by
  rw [add_comm]
  exact h

/-! ### R13. `congr 1` · goal `f a b = f a' b'` → `a = a'` and `b = b'`
Arguments that are already the same on both sides give no goal. -/
example {α β γ : Type} (f : α → β → γ) (a a' : α) (b b' : β) (ha : a' = a) (hb : b' = b) :
    f a b = f a' b' := by
  congr 1
  exact ha.symm
  exact hb.symm

/-! ### R14. `Finset.sum_congr rfl` · two sums over the same set → the summands agree there
Then `intro k hk` names the index and its membership. -/
example {β : Type} [AddCommMonoid β] (f g : ℕ → β) (m : ℕ)
    (h : ∀ k ∈ Finset.range m, f k = g k) :
    ∑ k ∈ Finset.range m, f k = ∑ k ∈ Finset.range m, g k := by
  apply Finset.sum_congr rfl
  intro k hk
  exact h k hk

/-! ### R15. `Nat.cast_zero`, `sub_zero` · goal: `j - ↑0` → `j - 0` → `j` -/
example {n : ℕ} (j : ZMod n) (P : ZMod n → Prop) (h : P j) : P (j - ((0 : ℕ) : ZMod n)) := by
  rw [Nat.cast_zero]
  rw [sub_zero]
  exact h

/-! ## Reindexing a sum: `range n` onto `ZMod n` -/

/-! ### R16. `Finset.sum_nbij' i j hi hj left_neg right_neg h` · one sum equation → five goals
`i` sends the left index set into the right one and `j` back. The five goals: `i` maps into the
right set (hi), `j` maps into the left set (hj), `j ∘ i = id` on the left (left_neg), `i ∘ j = id`
on the right (right_neg), and the summands match along `i` (h). The product version
`Finset.prod_nbij'` calls the middle two `left_inv` and `right_inv`; the sum version renames them,
so `case left_neg =>` is the tag to type. The goals come out beta-reduced: Lean shows
`m - 1 - (m - 1 - a)`, not `(fun k => m - 1 - k) ((fun k => m - 1 - k) a)`, so `rw` with a lemma
about the reduced form (such as R20) fires right after `intro`. -/
example {β : Type} [AddCommMonoid β] (f : ℕ → β) (m : ℕ) :
    ∑ k ∈ Finset.range m, f k = ∑ k ∈ Finset.range m, f (m - 1 - k) := by
  apply Finset.sum_nbij' (fun k => m - 1 - k) (fun k => m - 1 - k)
  · intro k hk
    rw [Finset.mem_range] at hk ⊢
    omega
  · intro k hk
    rw [Finset.mem_range] at hk ⊢
    omega
  · intro k hk
    rw [Finset.mem_range] at hk
    omega
  · intro k hk
    rw [Finset.mem_range] at hk
    omega
  · intro k hk
    rw [Finset.mem_range] at hk
    congr 1
    omega

/-! ### R17. `Finset.mem_univ` · closes `a ∈ Finset.univ`: every element of a finite type is in it -/
example {α : Type} [Fintype α] (a : α) : a ∈ Finset.univ := Finset.mem_univ a

/-! ### R18. `Finset.mem_range` · `k ∈ Finset.range m ↔ k < m` · goal or hypothesis -/
example (k m : ℕ) (P : Prop → Prop) (h : P (k < m)) : P (k ∈ Finset.range m) := by
  rw [Finset.mem_range]
  exact h

/-! ### R19. `ZMod.val_lt` · `[NeZero n] → a.val < n` · closes the bound on an address -/
example {n : ℕ} [NeZero n] (a : ZMod n) : a.val < n := ZMod.val_lt a

/-! ### R20. `sub_sub_cancel` · `a - (a - b) = b` · goal -/
example {α : Type} [AddCommGroup α] (a b : α) (P : α → Prop) (h : P b) : P (a - (a - b)) := by
  rw [sub_sub_cancel]
  exact h

/-! ### R21. `ZMod.val_natCast_of_lt` · `a < n → (a : ZMod n).val = a` · goal -/
example {n a : ℕ} (ha : a < n) (P : ℕ → Prop) (h : P a) : P ((a : ZMod n).val) := by
  rw [ZMod.val_natCast_of_lt ha]
  exact h

/-! ### R22. `ZMod.natCast_zmod_val` · `[NeZero n] → (a.val : ZMod n) = a` · goal -/
example {n : ℕ} [NeZero n] (a : ZMod n) (P : ZMod n → Prop) (h : P a) :
    P ((a.val : ℕ) : ZMod n) := by
  rw [ZMod.natCast_zmod_val]
  exact h

/-! ## n - 1 steps: `↑(n - 1)` is `-1` in `ZMod n` -/

/-! ### R23. `Nat.cast_sub h` · `h : m ≤ k → ↑(k - m) = ↑k - ↑m` · goal
`NeZero.one_le : 1 ≤ n` is the `h` for `m = 1` when `[NeZero n]`. -/
example {n : ℕ} [NeZero n] (P : ZMod n → Prop) (h : P ((n : ZMod n) - ((1 : ℕ) : ZMod n))) :
    P ((n - 1 : ℕ) : ZMod n) := by
  rw [Nat.cast_sub NeZero.one_le]
  exact h

/-! ### R24. `ZMod.natCast_self` · `(n : ZMod n) = 0` · goal -/
example {n : ℕ} (P : ZMod n → Prop) (h : P 0) : P (n : ZMod n) := by
  rw [ZMod.natCast_self]
  exact h

/-! ### R25. `rw [e] at h` · context: rewrites the hypothesis `h`, not the goal -/
example {α : Type} (a b : α) (P Q : α → Prop) (e : a = b) (h : P a) (g : P b → Q b) : Q b := by
  rw [e] at h
  exact g h

/-! ### R26. `Nat.sub_add_cancel h` · `h : m ≤ k → k - m + m = k` · goal or hypothesis -/
example {n : ℕ} [NeZero n] (P : ℕ → Prop) (h : P n) : P (n - 1 + 1) := by
  rw [Nat.sub_add_cancel NeZero.one_le]
  exact h

/-! ## Case splits in the step -/

/-! ### R27. `obtain rfl : d = e := by tac` · context: proves `d = e` and replaces the variable `d`
by `e` everywhere (`d` must be a local variable). -/
example (d : ℕ) (hd : d ≤ 0) (P : ℕ → Prop) (h : P 0) : P d := by
  obtain rfl : d = 0 := by omega
  exact h

/-! ### R28. `split_ifs with h` · goal with `if c then a else b` → two goals, `h : c` and `h : ¬c` -/
example {α : Type} (c : Prop) [Decidable c] (a b : α) (P : α → Prop) (ha : c → P a)
    (hb : ¬c → P b) : P (if c then a else b) := by
  split_ifs with h
  · exact ha h
  · exact hb h

/-! ### R29. `by_contra h` · goal `G` → goal `False`, context gains `h : ¬G` -/
example (d s : ℕ) (hd : d ≤ s + 1) (hne : d ≠ s + 1) : d ≤ s := by
  by_contra h
  omega

/-! ### R30. `apply h` with `h : ¬c` · goal `False` → goal `c` -/
example (c : Prop) (hc : c) (h : ¬c) : False := by
  apply h
  exact hc

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Two different hop counts below n name different nodes: R6, R7, R8 twice, R9 -/
example {n : ℕ} (j : ZMod n) {a b : ℕ} (hb : b < n) (hab : a < b) :
    ¬j - (a : ZMod n) = j - (b : ZMod n) := by
  rw [sub_right_inj]
  rw [ZMod.natCast_eq_natCast_iff']
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hb]
  omega

/-! ### W2. Induction generalizing the node: walking back `t` hops from `j` lands at `j - t`
`back t j` is the node t hops upstream of `j`. The step moves to `j - 1` first, so the
hypothesis is needed at another node (R10). R2 unfolds one hop, R3 and `ring` finish. -/
def back {n : ℕ} : ℕ → ZMod n → ZMod n
  | 0, j => j
  | t + 1, j => back t (j - 1)

example {n : ℕ} (t : ℕ) (j : ZMod n) : back t j = j - t := by
  induction t generalizing j with
  | zero =>
    rw [back, Nat.cast_zero, sub_zero]
  | succ t ih =>
    rw [back, ih (j - 1)]
    push_cast
    ring

/-! ### W3. Reindexing by the address: `k ↦ ↑k` sends `range n` onto `ZMod n` (R16–R19, R21, R22) -/
example {n : ℕ} [NeZero n] {β : Type} [AddCommMonoid β] (f : ZMod n → β) :
    ∑ k ∈ Finset.range n, f (k : ZMod n) = ∑ i, f i := by
  apply Finset.sum_nbij' (fun (k : ℕ) => (k : ZMod n)) (fun i => i.val)
  · intro k _
    exact Finset.mem_univ _
  · intro i _
    rw [Finset.mem_range]
    exact ZMod.val_lt i
  · intro k hk
    rw [Finset.mem_range] at hk
    exact ZMod.val_natCast_of_lt hk
  · intro i _
    exact ZMod.natCast_zmod_val i
  · intro k _
    rfl

/-! ### W4. A relay down a line of nodes: after `t` steps, nodes `0, …, t` hold node 0's value
At step `s` the node whose upstream is `s` copies its upstream's value. The step splits on the
guard (R28). Guard true: the hypothesis at `d := t` (R10 with `d` free). Guard false: `d` is
not `t + 1`, so `d ≤ t` (R29, R27, then R30 and the guard). -/
def relay {n : ℕ} (s : ℕ) (b : ZMod n → ℤ) (j : ZMod n) : ℤ :=
  if j - 1 = (s : ZMod n) then b (j - 1) else b j

def relays {n : ℕ} (b : ZMod n → ℤ) : ℕ → ZMod n → ℤ
  | 0 => b
  | t + 1 => relay t (relays b t)

example {n : ℕ} (b : ZMod n → ℤ) (t : ℕ) {d : ℕ} (hd : d ≤ t) :
    relays b t (d : ZMod n) = b 0 := by
  induction t generalizing d with
  | zero =>
    obtain rfl : d = 0 := by omega
    rw [Nat.cast_zero]
    rfl
  | succ t ih =>
    rw [relays, relay]
    split_ifs with h
    · rw [h]
      exact ih le_rfl
    · have hdt : d ≤ t := by
        by_contra hc
        obtain rfl : d = t + 1 := by omega
        apply h
        push_cast
        ring
      exact ih hdt

end H192Guide
