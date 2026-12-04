/- Guide for M338 (Shared-memory tree reduction with __syncthreads).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (an iterated shift of a memory,
a sum split in halves, a masked sum, a loop that writes only low slots, one write read back).
Assumed: Lean basics (E001–E033), including `induction n with | zero => … | succ n ih => …`.
-/
import Mathlib

namespace M338Guide

/-! # Part R · Reference entries -/

/-! ## Induction over a changing memory -/

/-! ### R1. `induction k generalizing f with | zero => ?_ | succ k ih => ?_` · goal list and context
`generalizing f` takes `f` out of the context before the induction and puts it back in each case, so
`ih` is `∀ f, …`: it holds for every memory, not only the one you started with. The arms `?_` leave
both cases as goals, so the infoview shows them. -/
example (P : ℕ → (ℕ → ℤ) → Prop) (h0 : ∀ f, P 0 f) (hs : ∀ k, (∀ f, P k f) → ∀ f, P (k + 1) f)
    (k : ℕ) (f : ℕ → ℤ) : P k f := by
  induction k generalizing f with | zero => ?_ | succ k ih => ?_
  · exact h0 f
  · exact hs k ih f

/-! ### R2. `rw [d]` · goal: a defined name → its body; for a recursive `d`, one level at `k + 1`
`rw [iter]` uses the equation `iter (k + 1) f = iter k (shift f)`. It needs the argument in the form
`0` or `k + 1`: on `iter k f` with a variable `k` it fails. `simp [d]` does the same and may close the
goal. -/
def shift (f : ℕ → ℤ) (i : ℕ) : ℤ := f (i + 1)

def iter : ℕ → (ℕ → ℤ) → ℕ → ℤ
  | 0, f => f
  | k + 1, f => iter k (shift f)

example (k : ℕ) (f : ℕ → ℤ) (P : (ℕ → ℤ) → Prop) (h : P (iter k (shift f))) :
    P (iter (k + 1) f) := by
  rw [iter]
  exact h

/-! ## Splitting a sum in two halves -/

/-! ### R3. `pow_succ` · `a ^ (n + 1) = a ^ n * a` -/
example (a n : ℕ) (P : ℕ → Prop) (h : P (a ^ n * a)) : P (a ^ (n + 1)) := by
  rw [pow_succ]
  exact h

/-! ### R4. `mul_two` · `n * 2 = n + n` -/
example (n : ℕ) (P : ℕ → Prop) (h : P (n + n)) : P (n * 2) := by
  rw [mul_two]
  exact h

/-! ### R5. `Finset.sum_range_add` · goal: a sum over `range (n + m)` → first `n` terms + last `m`
The second sum is re-indexed from 0: its terms are `f (n + x)`, with `n` on the LEFT. -/
example (f : ℕ → ℤ) (n m : ℕ) (P : ℤ → Prop)
    (h : P (∑ x ∈ Finset.range n, f x + ∑ x ∈ Finset.range m, f (n + x))) :
    P (∑ x ∈ Finset.range (n + m), f x) := by
  rw [Finset.sum_range_add]
  exact h

/-! ### R6. `Finset.sum_add_distrib` · `∑ (f x + g x) = ∑ f x + ∑ g x`; right to left (`←`) merges
two sums over the same set into one -/
example (s : Finset ℕ) (f g : ℕ → ℤ) (P : ℤ → Prop) (h : P (∑ x ∈ s, (f x + g x))) :
    P (∑ x ∈ s, f x + ∑ x ∈ s, g x) := by
  rw [← Finset.sum_add_distrib]
  exact h

/-! ## Comparing two sums term by term -/

/-! ### R7. `apply Finset.sum_congr rfl`, then `intro x hx` · goal: equal sums → equal terms
`Finset.sum_congr : s₁ = s₂ → (∀ x ∈ s₂, f x = g x) → s₁.sum f = s₂.sum g`; `rfl` says the two sets
are the same. You get `hx : x ∈ s` to use. -/
example (s : Finset ℕ) (f g : ℕ → ℤ) (h : ∀ x ∈ s, f x = g x) :
    ∑ x ∈ s, f x = ∑ x ∈ s, g x := by
  apply Finset.sum_congr rfl
  intro x hx
  exact h x hx

/-! ### R8. `rw [Finset.mem_range] at hx` · context: `hx : x ∈ Finset.range n` → `hx : x < n` -/
example (x n : ℕ) (hx : x ∈ Finset.range n) (G : Prop) (h : x < n → G) : G := by
  rw [Finset.mem_range] at hx
  exact h hx

/-! ### R9. `if_pos hc`, `if_neg hc` · goal: `if c then a else b` → `a` (from `hc : c`) or `b`
(from `hc : ¬c`) -/
example (c : Prop) [Decidable c] (a b : ℤ) (hc : c) (P : ℤ → Prop) (h : P a) :
    P (if c then a else b) := by
  rw [if_pos hc]
  exact h

example (c : Prop) [Decidable c] (a b : ℤ) (hc : ¬c) (P : ℤ → Prop) (h : P b) :
    P (if c then a else b) := by
  rw [if_neg hc]
  exact h

/-! ### R10. `rw [add_comm i]` · goal: the first `i + _` → `_ + i`
`add_comm a b : a + b = b + a`. Plain `rw [add_comm]` swaps the FIRST sum it meets, maybe the wrong
one; giving the first argument `i` picks the sum that starts with `i`. -/
example (i n : ℕ) (f : ℕ → ℤ) (P : ℤ → Prop) (h : P (f i + f (n + i))) : P (f i + f (i + n)) := by
  rw [add_comm i]
  exact h

/-! ## Loops over a list of threads -/

/-! ### R11. `induction l with | nil => ?_ | cons t l ih => ?_` · goal list and context
Induction on a list: a statement about `[]`, and one about `t :: l` (the list with first element `t`
and rest `l`) with `ih` for `l`. When the goal is `∀ m, …`, so is `ih`: it holds for every memory. -/
example (P : List ℕ → (ℕ → ℤ) → Prop) (h0 : ∀ m, P [] m)
    (hs : ∀ t l, (∀ m, P l m) → ∀ m, P (t :: l) m) (l : List ℕ) : ∀ m, P l m := by
  induction l with | nil => ?_ | cons t l ih => ?_
  · exact h0
  · exact hs t l ih

/-! ### R12. `List.foldl_cons` · goal: a loop over `a :: l` → the loop over `l` started from one step
`f b a` (the first element runs first) -/
example {α β : Type} (f : β → α → β) (b : β) (a : α) (l : List α) (P : β → Prop)
    (h : P (List.foldl f (f b a) l)) : P (List.foldl f b (a :: l)) := by
  rw [List.foldl_cons]
  exact h

/-! ### R13. `rw [List.nodup_cons] at h` · context: `(a :: l).Nodup` → `a ∉ l ∧ l.Nodup`
`l.Nodup` says no element of `l` appears twice. Take the parts with `h.1` and `h.2`. -/
example (a : ℕ) (l : List ℕ) (h : (a :: l).Nodup) (G : Prop) (hg : a ∉ l ∧ l.Nodup → G) : G := by
  rw [List.nodup_cons] at h
  exact hg h

/-! ### R14. `rw [List.forall_mem_cons] at h` · context: `∀ x ∈ a :: l, p x` → `p a ∧ ∀ x ∈ l, p x` -/
example (a : ℕ) (l : List ℕ) (p : ℕ → Prop) (h : ∀ x ∈ a :: l, p x) (G : Prop)
    (hg : (p a ∧ ∀ x ∈ l, p x) → G) : G := by
  rw [List.forall_mem_cons] at h
  exact hg h

/-! ### R15. `by_cases h : p` · goal list: one goal with `h : p`, one with `h : ¬p` -/
example (p G : Prop) (h1 : p → G) (h2 : ¬p → G) : G := by
  by_cases h : p
  · exact h1 h
  · exact h2 h

/-! ### R16. `subst h` · context: `h : a = n` disappears and `n` is replaced by `a` everywhere -/
example (a n : ℕ) (h : a = n) (P : ℕ → ℕ → Prop) (hp : ∀ x, P x x) : P a n := by
  subst h
  exact hp a

/-! ## Reading a memory after a write -/

/-! ### R17. `simp`, `simp [hne]` · goal: slot `a` of `Function.update f i v` → `v` or `f a`
`Function.update f i v` is `f` with slot `i` set to `v`. `simp` reads slot `i` by itself
(`Function.update_self`); for another slot it needs `hne : a ≠ i` (`Function.update_of_ne`). -/
example (f : ℕ → ℤ) (i : ℕ) (v : ℤ) (P : ℤ → Prop) (h : P v) : P (Function.update f i v i) := by
  simp
  exact h

example (f : ℕ → ℤ) (i a : ℕ) (v : ℤ) (hne : a ≠ i) (P : ℤ → Prop) (h : P (f a)) :
    P (Function.update f i v a) := by
  simp [hne]
  exact h

/-! ### R18. `simp [ha]` · goal: an `if` on list membership → its branch
With `ha : a ∈ l` or `ha : a ∉ l` in the brackets `simp` decides `a ∈ l`; for `a ∈ t :: l` it uses
`List.mem_cons : a ∈ t :: l ↔ a = t ∨ a ∈ l`, so `a ∉ t :: l` needs `a ≠ t` too. -/
example (a t : ℕ) (l : List ℕ) (ha : a ∈ l) (x y : ℤ) (P : ℤ → Prop) (h : P x) :
    P (if a ∈ t :: l then x else y) := by
  simp [ha]
  exact h

example (a t : ℕ) (l : List ℕ) (ha : a ∉ l) (hat : a ≠ t) (x y : ℤ) (P : ℤ → Prop) (h : P y) :
    P (if a ∈ t :: l then x else y) := by
  simp [ha, hat]
  exact h

/-! ### R19. `omega` · closes linear arithmetic over `ℕ` and `ℤ`, using the hypotheses
It also reads the linear parts of an `∧` hypothesis, and proves `≠` goals. -/
example (a s t : ℕ) (l : List ℕ) (h : t < s ∧ ∀ x ∈ l, x < s) : a + s ≠ t := by
  omega

/-! ## From a permutation of `List.range n` -/

/-! ### R20. `rw [hl.nodup_iff]`, `List.nodup_range` · goal: `l.Nodup` → `(List.range n).Nodup`
`hl : l.Perm l'` (written `l ~ l'`) says `l'` is `l` reordered; `hl.nodup_iff : l.Nodup ↔ l'.Nodup`,
and `List.nodup_range : (List.range n).Nodup`. -/
example (n : ℕ) (l : List ℕ) (hl : l.Perm (List.range n)) : l.Nodup := by
  rw [hl.nodup_iff]
  exact List.nodup_range

/-! ### R21. `hl.mem_iff`, `List.mem_range` · `x ∈ l` → `x ∈ List.range n` → `x < n`
`rw [hl.mem_iff, List.mem_range] at hx` works on a hypothesis. Inside `(fun a => if a ∈ l …) x` the
membership mentions the bound `a`, and `rw` fails; `simp only [hl.mem_iff, List.mem_range]` first
reduces the `fun` and then rewrites. -/
example (n : ℕ) (l : List ℕ) (hl : l.Perm (List.range n)) (x : ℕ) (hx : x ∈ l) : x < n := by
  rw [hl.mem_iff, List.mem_range] at hx
  exact hx

example (n : ℕ) (l : List ℕ) (hl : l.Perm (List.range n)) (x : ℕ) (f g : ℕ → ℤ)
    (P : ℤ → Prop) (h : P (if x < n then f x else g x)) :
    P ((fun a => if a ∈ l then f a else g a) x) := by
  simp only [hl.mem_iff, List.mem_range]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Iterated shift: `iter k f 0 = f k`, for every memory `f` (R1, R2, `rw [ih]`, R2)
The step runs `iter k` on the new memory `shift f`, so `ih` must be about every memory. -/
example (k : ℕ) (f : ℕ → ℤ) : iter k f 0 = f k := by
  induction k generalizing f with | zero => ?_ | succ k ih => ?_
  · rw [iter]
  rw [iter]
  rw [ih]
  rw [shift]

/-! ### W2. A sum over `range (n + n)` as one sum of pairs: R5 then R6 (the rewrite closes the goal) -/
example (n : ℕ) (f : ℕ → ℤ) :
    ∑ i ∈ Finset.range (n + n), f i = ∑ i ∈ Finset.range n, (f i + f (n + i)) := by
  rw [Finset.sum_range_add]
  rw [← Finset.sum_add_distrib]

/-! ### W3. A masked sum whose mask is always on: R7, R8, R9 -/
example (n : ℕ) (g : ℕ → ℤ) :
    ∑ i ∈ Finset.range n, (if i < n then g i else 0) = ∑ i ∈ Finset.range n, g i := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [if_pos hi]

/-! ### W4. A loop that writes only slots below `s` leaves every slot `a ≥ s` alone
`for (i : l) m[i] = 0;` with every `i < s`. R11 on a statement `∀ m`; the base (automatic); in the
step R14, R12, then `rw [ih …]` at the new memory, then R19 for `a ≠ t` and R17. -/
example (s : ℕ) : ∀ (l : List ℕ) (m : ℕ → ℤ), (∀ t ∈ l, t < s) → ∀ a, s ≤ a →
    l.foldl (fun m i => Function.update m i 0) m a = m a := by
  intro l
  induction l with | nil => ?_ | cons t l ih => ?_
  · simp
  intro m hlt a ha
  rw [List.forall_mem_cons] at hlt
  rw [List.foldl_cons, ih _ hlt.2 a ha]
  have hne : a ≠ t := by omega
  simp [hne]

/-! ### W5. One slot after one write, by cases on the written slot: R15; R16, R17; R17 -/
example (f : ℕ → ℤ) (i a : ℕ) (v : ℤ) :
    Function.update f i v a = if a = i then v else f a := by
  by_cases h : a = i
  · subst h
    simp
  · simp [h]

end M338Guide
