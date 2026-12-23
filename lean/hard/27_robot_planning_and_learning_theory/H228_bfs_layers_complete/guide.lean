/- Guide for H228 (BFS layers decide reachability in a finite configuration space).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P (…)` stands for "the rest of your goal": the step changes only the part shown inside it. A
hypothesis `h` that closes an example is only there to show what the goal became. `G` is a goal that
the step leaves alone, and `g` closes it from the new facts.
Part W: worked combinations on objects that are NOT the exercise's (powers of two, steps of 2 in ℕ).
Assumed: Lean basics.
-/
import Mathlib

namespace H228Guide

/-! # Part R · Reference entries -/

/-! ## Induction on numbers, and one step of a recursive definition -/

/-! ### R1. `induction k with` · goal `Q k` → one goal for `0`, one for `k + 1` with `ih`
The entry writes `=> ?_` so that both cases show up as goals. In the exercise you may put the tactics right
after each `=>` instead. -/
example (Q : ℕ → Prop) (h0 : Q 0) (hs : ∀ m, Q m → Q (m + 1)) (k : ℕ) : Q k := by
  induction k with | zero => ?_ | succ k ih => ?_
  · exact h0
  · exact hs k ih

/-! ### R2. `induction h with` for `h : k ≤ j` · goal `Q j` → `Q k`, and from `Q m` to `Q (m + 1)`
The induction starts at `k`, not at 0. Its cases are called `refl` and `step`. -/
example (Q : ℕ → Prop) (k j : ℕ) (h0 : Q k) (hs : ∀ m, Q m → Q (m + 1)) (h : k ≤ j) : Q j := by
  induction h with | refl => ?_ | @step m _ ih => ?_
  · exact h0
  · exact hs m ih

/-- A recursion on finite sets for the examples: powers of two, `{1}`, `{1, 2}`, `{1, 2, 4}`, … -/
def twos : ℕ → Finset ℕ
  | 0 => {1}
  | n + 1 => twos n ∪ (twos n).biUnion (fun x => {2 * x})

/-! ### R3. `rw [f]` for a recursive `f` · goal: one step of the recursion is unfolded
With `at h` it does the same in a hypothesis. -/
example (P : Finset ℕ → Prop) (n : ℕ) (h : P (twos n ∪ (twos n).biUnion (fun x => {2 * x}))) :
    P (twos (n + 1)) := by
  rw [twos]
  exact h

/-! ## Subsets -/

/-! ### R4. `hAB.trans` · goal `A ⊆ C` → `B ⊆ C`. `Finset.Subset.refl A` proves `A ⊆ A` -/
example {α : Type} (A B C : Finset α) (hAB : A ⊆ B) (h : B ⊆ C) : A ⊆ C := by
  refine hAB.trans ?_
  exact h

/-! ### R5. `Finset.subset_union_left` · closes `A ⊆ A ∪ B` -/
example {α : Type} [DecidableEq α] (A B : Finset α) : A ⊆ A ∪ B := by
  exact Finset.subset_union_left

/-! ## Reading a membership -/

/-! ### R6. `Finset.mem_singleton`, then `subst` · context: `x ∈ {a}` → `x = a` → `a` is replaced by `x`
For a goal `a ∈ {a}`, use `Finset.mem_singleton_self a`. -/
example {α : Type} (Q : α → Prop) (a x : α) (g : Q x) (h : x ∈ ({a} : Finset α)) : Q a := by
  rw [Finset.mem_singleton] at h
  subst h
  exact g

example {α : Type} (a : α) : a ∈ ({a} : Finset α) := by
  exact Finset.mem_singleton_self a

/-! ### R7. `Finset.mem_union` · context: `x ∈ A ∪ B` → `x ∈ A ∨ x ∈ B` -/
example {α : Type} [DecidableEq α] (A B : Finset α) (x : α) (G : Prop) (g : x ∈ A ∨ x ∈ B → G)
    (h : x ∈ A ∪ B) : G := by
  rw [Finset.mem_union] at h
  exact g h

/-! ### R8. `Finset.mem_biUnion` · `y ∈ A.biUnion f` → `∃ a ∈ A, y ∈ f a`, in a hypothesis or in the goal -/
example {α β : Type} [DecidableEq β] (A : Finset α) (f : α → Finset β) (y : β) (G : Prop)
    (g : (∃ a ∈ A, y ∈ f a) → G) (h : y ∈ A.biUnion f) : G := by
  rw [Finset.mem_biUnion] at h
  exact g h

example {α β : Type} [DecidableEq β] (A : Finset α) (f : α → Finset β) (y : β)
    (h : ∃ a ∈ A, y ∈ f a) : y ∈ A.biUnion f := by
  rw [Finset.mem_biUnion]
  exact h

/-! ### R9. `rcases h with h | ⟨x, hx, hy⟩` · one goal → one goal per case, with the witness named -/
example {α : Type} (A : Finset α) (Q : α → Prop) (T G : Prop) (g1 : T → G) (g2 : ∀ x ∈ A, Q x → G)
    (h : T ∨ ∃ a ∈ A, Q a) : G := by
  rcases h with h | ⟨x, hx, hy⟩
  · exact g1 h
  · exact g2 x hx hy

/-! ## Building a path -/

/-! ### R10. `Relation.ReflTransGen.refl` · closes "zero steps of `r` lead from `a` to `a`" -/
example {α : Type} (r : α → α → Prop) (a : α) : Relation.ReflTransGen r a a := by
  exact Relation.ReflTransGen.refl

/-! ### R11. `Relation.ReflTransGen.tail hab ?_` · goal: a path to `c` → the last step from `b` to `c` -/
example {α : Type} (r : α → α → Prop) (a b c : α) (hab : Relation.ReflTransGen r a b) (h : r b c) :
    Relation.ReflTransGen r a c := by
  refine Relation.ReflTransGen.tail hab ?_
  exact h

/-! ## Cases -/

/-! ### R12. `left`, `right` · goal `A ∨ B` → the side you choose -/
example (A B : Prop) (h : A) : A ∨ B := by
  left
  exact h

example (A B : Prop) (h : B) : A ∨ B := by
  right
  exact h

/-! ### R13. `Finset.card_singleton` · goal: `({a} : Finset α).card` → `1` -/
example {α : Type} (P : ℕ → Prop) (a : α) (h : P 1) : P ({a} : Finset α).card := by
  rw [Finset.card_singleton]
  exact h

/-! ### R14. `by_cases h : T` · one goal → one with `h : T`, one with `h : ¬T` -/
example (T G : Prop) (g1 : T → G) (g2 : ¬ T → G) : G := by
  by_cases h : T
  · exact g1 h
  · exact g2 h

/-! ### R15. `h.resolve_left hA` · context: from `A ∨ B` and `¬A`, a proof of `B` -/
example (A B G : Prop) (g : B → G) (h : A ∨ B) (hA : ¬ A) : G := by
  have hB : B := h.resolve_left hA
  exact g hB

/-! ### R16. `rw [← f]` for a recursive `f` · goal: folds one step of the recursion back into its name
Lean prints the new argument as `n.succ`, which is `n + 1`. -/
example (P : Finset ℕ → Prop) (n : ℕ) (h : P (twos (n + 1))) :
    P (twos n ∪ (twos n).biUnion (fun x => {2 * x})) := by
  rw [← twos]
  exact h

/-! ## Counting -/

/-! ### R17. `hAB.ssubset_of_ne hne` · context: `A ⊆ B` and `A ≠ B` give the strict `A ⊂ B`
If you have `hne : ¬B = A`, write `Ne.symm hne`. The exercise gets `hAB` from milestone 1, which needs a proof of
`k ≤ k + 1`: that is `Nat.le_succ k`. -/
example {α : Type} (A B : Finset α) (G : Prop) (g : A ⊂ B → G) (hAB : A ⊆ B) (hne : A ≠ B) : G := by
  have hss : A ⊂ B := hAB.ssubset_of_ne hne
  exact g hss

example (k : ℕ) : k ≤ k + 1 := by
  exact Nat.le_succ k

/-! ### R18. `Finset.card_lt_card` · context: a strict subset has fewer elements -/
example {α : Type} (A B : Finset α) (G : Prop) (g : A.card < B.card → G) (hss : A ⊂ B) : G := by
  have hcard : A.card < B.card := Finset.card_lt_card hss
  exact g hcard

/-! ### R19. `Finset.card_le_univ` · context: a finite set has at most as many elements as its type -/
example {α : Type} [Fintype α] (A : Finset α) (G : Prop) (g : A.card ≤ Fintype.card α → G) : G := by
  have hle := Finset.card_le_univ A
  exact g hle

/-! ### R20. `omega` · closes linear goals over ℕ and ℤ; also closes ANY goal if the facts contradict
It treats `A.card` as an unknown number. -/
example {α : Type} (A B : Finset α) (k : ℕ) (h1 : k < A.card) (h2 : A.card < B.card) :
    k + 1 < B.card := by
  omega

example {α : Type} (A B : Finset α) (n : ℕ) (h1 : n < A.card) (h2 : A.card ≤ n) : A = B := by
  omega

/-! ## Paths and layers -/

/-! ### R21. `constructor` · goal `A ↔ B` → `A → B` and `B → A` -/
example (A B : Prop) (h1 : A → B) (h2 : B → A) : A ↔ B := by
  constructor
  · exact h1
  · exact h2

/-! ### R22. `induction h with` for a path `h` · goal `Q b` → `Q a` (no steps), and from `Q x` to `Q y`
`@tail x y _ hxy ih` names the last two points, the last step and the induction hypothesis. The `_` is
the path to `x`. -/
example {α : Type} (r : α → α → Prop) (Q : α → Prop) (a b : α) (h0 : Q a)
    (hs : ∀ x y, r x y → Q x → Q y) (h : Relation.ReflTransGen r a b) : Q b := by
  induction h with | refl => ?_ | @tail x y _ hxy ih => ?_
  · exact h0
  · exact hs x y hxy ih

/-! ### R23. `apply hAB` for `hAB : A ⊆ B` · goal `x ∈ B` → `x ∈ A`
The exercise gets `hAB` from milestone 1, which needs a proof of `0 ≤ n`: that is `Nat.zero_le n`, or
`Nat.zero_le _` when Lean can find `n`. -/
example {α : Type} (A B : Finset α) (x : α) (hAB : A ⊆ B) (h : x ∈ A) : x ∈ B := by
  apply hAB
  exact h

example (n : ℕ) : 0 ≤ n := by
  exact Nat.zero_le n

/-! ### R24. `Finset.mem_union_right` · goal `x ∈ A ∪ B` → `x ∈ B` -/
example {α : Type} [DecidableEq α] (A B : Finset α) (x : α) (h : x ∈ B) : x ∈ A ∪ B := by
  apply Finset.mem_union_right
  exact h

/-! ### R25. `refine ⟨x, ?_, ?_⟩` · goal `∃ a ∈ A, Q a` → `x ∈ A` and `Q x` -/
example {α : Type} (A : Finset α) (Q : α → Prop) (x : α) (hx : x ∈ A) (h : Q x) : ∃ a ∈ A, Q a := by
  refine ⟨x, ?_, ?_⟩
  · exact hx
  · exact h

/-! ### R26. `rw [e]` for `e : A ↔ B`, then `decide` · goal: `A` → `B`; `decide` then evaluates `B`
`rw` accepts `↔` like `=`, also under `¬`. -/
example (A B : Prop) (e : A ↔ B) (h : ¬ B) : ¬ A := by
  rw [e]
  exact h

example : 8 ∈ twos 3 := by
  decide

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A fact about every member of every set of a recursion: R1, R3, R6–R9 -/
example (n : ℕ) : ∀ y ∈ twos n, 0 < y := by
  induction n with
  | zero =>
    intro y hy
    rw [twos, Finset.mem_singleton] at hy
    omega
  | succ n ih =>
    intro y hy
    rw [twos, Finset.mem_union, Finset.mem_biUnion] at hy
    rcases hy with hy | ⟨x, hx, hxy⟩
    · exact ih y hy
    · rw [Finset.mem_singleton] at hxy
      have hpos := ih x hx
      omega

/-! ### W2. A set that really grew has room for one more: R17, R18, R20 -/
example {α : Type} (A B : Finset α) (k : ℕ) (hAB : A ⊆ B) (hne : ¬ B = A) (hk : k < A.card) :
    k + 1 < B.card := by
  have hss : A ⊂ B := hAB.ssubset_of_ne (Ne.symm hne)
  have hcard := Finset.card_lt_card hss
  omega

/-! ### W3. Induction on a path: steps of 2 from 4 reach only even numbers: R22 -/
example (n : ℕ) (h : Relation.ReflTransGen (fun x y => y = x + 2) 4 n) : n % 2 = 0 := by
  induction h with
  | refl => rfl
  | @tail x y _ hxy ih => omega

/-! ### W4. An infinite question answered by a finite test: R26 -/
theorem double_iff (n : ℕ) : (∃ k, n = 2 * k) ↔ n % 2 = 0 := by
  constructor
  · intro h
    omega
  · intro h
    exact ⟨n / 2, by omega⟩

example : ¬ ∃ k, 7 = 2 * k := by
  rw [double_iff]
  decide

end H228Guide
