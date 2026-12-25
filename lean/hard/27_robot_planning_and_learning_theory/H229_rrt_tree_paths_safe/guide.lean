/- Guide for H229 (Every path an RRT tree returns is collision-free).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` or `g` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (records with a key, a log of even
numbers, the path from the root of a binary heap).
Assumed: Lean basics.
-/
import Mathlib

namespace H229Guide

/-! # Part R · Reference entries -/

/-! ## Entries of a list that grows at the end -/

/-- A record with two number fields, used by R1. -/
structure Rec where
  key : ℕ
  tag : ℕ

/-- The key of entry `i` of a list of records (0 if there is no entry `i`). -/
def keyOf (l : List Rec) (i : ℕ) : ℕ := (l.getD i ⟨0, 0⟩).key

/-! ### R1. `unfold d` · goal: the name `d` → its body -/
example (l : List Rec) (i : ℕ) (P : ℕ → Prop) (h : P (l.getD i ⟨0, 0⟩).key) : P (keyOf l i) := by
  unfold keyOf
  exact h

/-! ### R2. `List.getD_append` · goal: an old entry of `l ++ l'` → the same entry of `l`
The four `_` are `l`, `l'`, the default `d` and the index `n`; Lean finds them. -/
example {α : Type} (l l' : List α) (d : α) (n : ℕ) (hn : n < l.length) (P : α → Prop)
    (h : P (l.getD n d)) : P ((l ++ l').getD n d) := by
  rw [List.getD_append _ _ _ _ hn]
  exact h

/-! ### R10. `List.getD_append_right`, `Nat.sub_self` · goal: the entry just past `l` → entry 0 of `l'`
`le_rfl` proves the lemma's hypothesis `l.length ≤ l.length`. -/
example {α : Type} (l l' : List α) (d : α) (P : α → Prop) (h : P (l'.getD 0 d)) :
    P ((l ++ l').getD l.length d) := by
  rw [List.getD_append_right _ _ _ _ le_rfl]
  rw [Nat.sub_self]
  exact h

/-! ## Induction on a run of steps -/

/-! ### R3. `induction h with` on `Relation.ReflTransGen` · goal → the start, and one more step
`=> ?_` leaves that case as a goal for below; the exercise can also write the proof after `=>`. -/
example {α : Type} (r : α → α → Prop) (a b : α) (P : α → Prop) (h : Relation.ReflTransGen r a b)
    (h0 : P a) (h1 : ∀ x y, r x y → P x → P y) : P b := by
  induction h with
  | refl => ?_
  | @tail x y _ hstep ih => ?_
  · exact h0
  · exact h1 x y hstep ih

/-- One step of a log of even numbers: append any even number. Used by R4 and W1. -/
inductive Grow : List ℕ → List ℕ → Prop
  | push (l : List ℕ) (a : ℕ) (ha : a % 2 = 0) : Grow l (l ++ [a])

/-! ### R4. `cases hs with` on a step · context: the constructor's fields; goal: `l'` → its new form -/
example (P : List ℕ → Prop) (l l' : List ℕ) (hs : Grow l l') (h : ∀ a, a % 2 = 0 → P (l ++ [a])) :
    P l' := by
  cases hs with
  | push a ha => ?_
  exact h a ha

/-! ### R5. `rw [List.length_append, List.length_singleton] at h` · context: the length in `h` -/
example {α : Type} (l : List α) (a : α) (j : ℕ) (G : Prop) (g : j < l.length + 1 → G)
    (h : j < (l ++ [a]).length) : G := by
  rw [List.length_append] at h
  rw [List.length_singleton] at h
  exact g h

/-! ### R6. `omega` · closes a goal that follows from linear facts about ℕ in the context -/
example (j : ℕ) (P : Prop) (h0 : 0 < j) (h : j < 1) : P := by
  omega

example (m j : ℕ) (h : m < j) : 0 < j := by
  omega

/-! ### R7. `obtain ⟨h1, h2⟩ := h` · context: a conjunction → its parts -/
example (A B G : Prop) (g : A → B → G) (h : A ∧ B) : G := by
  obtain ⟨h1, h2⟩ := h
  exact g h1 h2

/-! ### R8. `rw [(h k hk).1]` · goal: rewrite with the first half of a pair of equations -/
example (f f' u u' : ℕ → ℕ) (n : ℕ) (h : ∀ k, k < n → f' k = f k ∧ u' k = u k) (k : ℕ) (hk : k < n)
    (P : ℕ → ℕ → Prop) (hP : P (f k) (u k)) : P (f' k) (u' k) := by
  rw [(h k hk).1]
  rw [(h k hk).2]
  exact hP

/-! ### R9. `have hcase : j < n ∨ j = n`, `rcases` · goal → an old index and the new index -/
example (P : ℕ → Prop) (n j : ℕ) (hj : j < n + 1) (hold : ∀ i, i < n → P i) (hnew : P n) : P j := by
  have hcase : j < n ∨ j = n := by omega
  rcases hcase with hlt | rfl
  · exact hold j hlt
  · exact hnew

/-! ## A recursion that jumps -/

/-! ### R11. `induction j using Nat.strong_induction_on with` · context: `ih` for every `m < j`
A hypothesis about `j` (here `hj`) goes into `ih` by itself. -/
example (P : ℕ → Prop) (n j : ℕ) (hj : j < n)
    (h : ∀ j, (∀ m < j, m < n → P m) → j < n → P j) : P j := by
  induction j using Nat.strong_induction_on with
  | _ j ih => ?_
  exact h j ih hj

/-- The path from the root 0 to node `n` in a binary heap where the parent of `n` is `n / 2`.
Used by R12 and W2. -/
def heapPath (n : ℕ) : List ℕ :=
  if n / 2 < n then heapPath (n / 2) ++ [n] else [n]
termination_by n

/-! ### R12. `rw [f]`, for `f` recursive · goal: one call of `f` → its body
The call inside the body stays folded. -/
example (n : ℕ) (P : List ℕ → Prop)
    (h : P (if n / 2 < n then heapPath (n / 2) ++ [n] else [n])) : P (heapPath n) := by
  rw [heapPath]
  exact h

/-! ### R13. `split_ifs with hp` · goal → one goal per branch; context gains `hp`
All `if`s with the same condition are split together. -/
example {α : Type} (c : Prop) [Decidable c] (x y : α) (P : α → Prop) (hx : c → P x)
    (hy : ¬c → P y) : P (if c then x else y) := by
  split_ifs with hp
  · exact hx hp
  · exact hy hp

/-! ### R14. `List.head?_append` · goal: the head of an append → the first head that exists -/
example {α : Type} (l l' : List α) (P : Option α → Prop) (h : P (l.head?.or l'.head?)) :
    P (l ++ l').head? := by
  rw [List.head?_append]
  exact h

/-! ### R15. `List.getLast?_append` · goal: the last entry of an append; `l'` is asked first -/
example {α : Type} (l l' : List α) (P : Option α → Prop) (h : P (l'.getLast?.or l.getLast?)) :
    P (l ++ l').getLast? := by
  rw [List.getLast?_append]
  exact h

/-! ### R16. `by_contra hne` · context gains the negated goal; goal → `False` -/
example (j : ℕ) (Q : Prop) (hq : ¬Q) (h : 0 < j → Q) : j = 0 := by
  by_contra hne
  exact hq (h (Nat.pos_of_ne_zero hne))

/-! ### R17. `subst h` · a variable is replaced everywhere; `h` is used up -/
example (P : ℕ → Prop) (j : ℕ) (h : j = 0) (h0 : P 0) : P j := by
  subst h
  exact h0

/-! ## Chains -/

/-! ### R18. `List.isChain_append` · goal: a chain on `l ++ l'` → two chains and the joint -/
example {α : Type} (R : α → α → Prop) (l l' : List α) (h1 : List.IsChain R l)
    (h2 : List.IsChain R l') (h3 : ∀ x ∈ l.getLast?, ∀ y ∈ l'.head?, R x y) :
    List.IsChain R (l ++ l') := by
  rw [List.isChain_append]
  exact ⟨h1, h2, h3⟩

/-! ### R19. `List.isChain_singleton` · closes: a one-entry list is a chain for every `R` -/
example {α : Type} (R : α → α → Prop) (a : α) : List.IsChain R [a] := by
  exact List.isChain_singleton a

/-! ### R20. `rw [e] at hx` with `e : l.getLast? = some a` · context: which last entry `hx` is about -/
example {α : Type} (l : List α) (a x : α) (G : Prop) (e : l.getLast? = some a)
    (g : x ∈ some a → G) (hx : x ∈ l.getLast?) : G := by
  rw [e] at hx
  exact g hx

/-! ### R21. `List.head?_cons` · context: `[a].head?` → `some a` -/
example {α : Type} (a y : α) (G : Prop) (g : y ∈ some a → G) (hy : y ∈ [a].head?) : G := by
  rw [List.head?_cons] at hy
  exact g hy

/-! ### R22. `Option.mem_some_iff` · context: `x ∈ some a` → `a = x` -/
example {α : Type} (a x : α) (G : Prop) (g : a = x → G) (hx : x ∈ some a) : G := by
  rw [Option.mem_some_iff] at hx
  exact g hx

/-! ### R23. `List.IsChain.imp` · closes: a chain for `R` is a chain for any weaker `S` -/
example {α : Type} (R S : α → α → Prop) (hRS : ∀ a b, R a b → S a b) (l : List α)
    (h : List.IsChain R l) : List.IsChain S l := by
  exact h.imp hRS

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. An invariant of a growing log: R3, R4, R5, R9, with R2 for old entries and R10 for the new -/
example (l : List ℕ) (h : Relation.ReflTransGen Grow [0] l) :
    ∀ j, j < l.length → l.getD j 0 % 2 = 0 := by
  induction h with
  | refl =>
    intro j hj
    rw [List.length_singleton] at hj
    have h0 : j = 0 := by omega
    subst h0
    rfl
  | @tail l l' _ hstep ih =>
    cases hstep with
    | push a ha =>
      intro j hj
      rw [List.length_append, List.length_singleton] at hj
      have hcase : j < l.length ∨ j = l.length := by omega
      rcases hcase with hlt | rfl
      · rw [List.getD_append _ _ _ _ hlt]
        exact ih j hlt
      · rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
        exact ha

/-! ### W2. A property of a jumping recursion: R11, R12, R13, then `ih` at the jump's target -/
example (n : ℕ) : ∀ x ∈ heapPath n, x ≤ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [heapPath]
    split_ifs with hp
    · intro x hx
      rw [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · have h1 := ih (n / 2) hp x hx
        omega
      · exact le_rfl
    · intro x hx
      rw [List.mem_singleton] at hx
      rw [hx]

/-! ### W3. Gluing one entry onto a chain: R18, R19, then the joint by R20, R21, R22, R17 -/
example (l : List ℕ) (hl : List.IsChain (· < ·) l) (hlast : l.getLast? = some 3) :
    List.IsChain (· < ·) (l ++ [7]) := by
  rw [List.isChain_append]
  refine ⟨hl, List.isChain_singleton 7, ?_⟩
  intro x hx y hy
  rw [hlast] at hx
  rw [List.head?_cons] at hy
  rw [Option.mem_some_iff] at hx hy
  subst hx hy
  norm_num

/-! ### R24. `rw [List.mem_append, List.mem_singleton] at h` · context: membership in `l ++ [a]` → an `∨` -/
example {α : Type} (l : List α) (a x : α) (G : Prop) (h : x ∈ l ++ [a])
    (k : x ∈ l ∨ x = a → G) : G := by
  rw [List.mem_append] at h
  rw [List.mem_singleton] at h
  exact k h

/-- A mix of two numbers: `a` at `t = 0`, `b` at `t = 1`. -/
noncomputable def mix (a b t : ℝ) : ℝ := (1 - t) * a + t * b

/-! ### R25. `have h1 := h 1 ⟨zero_le_one, le_rfl⟩` · context: a fact for all `t ∈ [0, 1]`, used at `t = 1`
Membership in `Set.Icc 0 1` is the pair `0 ≤ t ∧ t ≤ 1`, so its proof is a pair of proofs. -/
example (P : ℝ → Prop) (a b : ℝ) (G : Prop) (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, P (mix a b t))
    (k : P (mix a b 1) → G) : G := by
  have h1 := h 1 ⟨zero_le_one, le_rfl⟩
  exact k h1

/-! ### R26. `simp [f] at h` · context: unfold `f` in `h` and compute, here `(1 - 1) * a + 1 * b` → `b` -/
example (P : ℝ → Prop) (a b : ℝ) (G : Prop) (h : P (mix a b 1)) (k : P b → G) : G := by
  simp [mix] at h
  exact k h

end H229Guide
