/- Guide for H138 (Bellman–Ford distance vectors converge in n − 1 rounds).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` (or `k`) in an entry is often only there to finish the example.
Part W: worked combinations on objects that are NOT the exercise's (a countdown, the sum of a list, prices).
Assumed: Lean basics.
-/
import Mathlib

namespace H138Guide

/-! # Part R · Reference entries -/

/-! ## One round after another -/

/-! ### R1. `induction k generalizing v` · goal → a goal for 0, and one for `k + 1` with `ih : ∀ v, …`
In a real proof write `induction k generalizing v with`, then `| zero => …` and `| succ k ih => …`. -/
example (Q : ℕ → ℕ → Prop) (h0 : ∀ v, Q 0 v) (hs : ∀ k v, Q k (v + 1) → Q (k + 1) v) (k v : ℕ) :
    Q k v := by
  induction k generalizing v
  · exact h0 v
  · rename_i k ih
    exact hs k v (ih (v + 1))

/-! ### R2. `simp only [f]` · goal: a recursive function takes one step
`fade k v` counts down from `v` for `k` steps and stops at 0. `rise` adds up the larger element of each
pair of neighbours in a list. -/
def fade : ℕ → ℕ → ℕ
  | 0 => fun v => v
  | k + 1 => fun v => if v = 0 then 0 else fade k (v - 1)

def rise : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: l => max a b + rise (b :: l)

example (k v : ℕ) (P : ℕ → Prop) (h : P (if v = 0 then 0 else fade k (v - 1))) :
    P (fade (k + 1) v) := by
  simp only [fade]
  exact h

example (a b : ℕ) (l : List ℕ) (P : ℕ → Prop) (h : P (max a b + rise (b :: l))) :
    P (rise (a :: b :: l)) := by
  simp only [rise]
  exact h

/-! ### R3. `split_ifs with h` · goal with an `if` → one goal per branch, with the condition as `h` -/
example {α : Type} (A : Prop) [Decidable A] (x y : α) (P : α → Prop) (hx : A → P x) (hy : ¬A → P y) :
    P (if A then x else y) := by
  split_ifs with h
  · exact hx h
  · exact hy h

/-! ### R4. `subst h` · context: `h : a = b` between variables disappears, and so does the variable `b` -/
example {α : Type} (a b : α) (P : α → α → Prop) (h : a = b) (g : P a a) : P a b := by
  subst h
  exact g

/-! ### R5. `cases l` · goal about a list → a goal for `[]` and one for `head :: tail`
In a real proof write `cases l with`, then `| nil => …` and `| cons a q => …`. -/
example {α : Type} (P : List α → Prop) (h0 : P []) (h1 : ∀ a q, P (a :: q)) (l : List α) : P l := by
  cases l
  · exact h0
  · exact h1 _ _

/-! ### R6. `simp at h`, `simpa using h` · facts about `head?`, `getLast?` and `length` of a concrete shape -/
example {α : Type} (a v : α) (l : List α) (P : α → Prop) (g : P v) (h : (a :: l).head? = some v) :
    P a := by
  have ha : a = v := by simpa using h
  rw [ha]
  exact g

example {α : Type} (a b v : α) (l : List α) (h : (a :: b :: l).getLast? = some v) :
    (b :: l).getLast? = some v := by
  simp at h
  simpa using h

example {α : Type} (v : α) (G : Prop) (h : ([] : List α).head? = some v) : G := by
  simp at h

/-! ### R7. `Finset.inf_le` · a minimum is at most the value at any member; `Finset.mem_univ i` is membership -/
example {n : ℕ} (f : Fin n → ℕ∞) (i : Fin n) : Finset.univ.inf f ≤ f i := by
  exact Finset.inf_le (Finset.mem_univ i)

/-! ### R8. `refine h.trans ?_` · goal `a ≤ c` → goal `b ≤ c`, where `h : a ≤ b` -/
example (a b c : ℕ∞) (h : a ≤ b) (g : b ≤ c) : a ≤ c := by
  refine h.trans ?_
  exact g

/-! ### R9. `gcongr` · goal: an inequality between two sums that share a summand → the parts that differ
It closes the new goal by itself when that goal is a hypothesis. -/
example (a b c : ℕ∞) (G : Prop) (g : G) (h : G → b ≤ c) : a + b ≤ a + c := by
  gcongr
  exact h g

example (a b c : ℕ∞) (h : b ≤ c) : a + b ≤ a + c := by
  gcongr

/-! ### R10. `Finset.exists_mem_eq_inf` · context: a member `u` at which the minimum is attained
The set must not be empty: `⟨v, Finset.mem_univ v⟩` proves this for `Finset.univ`. -/
example {n : ℕ} (f : Fin n → ℕ∞) (v : Fin n) (P : ℕ∞ → Prop) (h : ∀ u, P (f u)) :
    P (Finset.univ.inf f) := by
  obtain ⟨u, -, hu⟩ := Finset.exists_mem_eq_inf Finset.univ ⟨v, Finset.mem_univ v⟩ f
  rw [hu]
  exact h u

/-! ### R11. `WithTop.add_ne_top` · `a + b ≠ ⊤ ↔ a ≠ ⊤ ∧ b ≠ ⊤`; `.1` reads it left to right -/
example (a b : ℕ∞) (h : a + b ≠ ⊤) : b ≠ ⊤ := by
  have h' := WithTop.add_ne_top.1 h
  exact h'.2

/-! ### R12. `zero_le`, `le_rfl` · close `0 ≤ a` and `a ≤ a` in `ℕ∞` and `ℕ` -/
example (a : ℕ∞) : 0 ≤ a := by
  exact zero_le

example (a : ℕ∞) : a ≤ a := by
  exact le_rfl

/-! ### R13. `⟨w, ⟨h1, h2⟩, h3⟩` · closes `∃ x, (A x ∧ B x) ∧ C x`: the witness `w`, then one proof per part
`refine` with `?_` in the place of a proof leaves that part as a goal. For a concrete list, `rfl` proves facts
about `head?` and `getLast?`. -/
example {α : Type} (A B C : α → Prop) (w : α) (h1 : A w) (h2 : B w) (h3 : C w) :
    ∃ x, (A x ∧ B x) ∧ C x := by
  refine ⟨w, ⟨h1, h2⟩, ?_⟩
  exact h3

example {α : Type} (a b : α) : [a, b].head? = some a ∧ [a, b].getLast? = some b := by
  exact ⟨rfl, rfl⟩

/-! ### R14. `absurd ha hn` · closes any goal from `ha : A` and `hn : ¬A` -/
example (A G : Prop) (ha : A) (hn : ¬A) : G := by
  exact absurd ha hn

example (G : Prop) : (⊤ : ℕ∞) ≠ ⊤ → G := by
  exact fun h => absurd rfl h

/-! ## Lists, cut and joined -/

/-! ### R15. `induction l` · goal about a list → `[]`, and `head :: tail` with `ih` for the tail
In a real proof write `induction l with`, then `| nil => …` and `| cons a l ih => …`. -/
example {α : Type} (P : List α → Prop) (h0 : P []) (h1 : ∀ a l, P l → P (a :: l)) (l : List α) :
    P l := by
  induction l
  · exact h0
  · rename_i a l ih
    exact h1 a l ih

/-! ### R16. `List.cons_append` · `(a :: l) ++ m = a :: (l ++ m)`; right to left moves `a` inside -/
example {α : Type} (a : α) (l m : List α) (P : List α → Prop) (h : P (a :: (l ++ m))) :
    P (a :: l ++ m) := by
  rw [List.cons_append]
  exact h

example {α : Type} (a : α) (l m : List α) (P : List α → Prop) (h : P (a :: l ++ m)) :
    P (a :: (l ++ m)) := by
  rw [← List.cons_append]
  exact h

/-! ### R17. `add_assoc` · `a + b + c = a + (b + c)` -/
example (a b c : ℕ∞) (P : ℕ∞ → Prop) (h : P (a + (b + c))) : P (a + b + c) := by
  rw [add_assoc]
  exact h

/-! ## A repeated element -/

/-! ### R18. `List.nodup_iff_sublist` · no repetition ↔ no `a` for which `[a, a]` is a sublist -/
example {α : Type} (l : List α) (G : Prop) (g : (¬∀ a, ¬[a, a].Sublist l) → G) (h : ¬l.Nodup) : G := by
  rw [List.nodup_iff_sublist] at h
  exact g h

/-! ### R19. `push Not at h` · context: moves `¬` inside, so `¬∀ a, ¬Q a` becomes `∃ a, Q a` -/
example {α : Type} (Q : α → Prop) (G : Prop) (g : (∃ a, Q a) → G) (h : ¬∀ a, ¬Q a) : G := by
  push Not at h
  exact g h

/-! ### R20. `List.cons_sublist_iff` · `a :: l` is a sublist of `m` ↔ `m` splits: `a` in part 1, `l` in part 2
With `rfl` in the `obtain` pattern, `m` is replaced by `r₁ ++ r₂` everywhere. -/
example {α : Type} (a : α) (l m : List α) (P : List α → Prop)
    (g : ∀ r₁ r₂, a ∈ r₁ → l.Sublist r₂ → P (r₁ ++ r₂)) (h : (a :: l).Sublist m) : P m := by
  rw [List.cons_sublist_iff] at h
  obtain ⟨r₁, r₂, rfl, h1, h2⟩ := h
  exact g r₁ r₂ h1 h2

/-! ### R21. `List.singleton_sublist` · `[a]` is a sublist of `l` ↔ `a ∈ l` -/
example {α : Type} (a : α) (l : List α) (G : Prop) (g : a ∈ l → G) (h : [a].Sublist l) : G := by
  rw [List.singleton_sublist] at h
  exact g h

/-! ### R22. `List.append_of_mem` · context: a list with member `a` becomes `s ++ a :: t` -/
example {α : Type} (a : α) (l : List α) (P : List α → Prop) (g : ∀ s t, P (s ++ a :: t))
    (h : a ∈ l) : P l := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem h
  exact g s t

/-! ### R23. `List.append_assoc` · `(l ++ m) ++ k = l ++ (m ++ k)`; right to left groups to the left -/
example {α : Type} (l m k : List α) (P : List α → Prop) (h : P (l ++ m ++ k)) : P (l ++ (m ++ k)) := by
  rw [← List.append_assoc]
  exact h

example {α : Type} (l m k : List α) (P : List α → Prop) (G : Prop) (g : P (l ++ m ++ k) → G)
    (h : P (l ++ (m ++ k))) : G := by
  rw [← List.append_assoc] at h
  exact g h

/-! ### R24. `List.getLast?_append_cons` · the last element of `l ++ a :: m` is that of `a :: m` -/
example {α : Type} (a : α) (l m : List α) (P : Option α → Prop) (h : P (a :: m).getLast?) :
    P (l ++ a :: m).getLast? := by
  rw [List.getLast?_append_cons]
  exact h

example {α : Type} (a b : α) (l m : List α) (G : Prop) (g : (a :: m).getLast? = some b → G)
    (h : (l ++ a :: m).getLast? = some b) : G := by
  rw [List.getLast?_append_cons] at h
  exact g h

/-! ### R25. `List.length_append`, `List.length_cons` · goal: the length of a joined list → a sum -/
example {α : Type} (a : α) (l m : List α) (P : ℕ → Prop) (h : P (l.length + (m.length + 1))) :
    P (l ++ a :: m).length := by
  simp only [List.length_append, List.length_cons]
  exact h

/-! ### R26. `le_add_self` · closes `a ≤ b + a` in `ℕ∞` and `ℕ` -/
example (a b : ℕ∞) : a ≤ b + a := by
  exact le_add_self

/-! ## Making a list short -/

/-! ### R27. Strong induction on the length · context: `ih` for every shorter list, `hm : l.length = m`
After `with`, the only case is written `| _ m ih => …`. -/
example {α : Type} (P : List α → Prop) (step : ∀ l, (∀ q, q.length < l.length → P q) → P l)
    (l : List α) : P l := by
  induction hm : l.length using Nat.strong_induction_on generalizing l
  rename_i m ih
  rw [← hm] at ih
  exact step l (fun q hq => ih q.length hq q rfl)

/-! ### R28. `by_cases h : A` · goal → the same goal twice, once with `h : A` and once with `h : ¬A` -/
example (A G : Prop) (h1 : A → G) (h2 : ¬A → G) : G := by
  by_cases h : A
  · exact h1 h
  · exact h2 h

/-! ### R29. `h.length_le_card` (`List.Nodup.length_le_card`) · context: a list without repetition is at most
as long as the number of elements of its type (the pigeonhole principle) -/
example {n : ℕ} (l : List (Fin n)) (G : Prop) (g : l.length ≤ Fintype.card (Fin n) → G)
    (h : l.Nodup) : G := by
  have h' := h.length_le_card
  exact g h'

/-! ### R30. `Fintype.card_fin` · `Fintype.card (Fin n) = n` -/
example (n : ℕ) (P : ℕ → Prop) (h : P n) : P (Fintype.card (Fin n)) := by
  rw [Fintype.card_fin]
  exact h

/-! ## Two estimates are equal -/

/-! ### R31. `le_top` · closes `a ≤ ⊤` -/
example (a b : ℕ∞) (h : b = ⊤) : a ≤ b := by
  rw [h]
  exact le_top

/-! ### R32. `funext v` · goal `f = g` between functions → context gains `v`, goal `f v = g v` -/
example {α β : Type} (f g : α → β) (h : ∀ v, f v = g v) : f = g := by
  funext v
  exact h v

/-! ### R33. `apply le_antisymm` · goal `a = b` → goals `a ≤ b` and `b ≤ a` -/
example (a b : ℕ∞) (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  apply le_antisymm
  · exact h1
  · exact h2

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. R1, R2, R3: the step needs `ih` at `v - 1`, not at `v`; hence `generalizing v` -/
example (k v : ℕ) : fade k v ≤ v := by
  induction k generalizing v with
  | zero =>
    simp only [fade]
    exact le_rfl
  | succ k ih =>
    simp only [fade]
    split_ifs with hv
    · exact zero_le
    · have h1 := ih (v - 1)
      omega

/-! ### W2. R10, R11, R7: the cheapest of the totals `fee i + price i`. If it is finite, some price is -/
example {n : ℕ} (fee price : Fin n → ℕ∞) (v : Fin n)
    (h : (Finset.univ.inf fun i => fee i + price i) ≠ ⊤) : ∃ i, price i ≠ ⊤ := by
  obtain ⟨u, -, hu⟩ := Finset.exists_mem_eq_inf Finset.univ ⟨v, Finset.mem_univ v⟩
    (fun i => fee i + price i)
  rw [hu] at h
  exact ⟨u, (WithTop.add_ne_top.1 h).2⟩

/-! ### W3. R7, R8, R9: a bound on one price bounds the cheapest total -/
example {n : ℕ} (fee price : Fin n → ℕ∞) (i : Fin n) (b : ℕ∞) (h : price i ≤ b) :
    (Finset.univ.inf fun i => fee i + price i) ≤ fee i + b := by
  refine (Finset.inf_le (Finset.mem_univ i)).trans ?_
  gcongr

/-! ### W4. R18 to R22, R25: a list with a repeated element has at least two elements -/
example {α : Type} (l : List α) (h : ¬l.Nodup) : 2 ≤ l.length := by
  rw [List.nodup_iff_sublist] at h
  push Not at h
  obtain ⟨a, ha⟩ := h
  rw [List.cons_sublist_iff] at ha
  obtain ⟨r₁, r₂, rfl, h1, h2⟩ := ha
  rw [List.singleton_sublist] at h2
  obtain ⟨s, t, rfl⟩ := List.append_of_mem h1
  obtain ⟨s', t', rfl⟩ := List.append_of_mem h2
  simp only [List.length_append, List.length_cons]
  omega

/-! ### W5. R15, R16, R17: the sum of a joined list -/
example (l m : List ℕ) : (l ++ m).sum = l.sum + m.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.cons_append, List.sum_cons, List.sum_cons]
    rw [ih, add_assoc]

/-! ### W6. R27, R28: drop the first two elements again and again, until fewer than two are left -/
example {α : Type} (l : List α) : ∃ q, q.length < 2 ∧ q <:+ l := by
  induction hm : l.length using Nat.strong_induction_on generalizing l with
  | _ m ih =>
    by_cases h : l.length < 2
    · exact ⟨l, h, List.suffix_refl l⟩
    · obtain ⟨a, b, r, rfl⟩ : ∃ a b r, l = a :: b :: r := by
        match l, h with
        | a :: b :: r, _ => exact ⟨a, b, r, rfl⟩
        | [], h => simp at h
        | [a], h => simp at h
      have hlt : r.length < m := by
        rw [← hm]
        simp only [List.length_cons]
        omega
      obtain ⟨q, hq, hs⟩ := ih r.length hlt r rfl
      exact ⟨q, hq, hs.trans ⟨[a, b], rfl⟩⟩

end H138Guide
