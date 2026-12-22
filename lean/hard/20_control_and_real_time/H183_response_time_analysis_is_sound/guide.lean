/- Guide for H183 (Response-time analysis is sound for fixed-priority scheduling).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`G` stands for "the rest of your goal": the step changes only the part shown inside `G (…)`. A
hypothesis `h` that closes the example shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (multiples of 3, a coffee card, a shared bill).
Assumed: Lean basics.
-/
import Mathlib

namespace H183Guide

/-! # Part R · Reference entries -/

/-! ## Counting one more slot -/

/-! ### R1. `unfold D` · goal: the defined name `D` with its arguments → its body
`unfold D at h` does the same in a hypothesis `h`. `threesBelow n` counts the multiples of 3 below `n`. -/
def threesBelow (n : ℕ) : ℕ := ((Finset.range n).filter (fun s => s % 3 = 0)).card
example (n : ℕ) (G : ℕ → Prop) (h : G ((Finset.range n).filter (fun s => s % 3 = 0)).card) :
    G (threesBelow n) := by
  unfold threesBelow
  exact h

/-! ### R2. `rw [Finset.range_add_one]` · goal: `{0, …, n}` → `n` inserted into `{0, …, n - 1}` -/
example (n : ℕ) (G : Finset ℕ → Prop) (h : G (insert n (Finset.range n))) : G (Finset.range (n + 1)) := by
  rw [Finset.range_add_one]
  exact h

/-! ### R3. `rw [Finset.filter_insert]` · goal: filter of `insert a s` → an `if` on whether `a` passes the filter -/
example (a : ℕ) (s : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] (G : Finset ℕ → Prop)
    (h : G (if p a then insert a (s.filter p) else s.filter p)) : G ((insert a s).filter p) := by
  rw [Finset.filter_insert]
  exact h

/-! ### R4. `split_ifs with h` · goal list: one goal with `h : A`, one with `h : ¬A`; every `if A` is decided -/
example (A : Prop) [Decidable A] (x y : ℕ) (G : ℕ → Prop) (h1 : A → G x) (h2 : ¬A → G y) :
    G (if A then x else y) := by
  split_ifs with h
  · exact h1 h
  · exact h2 h

/-! ### R5. `rw [Finset.card_insert_of_notMem]` · goal: size of `insert a s` → size of `s` plus 1; new goal `a ∉ s` -/
example (a : ℕ) (s : Finset ℕ) (G : ℕ → Prop) (ha : a ∉ s) (h : G (s.card + 1)) : G (insert a s).card := by
  rw [Finset.card_insert_of_notMem]
  · exact h
  · exact ha

/-! ### R6. `simp` · closes small facts: membership in `range`, `filter`, `insert`, `univ`; `1 ≤ … + 1` -/
example (n : ℕ) (p : ℕ → Prop) [DecidablePred p] : n ∉ (Finset.range n).filter p := by
  simp

example (n : ℕ) (a b : Fin n) (h : a < b) : a ∈ insert b (Finset.univ.filter (· < b)) := by
  simp [h]

example (x y : ℕ) : 1 ≤ x / y + 1 := by
  simp

/-! ## Released work -/

/-! ### R7. `induction t with` · goal → one goal for `0`, one for `t + 1` with `ih` for `t`
Written with `?_`, both cases show up as goals; in a proof you put the tactics after each `=>`. -/
example (Q : ℕ → Prop) (h0 : Q 0) (hs : ∀ t, Q t → Q (t + 1)) (t : ℕ) : Q t := by
  induction t with | zero => ?_ | succ t ih => ?_
  · exact h0
  · exact hs t ih

/-! If a hypothesis `h` speaks about `t`, `ih` becomes conditional: it asks for `h` at `t`, while the context has
`h` at `t + 1`. Meet the condition with a function that takes `s` and `hs : s < t`. -/
example (Q p : ℕ → Prop) (h0 : Q 0) (hs : ∀ t, Q t → p t → Q (t + 1)) (t : ℕ) (h : ∀ s < t, p s) : Q t := by
  induction t with | zero => ?_ | succ t ih => ?_
  · exact h0
  have h1 := ih (fun s hs => h s (by omega))
  exact hs t h1 (h t (by omega))

/-! ### R8. `rw [show a = b by omega]` · goal: replaces `a` by `b`, with the reason given on the spot -/
example (x y : ℕ) (hy : 0 < y) (G : ℕ → Prop) (h : G ((x + y) / y)) : G ((x + 2 + y - 2) / y) := by
  rw [show x + 2 + y - 2 = x + y by omega]
  exact h

/-! ### R9. `rw [Nat.add_div_right x hy]` · goal: `(x + y) / y` → `x / y + 1`, where `hy : 0 < y` -/
example (x y : ℕ) (hy : 0 < y) (G : ℕ → Prop) (h : G (x / y + 1)) : G ((x + y) / y) := by
  rw [Nat.add_div_right x hy]
  exact h

/-! ### R10. Use a policy `hF` as a function · context gains what it says about one slot
`hF t` is the `∧` for slot `t`; `.1` takes its left half, and `a h` fills in the task and the hypothesis. -/
example {α : Type} (f : ℕ → Option α) (Q S : α → ℕ → Prop) (A : Prop)
    (hF : ∀ s, (∀ i, f s = some i → Q i s ∧ S i s) ∧ (f s = none → ∀ i, ¬Q i s))
    (t : ℕ) (a : α) (h : f t = some a) (g : Q a t → A) : A := by
  have h1 := ((hF t).1 a h).1
  exact g h1

/-! ### R11. `gcongr` · goal: peels off everything the two sides share
What is left is the part that differs. If the context has it, `gcongr` uses it and closes the goal. -/
example (a b c d : ℕ) (A : Prop) (hA : A) (h : A → a ≤ b) : a / d * c ≤ b / d * c := by
  gcongr
  exact h hA

example (a b : ℕ) (p : ℕ → Prop) [DecidablePred p] (h : a ≤ b) :
    ((Finset.range a).filter p).card ≤ ((Finset.range b).filter p).card := by
  gcongr

/-! ## Who runs in a slot -/

/-! ### R12. `cases hc : f s with` · goal list: one goal for `none`, one for `some i`; `hc` keeps the equation -/
example {α : Type} (f : ℕ → Option α) (s : ℕ) (G : Option α → Prop) (h0 : f s = none → G none)
    (h1 : ∀ i, f s = some i → G (some i)) : G (f s) := by
  cases hc : f s with | none => ?_ | some i => ?_
  · exact h0 hc
  · exact h1 i hc

/-! ### R13. `exact absurd h hn` · closes any goal from `h : A` and `hn : ¬A` -/
example (A B : Prop) (h : A) (hn : ¬A) : B := by
  exact absurd h hn

/-! ### R14. `by_contra h`, then `rw [not_le] at h` · goal → `False`; context gains the reversed inequality -/
example (a b : ℕ) (g : b < a → False) : a ≤ b := by
  by_contra h
  rw [not_le] at h
  exact g h

/-! ### R15. `refine ⟨i, ?_, h⟩` · goal `∃ i ∈ S, Q i` → `i ∈ S`
`∃ i ∈ S, Q i` is a triple: the element, a proof of `i ∈ S`, a proof of `Q i`. The same holds for `∃ i ≤ k, Q i`.
`obtain ⟨i, hi, h⟩ := hex` takes such a triple apart. -/
example {α : Type} (S : Finset α) (Q : α → Prop) (hex : ∃ i ∈ S, Q i) : ∃ i ∈ S, Q i := by
  obtain ⟨i, hi, h⟩ := hex
  refine ⟨i, ?_, h⟩
  exact hi

/-! After R12 the property is an equation between two `some`s, and `rfl` proves it for the right element. -/
example {α : Type} (S : Finset α) (a : α) (ha : a ∈ S) : ∃ i ∈ S, some a = some i := by
  refine ⟨a, ?_, rfl⟩
  exact ha

/-! ## Sums over a set of tasks -/

/-! ### R16. `simp only [Finset.sum_add_distrib]` · goal: the sum of `u i + v i` → two sums -/
example {α : Type} (S : Finset α) (u v : α → ℕ) (G : ℕ → Prop) (h : G (∑ i ∈ S, u i + ∑ i ∈ S, v i)) :
    G (∑ i ∈ S, (u i + v i)) := by
  simp only [Finset.sum_add_distrib]
  exact h

/-! ### R17. `simp only [Option.some.injEq]` · goal: `some a = some b` → `a = b` -/
example {α : Type} (a b : α) (G : Prop → Prop) (h : G (a = b)) : G (some a = some b) := by
  simp only [Option.some.injEq]
  exact h

/-! ### R18. `rw [Finset.sum_ite_eq]` · goal: a sum with one nonzero term → one `if`
The term for `i` counts only when `a = i`, so all that matters is whether `a` is in `S`. -/
example {α : Type} [DecidableEq α] (S : Finset α) (a : α) (G : ℕ → Prop) (h : G (if a ∈ S then 1 else 0)) :
    G (∑ i ∈ S, if a = i then 1 else 0) := by
  rw [Finset.sum_ite_eq]
  exact h

/-! ### R19. `rw [if_pos h]` · goal: `if A then x else y` → `x`, where `h : A` -/
example (A : Prop) [Decidable A] (x y : ℕ) (h : A) (G : ℕ → Prop) (hx : G x) : G (if A then x else y) := by
  rw [if_pos h]
  exact hx

/-! ### R20. `rcases h.eq_or_lt with h | h` · goal list: `h : a ≤ b` → one goal with `a = b`, one with `a < b` -/
example (n : ℕ) (a b : Fin n) (A : Prop) (h : a ≤ b) (h1 : a = b → A) (h2 : a < b → A) : A := by
  rcases h.eq_or_lt with h | h
  · exact h1 h
  · exact h2 h

/-! ### R21. `rw [Finset.sum_insert ha]` · goal: a sum over `insert a s` → the term for `a` plus the sum over `s`
`ha : a ∉ s`. Write `(by simp)` for `ha` when `s` is explicit, and `at h` to work in a hypothesis. -/
example {α : Type} [DecidableEq α] (s : Finset α) (a : α) (ha : a ∉ s) (u : α → ℕ) (G : ℕ → Prop)
    (h : G (u a + ∑ i ∈ s, u i)) : G (∑ i ∈ insert a s, u i) := by
  rw [Finset.sum_insert ha]
  exact h

/-! ### R22. `apply Finset.sum_le_sum`, `intro j hj` · goal: compare two sums → compare term `j` -/
example {α : Type} (S : Finset α) (u v : α → ℕ) (h : ∀ j, u j ≤ v j) : ∑ j ∈ S, u j ≤ ∑ j ∈ S, v j := by
  apply Finset.sum_le_sum
  intro j hj
  exact h j

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A count, one step further: R1 → R2 → R3 → R4 → R5 → R6
The multiples of 3 below `n + 1`: those below `n`, and `n` itself if it is one. -/
theorem threesBelow_step (n : ℕ) :
    threesBelow (n + 1) = if n % 3 = 0 then threesBelow n + 1 else threesBelow n := by
  unfold threesBelow
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    simp
  · rfl

/-! ### W2. A count held down by a rule: R7, R4, R10, `omega`
A coffee card gives one free cup per started week. `cups t` is the number of free cups taken before day `t`.
The rule `hrule` allows a cup on day `t` only if fewer than `t / 7 + 1` were taken before.
`case neg => …` proves the day without a cup first; the day with a cup is then the only goal left. -/
example (cups : ℕ → ℕ) (takes : ℕ → Bool) (h0 : cups 0 = 0)
    (hstep : ∀ t, cups (t + 1) = cups t + if takes t = true then 1 else 0)
    (hrule : ∀ t, takes t = true → cups t < t / 7 + 1) (t : ℕ) : cups t ≤ (t + 6) / 7 := by
  induction t with | zero => ?_ | succ t ih => ?_
  · omega
  rw [hstep]
  split_ifs with h
  case neg => omega
  have h1 := hrule t h
  omega

/-! ### W3. `omega` and a product of two variables
`omega` takes `x * c` as one unknown number. It does not know that `x * c ≤ y * c` when `x ≤ y`: state that
as a fact (R11) and `omega` can use it. -/
example (x y c n : ℕ) (h : x ≤ y) (hn : y * c < n) : x * c < n := by
  have h1 : x * c ≤ y * c := by
    gcongr
  omega

/-! ### W4. Adding 1 to exactly one term adds 1 to the sum: R16 → R17 → R18 → R19 -/
example {α : Type} [DecidableEq α] (S : Finset α) (a : α) (ha : a ∈ S) (coins : α → ℕ) :
    ∑ i ∈ S, (coins i + if some a = some i then 1 else 0) = ∑ i ∈ S, coins i + 1 := by
  simp only [Finset.sum_add_distrib]
  simp only [Option.some.injEq]
  rw [Finset.sum_ite_eq]
  rw [if_pos ha]

/-! ### W5. What is left over for one person: R21, R22, `omega`
A bill of at least `B` is paid by Ann (`a`) and the friends in `s`. Friend `i` pays at most `cap i`. -/
example {α : Type} [DecidableEq α] (s : Finset α) (a : α) (ha : a ∉ s) (paid cap : α → ℕ) (B : ℕ)
    (hB : B ≤ ∑ i ∈ insert a s, paid i) (hcap : ∀ i, paid i ≤ cap i) : B ≤ paid a + ∑ i ∈ s, cap i := by
  rw [Finset.sum_insert ha] at hB
  have h1 : ∑ i ∈ s, paid i ≤ ∑ i ∈ s, cap i := by
    apply Finset.sum_le_sum
    intro j hj
    exact hcap j
  omega

end H183Guide
