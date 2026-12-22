/- Guide for H119 (aⁿbⁿ is not regular, by the pumping lemma).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h'` in an entry is only there to finish the example; it shows what the goal or the changed
hypothesis became.
Part W: worked combinations on objects that are NOT the exercise's (words of numbers, a DFA with three
states).
Assumed: Lean basics.
-/
import Mathlib.Computability.DFA
import Mathlib.Tactic

open Computability

namespace H119Guide

/-- The guide's own language, over the alphabet `ℕ`: one letter 3, then any number of letters 7. -/
def sevens : Language ℕ := {w | ∃ n, w = 3 :: List.replicate n 7}

/-! # Part R · Reference entries -/

/-! ## Membership in a product and in a star of languages -/

/-! ### R1. `rw [Language.mem_mul]` · goal: `x ∈ L * K` → `x` can be cut into a word of `L` and one of `K` -/
example {α : Type} (L K : Language α) (x : List α) (P : Prop → Prop)
    (h' : P (∃ u ∈ L, ∃ v ∈ K, u ++ v = x)) : P (x ∈ L * K) := by
  rw [Language.mem_mul]
  exact h'

/-! ### R2. `refine ⟨u, ?_, v, ?_, ?_⟩` · goal → three goals: you name the two parts of the cut
A part whose proof is `rfl` (R3) can be filled in at once: `⟨u, ?_, v, rfl, rfl⟩`. -/
example {α : Type} (L K : Language α) (u v x : List α) (hu : u ∈ L) (hv : v ∈ K) (hx : u ++ v = x) :
    ∃ u ∈ L, ∃ v ∈ K, u ++ v = x := by
  refine ⟨u, ?_, v, ?_, ?_⟩
  exacts [hu, hv, hx]

/-! ### R3. `rfl` · closes `w ∈ {w}`: the language with one word contains that word -/
example {α : Type} (w : List α) : w ∈ ({w} : Language α) := by
  rfl

/-! ### R4. `rw [Language.mem_kstar]` · goal: `x ∈ L∗` → `x` is a list of words of `L`, put together
`S.flatten` puts the words in the list `S` one after the other. -/
example {α : Type} (L : Language α) (x : List α) (P : Prop → Prop)
    (h' : P (∃ S : List (List α), x = S.flatten ∧ ∀ y ∈ S, y ∈ L)) : P (x ∈ L∗) := by
  rw [Language.mem_kstar]
  exact h'

/-! ### R5. `simp` · goal: `flatten` of a list that is written out → the words joined with `++` -/
example {α : Type} (u v w : List α) (P : List α → Prop) (h' : P (u ++ (v ++ w))) :
    P [u, v, w].flatten := by
  simp
  exact h'

/-! ### R6. `intro y hy`, then `simp at hy` · context: `y` in a written-out list → which element it is
If the list repeats one word, only `y = u` remains. `y ∈ {u}` means `y = u`, so `exact hy` closes it. -/
example {α : Type} (u v : List α) (P : List α → Prop) (h' : ∀ y, y = u ∨ y = v → P y) :
    ∀ y ∈ [u, v], P y := by
  intro y hy
  simp at hy
  exact h' y hy

/-! ### R7. `rw [List.append_assoc]` · goal: `(u ++ v) ++ w` → `u ++ (v ++ w)`
`u ++ v ++ w` is short for `(u ++ v) ++ w`. After the step, `rw` closes an equation `x = x` by itself. -/
example {α : Type} (u v w : List α) (P : List α → Prop) (h' : P (u ++ (v ++ w))) :
    P (u ++ v ++ w) := by
  rw [List.append_assoc]
  exact h'

/-! ### R8. `exact h hw` with `h : K ≤ L` · closes `w ∈ L`, given `hw : w ∈ K`
`K ≤ L` between languages means: every word of `K` is a word of `L`. -/
example {α : Type} (K L : Language α) (w : List α) (h : K ≤ L) (hw : w ∈ K) : w ∈ L := by
  exact h hw

/-! ## Comparing two cuts of one word -/

/-! ### R9. `rw [List.append_eq_append_iff] at h` · context: two cuts of one word → which cut is later
The overlap `t` is the part of the word between the two cuts. -/
example {α : Type} (u v x y : List α) (P : Prop)
    (h' : (∃ t, x = u ++ t ∧ v = t ++ y) ∨ (∃ t, u = x ++ t ∧ y = t ++ v) → P)
    (h : u ++ v = x ++ y) : P := by
  rw [List.append_eq_append_iff] at h
  exact h' h

/-! ### R10. `rcases h with ⟨t, ht, -⟩ | ⟨t, ht, -⟩` · one goal → two goals, each with its own `t`, `ht`
The `-` throws away the second half of the `∧`. -/
example (A B C D : List ℕ → Prop) (P : Prop) (h1 : ∀ t, A t → P) (h2 : ∀ t, C t → P)
    (h : (∃ t, A t ∧ B t) ∨ ∃ t, C t ∧ D t) : P := by
  rcases h with ⟨t, ht, -⟩ | ⟨t, ht, -⟩
  · exact h1 t ht
  · exact h2 t ht

/-! ### R11. `have hf := congrArg f h` · context gains `hf : f x = f y` from `h : x = y`
Use it with `List.length`, or with `List.count c`, to get an equation between numbers. -/
example {α : Type} (f : List α → ℕ) (x y : List α) (P : Prop) (h' : f x = f y → P) (h : x = y) :
    P := by
  have hf := congrArg f h
  exact h' hf

/-! ### R12. `simp` · evaluates the length of a word made of blocks (`at hl`, or in the goal)
It uses `List.length_append` and `List.length_replicate`. `List.replicate n d` is the word `d d … d`
with `n` letters. If the goal is then a plain fact such as `n ≤ n + m`, `simp` closes it. -/
example {α : Type} (d : α) (n : ℕ) (u t : List α) (P : Prop) (h' : u.length = n + t.length → P)
    (hl : u.length = (List.replicate n d ++ t).length) : P := by
  simp at hl
  exact h' hl

/-! ### R13. `rw [← List.length_eq_zero_iff]` · goal: `t = []` → `t.length = 0` -/
example {α : Type} (t : List α) (h' : t.length = 0) : t = [] := by
  rw [← List.length_eq_zero_iff]
  exact h'

/-! ### R14. `rw [List.append_nil]` · goal: `u ++ []` → `u` (`at ht` for a hypothesis) -/
example {α : Type} (u : List α) (P : List α → Prop) (h' : P u) : P (u ++ []) := by
  rw [List.append_nil]
  exact h'

/-! ### R15. `rw [List.append_eq_replicate_iff] at h` · context: `u ++ v` is a block → so are `u` and `v`
The numbers of letters are written as `u.length` and `v.length`. -/
example {α : Type} (d : α) (n : ℕ) (u v : List α) (P : Prop)
    (h' : u.length + v.length = n ∧ u = List.replicate u.length d ∧ v = List.replicate v.length d → P)
    (h : u ++ v = List.replicate n d) : P := by
  rw [List.append_eq_replicate_iff] at h
  exact h' h

/-! ### R16. `have hs := h.symm` · context gains the equation `h` the other way round -/
example {α : Type} (x y : List α) (P : Prop) (h' : y = x → P) (h : x = y) : P := by
  have hs := h.symm
  exact h' hs

/-! ### R17. `omega` · closes linear facts over ℕ; also closes any goal when the hypotheses contradict
Lengths and counts are unknown numbers for it. It ignores facts that are not about numbers. -/
example {α : Type} (u v t : List α) (n : ℕ) (hl : u.length + v.length = n + t.length)
    (hlen : u.length + v.length ≤ n) : t.length = 0 := by
  omega

/-! ## Counting letters -/

/-! ### R18. `rw [List.count_append]` · goal: the count in `u ++ v` → a sum of two counts
`simp only [List.count_append]` does it everywhere in the goal. -/
example {α : Type} [DecidableEq α] (c : α) (u v : List α) (P : ℕ → Prop)
    (h' : P (List.count c u + List.count c v)) : P (List.count c (u ++ v)) := by
  rw [List.count_append]
  exact h'

/-! ### R19. `rw [List.count_replicate]` · goal: the count of `c` in `n` copies of `d` → `n` or `0`
`d == c` is the test "are they equal?". -/
example {α : Type} [DecidableEq α] (c d : α) (n : ℕ) (P : ℕ → Prop)
    (h' : P (if d == c then n else 0)) : P (List.count c (List.replicate n d)) := by
  rw [List.count_replicate]
  exact h'

/-! ### R20. `simp` · goal: decides the `if` when the letters are concrete, and drops `+ 0`
`simp [List.count_replicate]` does R18, R19 and R20 in one step, also `at h`. -/
example (k n : ℕ) (P : ℕ → Prop) (h' : P k) :
    P ((if (7 : ℕ) == 7 then k else 0) + if (3 : ℕ) == 7 then n else 0) := by
  simp
  exact h'

/-! ## Languages with a name, and automata -/

/-! ### R21. `obtain ⟨n, rfl⟩ := h` with `h : w ∈ sevens` · `w` becomes the word that the definition gives
`sevens` is defined by `∃ n, w = …`, so `h` is a pair: a number, and an equation for `w`. -/
example (w : List ℕ) (P : List ℕ → Prop) (h' : ∀ n, P (3 :: List.replicate n 7)) (h : w ∈ sevens) :
    P w := by
  obtain ⟨n, rfl⟩ := h
  exact h' n

/-! ### R22. `exact ⟨n, rfl⟩` · closes `w ∈ sevens`: give the number; `rfl` checks the word
`exact ⟨_, rfl⟩` lets Lean find the number. -/
example (m : ℕ) : 3 :: List.replicate (m + 1) 7 ∈ sevens := by
  exact ⟨m + 1, rfl⟩

/-! ### R23. `rw [← List.length_pos_iff] at hb` · context: `b ≠ []` → `0 < b.length`, for `omega` -/
example {α : Type} (b : List α) (P : Prop) (h' : 0 < b.length → P) (hb : b ≠ []) : P := by
  rw [← List.length_pos_iff] at hb
  exact h' hb

/-! ### R24. `rintro ⟨σ, _, M, hM⟩` · goal: `¬ L.IsRegular` → `False`; context gains an automaton for `L`
`σ` is the type of states, `_` the fact that there are finitely many (`Fintype σ`), `M` the DFA. -/
example {α : Type} (L : Language α)
    (h' : ∀ (σ : Type) (_ : Fintype σ) (M : DFA α σ), M.accepts = L → False) : ¬ L.IsRegular := by
  rintro ⟨σ, _, M, hM⟩
  exact h' σ ‹_› M hM

/-! ### R25. `rw [h]` with `h : K = L` · goal: membership in `K` → membership in `L` (or `at hw`)
`rw [← h]` goes from `L` to `K`. Both also work on an inclusion such as `A ≤ K`. -/
example {α : Type} (K L : Language α) (w : List α) (h' : w ∈ L) (h : K = L) : w ∈ K := by
  rw [h]
  exact h'

/-! ### R26. `obtain ⟨a, b, c, hx, hlen, hb, hpump⟩ := M.pumping_lemma hw hlong` · context: the pumping lemma
`hw`: the word is accepted. `hlong`: it has at least as many letters as `M` has states
(`Fintype.card σ` is the number of elements of `σ`). -/
example {α σ : Type} [Fintype σ] (M : DFA α σ) (w : List α) (P : Prop)
    (h' : ∀ a b c : List α, w = a ++ b ++ c → a.length + b.length ≤ Fintype.card σ → b ≠ [] →
      {a} * {b}∗ * {c} ≤ M.accepts → P)
    (hw : w ∈ M.accepts) (hlong : Fintype.card σ ≤ w.length) : P := by
  obtain ⟨a, b, c, hx, hlen, hb, hpump⟩ := M.pumping_lemma hw hlong
  exact h' a b c hx hlen hb hpump

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A word in a product with a star: name the cut, then the list of words (R1–R6)
The word is written out here, so `rfl` checks both equations. -/
example : [1, 2, 3, 2, 3, 2, 3] ∈ ({[1]} * {[2, 3]}∗ : Language ℕ) := by
  rw [Language.mem_mul]
  refine ⟨[1], rfl, [2, 3, 2, 3, 2, 3], ?_, rfl⟩
  rw [Language.mem_kstar]
  refine ⟨[[2, 3], [2, 3], [2, 3]], rfl, ?_⟩
  intro y hy
  simp at hy
  exact hy

/-! ### W2. Two cuts of one word: a nonempty beginning of `1, …` starts with 1
First a word with one letter that is cut into `u` and `t`, with `u` not empty (R11, R12, R23, R13, R17, R14, R16).
Then the comparison of two cuts, which uses it in its second case (R9, R10). -/
theorem one_letter (u t : List ℕ) (ht : [1] = u ++ t) (hu : u ≠ []) : u = [1] := by
  have hl := congrArg List.length ht
  simp at hl
  rw [← List.length_pos_iff] at hu
  have h0 : t = [] := by
    rw [← List.length_eq_zero_iff]
    omega
  rw [h0, List.append_nil] at ht
  exact ht.symm

example (u v w : List ℕ) (h : [1] ++ w = u ++ v) (hu : u ≠ []) : ∃ t, u = [1] ++ t := by
  rw [List.append_eq_append_iff] at h
  rcases h with ⟨t, ht, -⟩ | ⟨t, ht, -⟩
  · exact ⟨t, ht⟩
  · exact ⟨[], one_letter u t ht hu⟩

/-! ### W3. From an equation between words to one between numbers (R11, then R18–R20 in one step) -/
example (k n : ℕ) (u v : List ℕ) (h : u ++ v = List.replicate k 7 ++ List.replicate n 3) :
    List.count 7 u ≤ k := by
  have hc := congrArg (List.count 7) h
  simp [List.count_replicate] at hc
  omega

/-! ### W4. The pumping lemma for a DFA with three states, `Fin 3` (R26)
`simp` knows that `Fin 3` has 3 elements. Here only the cut is used, not the pumped words. -/
example (M : DFA Bool (Fin 3)) (w : List Bool) (hw : w ∈ M.accepts) (h : 3 ≤ w.length) :
    ∃ u v, w = u ++ v ∧ u.length ≤ 3 ∧ u ≠ [] := by
  have hlong : Fintype.card (Fin 3) ≤ w.length := by
    simp
    exact h
  obtain ⟨a, b, c, hx, hlen, hb, hpump⟩ := M.pumping_lemma hw hlong
  simp at hlen
  refine ⟨a ++ b, c, hx, ?_, ?_⟩
  · simp
    exact hlen
  · simp [hb]

end H119Guide
