/- Guide for M197 (Equal counts is not regular, by Myhill–Nerode).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h'` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (words of even length, sums of
lists, letters that are numbers).
Assumed: Lean basics.
-/
import Mathlib.Computability.MyhillNerode
import Mathlib.Tactic

namespace M197Guide

/-- The guide's own language: the words over `Bool` of even length. -/
def evenLen : Language Bool := {w | w.length % 2 = 0}

/-! # Part R · Reference entries -/

/-! ## From regularity to left quotients -/

/-! ### R1. `rw [Language.isRegular_iff_finite_range_leftQuotient]` · goal: regular → finitely many quotients
This is the Myhill–Nerode theorem. `Set.range f` is the set of all values of the function `f`. -/
example {α : Type} (L : Language α) (P : Prop → Prop) (h' : P (Set.range L.leftQuotient).Finite) :
    P L.IsRegular := by
  rw [Language.isRegular_iff_finite_range_leftQuotient]
  exact h'

/-! ## Injectivity -/

/-! ### R2. `intro m n h` on `Function.Injective f` · context gains `m n` and `h : f m = f n` -/
example {β : Type} (f : ℕ → β) (h' : ∀ m n, f m = f n → m = n) : Function.Injective f := by
  intro m n h
  exact h' m n h

/-! ### R3. `dsimp only at h` · context: a `fun` applied to an argument → its value -/
example {β : Type} (f : ℕ → β) (m n : ℕ) (P : Prop) (h' : f (m + 1) = f (n + 1) → P)
    (h : (fun k => f (k + 1)) m = (fun k => f (k + 1)) n) : P := by
  dsimp only at h
  exact h' h

/-! ## Membership in a left quotient and in a named language -/

/-! ### R4. `rw [Language.mem_leftQuotient]` · goal: `y` in the quotient by `x` → `x ++ y` in `L` -/
example {α : Type} (L : Language α) (x y : List α) (P : Prop → Prop) (h' : P (x ++ y ∈ L)) :
    P (y ∈ L.leftQuotient x) := by
  rw [Language.mem_leftQuotient]
  exact h'

/-! ### R5. `change T` · goal: membership in a named language → the condition that defines it
`_` stands for a part that Lean fills in. `change T at h` does the same to a hypothesis. -/
example (u v : List Bool) (h' : (u ++ v).length % 2 = 0) : u ++ v ∈ evenLen := by
  change List.length _ % 2 = 0
  exact h'

example (u v : List Bool) (P : Prop) (h' : (u ++ v).length % 2 = 0 → P) (h : u ++ v ∈ evenLen) : P := by
  change List.length _ % 2 = 0 at h
  exact h' h

/-! ## Counting letters -/

/-! ### R6. `List.count_append` · goal: the count in `u ++ v` → a sum of two counts
One `rw` rewrites the count of one letter in one word. Repeat it for each other count. -/
example {α : Type} [DecidableEq α] (c : α) (u v : List α) (P : ℕ → Prop)
    (h' : P (List.count c u + List.count c v)) : P (List.count c (u ++ v)) := by
  rw [List.count_append]
  exact h'

/-! ### R7. `List.count_replicate` · goal: the count of `c` in `n` copies of `d` → `n` or `0`
`List.replicate n d` is the word `d d … d` with `n` letters. `d == c` is the test "are they equal?".
As in R6, one `rw` rewrites one count: repeat it for each other letter or block. -/
example {α : Type} [DecidableEq α] (c d : α) (n : ℕ) (P : ℕ → Prop)
    (h' : P (if d == c then n else 0)) : P (List.count c (List.replicate n d)) := by
  rw [List.count_replicate]
  exact h'

/-! ### R8. `simp` · goal: decides the `if` when the letters are concrete, and drops `+ 0` -/
example (k n : ℕ) (P : ℕ → Prop) (h' : P k) :
    P ((if (7 : ℕ) == 7 then k else 0) + if (3 : ℕ) == 7 then n else 0) := by
  simp
  exact h'

/-! ## Two equal languages have the same words -/

/-! ### R9. `rw [h] at hz` with `h : L = K` · context: membership in `L` → membership in `K` -/
example {α : Type} (L K : Language α) (z : List α) (P : Prop) (h' : z ∈ K → P) (h : L = K)
    (hz : z ∈ L) : P := by
  rw [h] at hz
  exact h' hz

/-! ## Infinite sets -/

/-! ### R10. `Set.infinite_range_of_injective` · context gains: the set of values of `f` is infinite -/
example {β : Type} (f : ℕ → β) (P : Prop) (h' : (Set.range f).Infinite → P)
    (hinj : Function.Injective f) : P := by
  have hinf := Set.infinite_range_of_injective hinj
  exact h' hinf

/-! ### R11. `refine Set.Infinite.mono ?_ hinf` · goal: `t` is not finite → `s ⊆ t`, for an infinite `s`
`s.Infinite` is defined as `¬ s.Finite`, so the lemma fits a goal written either way. -/
example {β : Type} (s t : Set β) (h' : s ⊆ t) (hinf : s.Infinite) : ¬ t.Finite := by
  refine Set.Infinite.mono ?_ hinf
  exact h'

/-! ### R12. `rintro _ ⟨n, rfl⟩`, then `exact ⟨a, rfl⟩` · goal: `Set.range f ⊆ t` → one value of `f`
To be in `Set.range g` means to be `g a` for some `a`: give the `a`, and `rfl` checks the value. -/
example {β : Type} (f : ℕ → β) (t : Set β) (h' : ∀ n, f n ∈ t) : Set.range f ⊆ t := by
  rintro _ ⟨n, rfl⟩
  exact h' n

example {α β : Type} (g : α → β) (a : α) : g a ∈ Set.range g := by
  exact ⟨a, rfl⟩

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Two words with different left quotients: find one word that completes only one of them
First example: `[false]` completes `[true]` (R4, R5). Second example: if the two quotients were equal,
`[false]` would also complete `[true, true]` (R9, then R4 and R5 on the hypothesis). -/
example : [false] ∈ evenLen.leftQuotient [true] := by
  rw [Language.mem_leftQuotient]
  change List.length _ % 2 = 0
  rfl

example (hz : [false] ∈ evenLen.leftQuotient [true]) :
    evenLen.leftQuotient [true] ≠ evenLen.leftQuotient [true, true] := by
  intro h
  rw [h] at hz
  rw [Language.mem_leftQuotient] at hz
  change List.length _ % 2 = 0 at hz
  simp at hz

/-! ### W2. Counting in a word made of two blocks: R6, R7, R7, R8, or all of it in one `simp`
Only the left side has counts here. With counts on both sides, R6 and R7 are needed for each side. -/
example (k n : ℕ) : List.count 7 (List.replicate k 7 ++ List.replicate n 3) = k := by
  rw [List.count_append]
  rw [List.count_replicate]
  rw [List.count_replicate]
  simp

example (k n : ℕ) (h : List.count 7 (List.replicate k 7 ++ List.replicate n 3) = 5) : k = 5 := by
  simp [List.count_replicate] at h
  exact h

/-! ### W3. Infinitely many sums: an injective family gives an infinite part (R2, R10, R11, R12) -/
example : ¬ (Set.range fun w : List ℕ => w.sum).Finite := by
  have hinj : Function.Injective fun n : ℕ => [n, 1].sum := by
    intro m n h
    simpa using h
  have hinf := Set.infinite_range_of_injective hinj
  refine Set.Infinite.mono ?_ hinf
  rintro _ ⟨n, rfl⟩
  exact ⟨[n, 1], rfl⟩

end M197Guide
