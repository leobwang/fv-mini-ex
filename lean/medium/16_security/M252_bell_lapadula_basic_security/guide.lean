/- Guide for M252 (Bell-LaPadula: no read up, no write down).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
The entries work on toy objects (requests `Act` on a list of numbers with `Act.run`, the lists
`Built` from `[]` by requests, the property `AllBelow`, and directions `Dir` with the rule `allowed`),
NOT on the exercise's `Op`, `step`, `Reach`, `SimpleSecurity`/`StarProperty`, `Mode` and `granted`;
every tactic behaves the same way on both.
Part W: worked combinations on the toy objects.
Assumed: Lean basics (E001–E033). Imports only `Mathlib.Order.Basic`, like the exercise.
-/
import Mathlib.Order.Basic

namespace M252Guide

/-! ## Toy objects used by the entries (not the exercise's) -/

/-- Toy requests on a list of numbers. -/
inductive Act where
  | push (n : Nat)
  | purge (n : Nat)

/-- `push n` adds `n` only when `n ≤ cap`; `purge n` removes every copy of `n`. -/
def Act.run (cap : Nat) : Act → List Nat → List Nat
  | .push n, l => if n ≤ cap then n :: l else l
  | .purge n, l => l.filter (fun k => k ≠ n)

/-- The lists built from `[]` by requests. -/
inductive Built (cap : Nat) : List Nat → Prop
  | empty : Built cap []
  | act (a : Act) (l : List Nat) : Built cap l → Built cap (Act.run cap a l)

/-- Every entry of `l` is at most `cap`. -/
def AllBelow (cap : Nat) (l : List Nat) : Prop := ∀ n, n ∈ l → n ≤ cap

/-- Two directions, and a rule whose meaning depends on the direction. -/
inductive Dir where
  | up | down

def allowed (a b : Nat) : Dir → Prop
  | .up => a ≤ b
  | .down => b ≤ a

/-! # Part R · Reference entries -/

/-! ## Induction on a derivation -/

/-! ### R1. `induction h with` on `h : Built cap l` · goal list: one goal per rule of `Built`
The rule `act a l h` has the premise `Built cap l`, so its goal gets the IH `ih : Q l` for the
list BEFORE the request. The `l` of the statement is shadowed and prints as `l✝`. -/
example (cap : Nat) (Q : List Nat → Prop) (h0 : Q []) (hs : ∀ a l, Q l → Q (Act.run cap a l))
    (l : List Nat) (h : Built cap l) : Q l := by
  induction h with
  | empty => ?_
  | act a l h ih => ?_
  · exact h0
  · exact hs a l ih

/-! ## Opening a property and impossible membership -/

/-! ### R2. `intro n hn` on `AllBelow cap l` · context gains `n` and `hn`; goal: one entry
`intro` looks through the name `AllBelow` to its `∀ n, n ∈ l → …`. -/
example (cap : Nat) (l : List Nat) (h : ∀ n, n ∈ l → n ≤ cap) : AllBelow cap l := by
  intro n hn
  exact h n hn

/-! ### R3. `cases h` on `h : n ∈ []` · goal closed: no rule of `∈` builds a member of `[]` -/
example (n : Nat) (G : Prop) (h : n ∈ ([] : List Nat)) : G := by
  cases h

/-! ## Splitting on the request -/

/-! ### R4. `cases a with` on `a : Act` · goal list: one goal per constructor, no IH
`Act` is not recursive, so `cases` (not `induction`) is enough. -/
example (Q : Act → Prop) (hp : ∀ n, Q (.push n)) (hq : ∀ n, Q (.purge n)) (a : Act) : Q a := by
  cases a with
  | push n => ?_
  | purge n => ?_
  · exact hp n
  · exact hq n

/-! ### R5. `by_cases hg : p` · goal list: the same goal with `hg : p` (`case pos`) and with
`hg : ¬p` (`case neg`) -/
example (n cap : Nat) (G : Prop) (hp : n ≤ cap → G) (hn : ¬n ≤ cap → G) : G := by
  by_cases hg : n ≤ cap
  · exact hp hg
  · exact hn hg

/-! ### R6. `simp only [Act.run, if_pos hg]` · goal: `Act.run cap (.push n) l` with `hg : n ≤ cap`
→ `n :: l`. `Act.run` computes on the constructor to an `if`; `if_pos hg` picks the `then` branch. -/
example (cap n : Nat) (l : List Nat) (hg : n ≤ cap) (P : List Nat → Prop) (k : P (n :: l)) :
    P (Act.run cap (.push n) l) := by
  simp only [Act.run, if_pos hg]
  exact k

/-! ## Membership in a cons -/

/-! ### R7. `rw [List.mem_cons] at h` · context: `a ∈ x :: l` → `a = x ∨ a ∈ l` -/
example {α : Type} (a x : α) (l : List α) (h : a ∈ x :: l) (Q : Prop) (k : a = x ∨ a ∈ l → Q) :
    Q := by
  rw [List.mem_cons] at h
  exact k h

/-! ### R8. `rcases h with h | h` · goal list: one goal per side of `h : A ∨ B` -/
example (A B G : Prop) (h : A ∨ B) (ka : A → G) (kb : B → G) : G := by
  rcases h with h | h
  · exact ka h
  · exact kb h

/-! ### R9. `cases h` on an equation between tuples · context: the components are matched
`h : (a', b', Dir.up) = (a, b, d)` gives `a' = a`, `b' = b` and `d = Dir.up`; `cases` substitutes all
three, everywhere. -/
example {α β : Type} (a a' : α) (b b' : β) (d : Dir) (P : α → β → Dir → Prop) (hp : P a b d)
    (h : (a', b', Dir.up) = (a, b, d)) : P a' b' Dir.up := by
  cases h
  exact hp

/-! ### R10. `exact hg` when `hg`'s type computes to the goal · closes the goal
`allowed a b Dir.up` computes to `a ≤ b` (the `.up` arm), so `exact` accepts it as is. -/
example (a b : Nat) (hg : allowed a b Dir.up) : a ≤ b := by
  exact hg

/-! ### R11. `exact ih.1 k h.1` · closes the goal: halves of `∧` fed to a `∀`
`ih.1` is the left half of `ih : A ∧ B`, `ih.2` the right half; a `∀ n, F n → G n` takes its
arguments in order. -/
example (F G : Nat → Prop) (Q R : Prop) (ih : (∀ n, F n → G n) ∧ Q) (k : Nat) (h : F k ∧ R) :
    G k := by
  exact ih.1 k h.1

/-! ## The other branches -/

/-! ### R12. `simp only [Act.run, if_neg hg]` · goal: `Act.run cap (.push n) l` with `hg : ¬n ≤ cap`
→ `l` -/
example (cap n : Nat) (l : List Nat) (hg : ¬n ≤ cap) (P : List Nat → Prop) (k : P l) :
    P (Act.run cap (.push n) l) := by
  simp only [Act.run, if_neg hg]
  exact k

/-! ### R13. `simp only [Act.run]` · goal: `Act.run` on a constructor → that arm
The `≠` test inside `filter` prints as `decide (k ≠ n)`: the `Bool` that is `true` iff `k ≠ n`. -/
example (cap n : Nat) (l : List Nat) (P : List Nat → Prop) (k : P (l.filter (fun k => k ≠ n))) :
    P (Act.run cap (.purge n) l) := by
  simp only [Act.run]
  exact k

/-! ### R14. `rw [List.mem_filter] at h` · context: `a ∈ l.filter p` → `a ∈ l ∧ p a = true` -/
example {α : Type} (p : α → Bool) (a : α) (l : List α) (h : a ∈ l.filter p) (Q : Prop)
    (k : a ∈ l ∧ p a = true → Q) : Q := by
  rw [List.mem_filter] at h
  exact k h

/-! ## Using a proved theorem, transitivity -/

/-! ### R15. `obtain ⟨hq, hr⟩ := thm k` · context: a theorem applied to its arguments, its `∧`
split into two hypotheses. -/
example (Q R : Nat → Prop) (thm : ∀ n, Q n ∧ R n) (k : Nat) (G : Prop) (g : Q k → R k → G) :
    G := by
  obtain ⟨hq, hr⟩ := thm k
  exact g hq hr

/-! ### R16. `le_trans` · `a ≤ b → b ≤ c → a ≤ c` · closes the goal
The first argument is the link that starts at the goal's left side. -/
example {α : Type} [PartialOrder α] (a b c : α) (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  exact le_trans hab hbc

/-! # Part W · Worked combinations on the toy objects (not the exercise's) -/

/-! ### W1. A `purge` keeps `AllBelow`: R13, R2, R14, then R11's `.1` -/
example (cap n : Nat) (l : List Nat) (ih : AllBelow cap l) :
    AllBelow cap (Act.run cap (.purge n) l) := by
  simp only [Act.run]
  intro k hk
  rw [List.mem_filter] at hk
  exact ih k hk.1

/-! ### W2. An allowed `push` keeps `AllBelow`: R6, R2, R7 → R8, then `cases` on the
equation (R9) and the IH -/
example (cap n : Nat) (l : List Nat) (ih : AllBelow cap l) (hg : n ≤ cap) :
    AllBelow cap (Act.run cap (.push n) l) := by
  simp only [Act.run, if_pos hg]
  intro k hk
  rw [List.mem_cons] at hk
  rcases hk with hk | hk
  · cases hk
    exact hg
  · exact ih k hk

end M252Guide
