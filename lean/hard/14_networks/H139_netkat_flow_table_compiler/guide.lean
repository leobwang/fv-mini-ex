/- Guide for H139 (Compiling conditional forwarding to a first-match flow table).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations. The objects are NOT the exercise's: `evens` counts the even numbers of a
list, `flat` compiles small arithmetic expressions to lists of numbers, `Box` is a two-field record.
Assumed: Lean basics.
-/
import Mathlib

namespace H139Guide

/-- How many numbers in the list are even. -/
def evens : List ℕ → ℕ
  | [] => 0
  | n :: l => if n % 2 = 0 then evens l + 1 else evens l

/-- Small arithmetic expressions: a number, twice an expression, a sum. -/
inductive Exp where
  | lit (n : ℕ)
  | dbl (e : Exp)
  | plus (a b : Exp)

def val : Exp → ℕ
  | .lit n => n
  | .dbl e => 2 * val e
  | .plus a b => val a + val b

/-- A compiler: a list of numbers whose sum is the value of the expression. -/
def flat : Exp → List ℕ
  | .lit n => [n]
  | .dbl e => (flat e).map (fun n => 2 * n)
  | .plus a b => flat a ++ flat b

structure Box where
  size : ℕ
  label : Option ℕ

/-- The same box, `k` bigger. -/
def grow (k : ℕ) (b : Box) : Box := { b with size := b.size + k }

/-- Every number of the list is below `b`. -/
def AllBelow (l : List ℕ) (b : ℕ) : Prop := ∀ n ∈ l, n < b

/-! # Part R · Reference entries -/

/-! ## Writing the compiler -/

/-! ### R1. A function by cases on a constructor · goal: `flat (.dbl e)` → the right side of that line
Each line of `flat` above is one case; it may call `flat` on the parts of the expression. -/
example (e : Exp) (P : List ℕ → Prop) (h : P ((flat e).map (fun n => 2 * n))) : P (flat (.dbl e)) := by
  simp only [flat]
  exact h

/-! ### R2. `⟨a, b⟩` builds a record, `[x]` a one-element list, `x :: l` puts `x` in front · goal -/
example (P : ℕ → Prop) (h : P 3) : P (Box.size ⟨3, none⟩) := by
  simp only
  exact h

example (l₁ l₂ : List Box) (h : l₁ ++ ([⟨3, none⟩] ++ l₂) = l₂) : l₁ ++ ⟨3, none⟩ :: l₂ = l₂ := by
  rw [List.singleton_append] at h
  exact h

/-! ### R3. `{ b with size := n }`, and `map` with a function that still waits for its last argument · goal -/
example (k : ℕ) (b : Box) (P : ℕ → Prop) (h : P (b.size + k)) : P (grow k b).size := by
  simp only [grow]
  exact h

example (k : ℕ) (a b : Box) (P : List Box → Prop) (h : P [grow k a, grow k b]) :
    P ([a, b].map (grow k)) := by
  simp only [List.map_cons, List.map_nil]
  exact h

/-! ## Patterns: "for all x in the list" -/

/-! ### R4. `simp only [AllBelow]` · goal: the name of a proposition → its definition -/
example (l : List ℕ) (b : ℕ) (P : Prop → Prop) (h : P (∀ n ∈ l, n < b)) : P (AllBelow l b) := by
  simp only [AllBelow]
  exact h

/-! ### R5. `List.forall_mem_cons` · goal: ∀ over `a :: l` → the fact for `a`, and ∀ over `l` -/
example {α : Type} (p : α → Prop) (a : α) (l : List α) (P : Prop → Prop)
    (h : P (p a ∧ ∀ x ∈ l, p x)) : P (∀ x ∈ a :: l, p x) := by
  rw [List.forall_mem_cons]
  exact h

/-! ## Induction on the first list -/

/-! ### R6. `induction l with | nil => … | cons a l ih => …` · goal → one goal per constructor, `ih`
Written without the `with` part here, so that both goals show; the names marked `✝` are then Lean's own.
With `| cons a l ih =>` you choose them (W1). -/
example {α : Type} (P : List α → Prop) (h0 : P []) (h1 : ∀ a l, P l → P (a :: l)) (l : List α) : P l := by
  induction l
  exact h0
  exact h1 _ _ (by assumption)

example (P : Exp → Prop) (h0 : ∀ n, P (.lit n)) (h1 : ∀ e, P e → P (.dbl e))
    (h2 : ∀ a b, P a → P b → P (.plus a b)) (e : Exp) : P e := by
  induction e
  exact h0 _
  exact h1 _ (by assumption)
  exact h2 _ _ (by assumption) (by assumption)

/-! ### R7. `List.cons_append` · goal: the first element moves out of the `++` -/
example {α : Type} (a : α) (l m : List α) (P : List α → Prop) (h : P (a :: (l ++ m))) :
    P (a :: l ++ m) := by
  rw [List.cons_append]
  exact h

/-! ### R8. `simp only [f, ih]` · goal: unfold one step of `f`, then rewrite with `ih` wherever it fits -/
example (n k : ℕ) (l : List ℕ) (ih : evens l = k) (P : ℕ → Prop)
    (h : P (if n % 2 = 0 then k + 1 else k)) : P (evens (n :: l)) := by
  simp only [evens, ih]
  exact h

/-! ### R9. `split_ifs with h` · goal with `if p` → one goal with `h : p`, one with `h : ¬p` -/
example {α : Type} (p : Prop) [Decidable p] (a b : α) (P : α → Prop) (ha : P a) (hb : P b) :
    P (if p then a else b) := by
  split_ifs with h
  exact ha
  exact hb

/-! ### R10. `Option.some_or`, `Option.none_or` · goal: `or` keeps a `some`, and passes on after `none` -/
example {α : Type} (a : α) (o : Option α) (P : Option α → Prop) (h : P (some a)) :
    P ((some a).or o) := by
  rw [Option.some_or]
  exact h

example {α : Type} (o : Option α) (P : Option α → Prop) (h : P o) : P (none.or o) := by
  rw [Option.none_or]
  exact h

/-! ## A changed list: `map` -/

/-! ### R11. `List.map_cons` · goal: the first element moves out of the `map` -/
example {α β : Type} (g : α → β) (a : α) (l : List α) (P : List β → Prop) (h : P (g a :: l.map g)) :
    P ((a :: l).map g) := by
  rw [List.map_cons]
  exact h

/-! ### R12. `have h : T := e` when `e` proves `T` only after unfolding · context gains `h : T`
`Nat.lt_succ_self` says `b.size < b.size + 1`; Lean computes `(grow 1 b).size` to compare. -/
example (b : Box) (G : Prop) (g : b.size < (grow 1 b).size → G) : G := by
  have h : b.size < (grow 1 b).size := Nat.lt_succ_self b.size
  exact g h

/-! ### R13. `by_cases h : p` · goal → the same goal twice, with `h : p` and with `h : ¬p` -/
example (p G : Prop) (h1 : p → G) (h2 : ¬p → G) : G := by
  by_cases h : p
  exact h1 h
  exact h2 h

/-! ### R14. `simp [h]` · goal: every `if` that `h` decides → the branch it takes
`h` may be a fact, a negated fact, or an `↔` that rewrites the test first. -/
example {α : Type} (p : Prop) [Decidable p] (a b c : α) (hp : p) (h : a = c) :
    (if p then a else b) = c := by
  simp only [hp, if_true]
  exact h

example {α : Type} (p : Prop) [Decidable p] (a b c : α) (hp : ¬p) (h : b = c) :
    (if p then a else b) = c := by
  simp only [hp, if_false]
  exact h

example {α : Type} (p q r : Prop) [Decidable p] (a b : α) (P : α → Prop) (hpq : p ↔ q ∧ r) (hq : q)
    (hr : r) (h : P a) : P (if p then a else b) := by
  simp only [hpq, hq, hr, and_self, if_true]
  exact h

/-! ## The compiler theorem -/

/-! ### R15. `simp only [f, ← ih]` · goal: unfold `f`, then use `ih` from right to left -/
example (a b : Exp) (iha : (flat a).sum = val a) (ihb : (flat b).sum = val b) (P : ℕ → Prop)
    (h : P ((flat a).sum + (flat b).sum)) : P (val (.plus a b)) := by
  simp only [val, ← iha, ← ihb]
  exact h

/-! ### R16. `cases ho : o` · goal → one with `none`, one with `some a`; context gains the equation `ho` -/
example {α : Type} (o : Option α) (P : Option α → Prop) (h0 : o = none → P none)
    (h1 : ∀ a, o = some a → P (some a)) : P o := by
  cases ho : o
  exact h0 ho
  exact h1 _ ho

/-! ### R17. `match` and `Option.map` on a known `none` or `some a` · goal: computed by `simp` -/
example {α β : Type} (g : α → β) (b : β) (P : β → Prop) (h : P b) :
    P (match (none : Option α) with | none => b | some x => g x) := by
  simp only
  exact h

example {α β : Type} (g : α → β) (a : α) (b : β) (P : β → Prop) (h : P (g a)) :
    P (match some a with | none => b | some x => g x) := by
  simp only
  exact h

example {α β : Type} (g : α → β) (a : α) (P : Option β → Prop) (h : P (some (g a))) :
    P ((some a).map g) := by
  simp only [Option.map_some]
  exact h

example {α β : Type} (g : α → β) (P : Option β → Prop) (h : P none) : P ((none : Option α).map g) := by
  simp only [Option.map_none]
  exact h

/-! ## The size of the table -/

/-! ### R18. `List.length_append`, `List.length_map`, `List.length_cons` · goal: one length → a sum -/
example {α β : Type} (g : α → β) (l : List α) (b : β) (m : List β) (P : ℕ → Prop)
    (h : P (l.length + (m.length + 1))) : P (l.map g ++ b :: m).length := by
  rw [List.length_append]
  rw [List.length_map]
  rw [List.length_cons]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A list function and `++`: R6, R7, R8, R9 -/
theorem evens_append (l m : List ℕ) : evens (l ++ m) = evens l + evens m := by
  induction l with
  | nil => simp [evens]
  | cons n l ih =>
    rw [List.cons_append]
    simp only [evens, ih]
    split_ifs
    · omega
    · rfl

example (n : ℕ) (l m : List ℕ) (ih : evens (l ++ m) = evens l + evens m) :
    evens (n :: l ++ m) = evens (n :: l) + evens m := by
  rw [List.cons_append]
  simp only [evens, ih]
  split_ifs with h
  omega
  rfl

/-! ### W2. A list function and `map`: state how the map changes the TEST, then split: R11, R8, R13, R14 -/
example (n : ℕ) (l : List ℕ) (ih : evens (l.map (fun k => 3 * k)) = evens l) :
    evens ((n :: l).map (fun k => 3 * k)) = evens (n :: l) := by
  rw [List.map_cons]
  simp only [evens, ih]
  have hg : 3 * n % 2 = 0 ↔ n % 2 = 0 := by omega
  by_cases h : n % 2 = 0
  simp [hg, h]
  simp [hg, h]

/-! ### W3. A compiler proof: one lemma per list operation, then induction on the expression: R6, R15 -/
theorem sum_dbl (l : List ℕ) : (l.map (fun n => 2 * n)).sum = 2 * l.sum := by
  induction l with
  | nil => rfl
  | cons n l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

theorem flat_correct (e : Exp) : (flat e).sum = val e := by
  induction e with
  | lit n => simp [flat, val]
  | dbl e ih => simp only [flat, val, ← ih, sum_dbl]
  | plus a b iha ihb => simp only [flat, val, ← iha, ← ihb, List.sum_append]

/-! ### W4. A `match` on an unknown option: name its value, then compute: R16, R17 -/
example (o : Option ℕ) :
    (match o.map (fun n => n + 1) with | none => 0 | some n => n) =
      match o with | none => 0 | some n => n + 1 := by
  cases ho : o
  simp only [Option.map_none]
  simp only [Option.map_some]

end H139Guide
