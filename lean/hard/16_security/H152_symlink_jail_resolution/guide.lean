/- Guide for H152 (Symlink jail resolution).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
The entries work on the toy operation type `Op` (`push n`, `nop`, `pop`), on lists of numbers, and
on a toy budgeted macro expander `expand`, NOT on the exercise's `Comp`, `stepJ`, `restart` and
`resolve`; every tactic behaves the same way on both.
Part W: worked combinations on the toy objects.
Assumed: Lean basics (E001–E033). Core Lean only.
-/

namespace H152Guide

/-! ## Toy objects used by the entries (not the exercise's) -/

/-- Three stack operations: push a number, do nothing, pop. -/
inductive Op where
  | push (n : Nat)
  | nop
  | pop

/-- Cap a number at 10. -/
def clip (n : Nat) : Nat := if n > 10 then 10 else n

/-- Macro expansion with a budget. Items are read left to right. An item `x` with
`g x = some ys` is a macro: it is replaced by `ys` in front of the rest, at a cost of 1 fuel,
and with no fuel left the expansion fails (`none`). Other items are pushed onto `acc`.
Fuel drops only at a macro; otherwise the list gets shorter. -/
def expand (g : Nat → Option (List Nat)) : Nat → List Nat → List Nat → Option (List Nat)
  | _, acc, [] => some acc
  | fuel, acc, x :: xs =>
    match g x with
    | none => expand g fuel (x :: acc) xs
    | some ys =>
      match fuel with
      | 0 => none
      | fuel + 1 => expand g fuel acc (ys ++ xs)
termination_by fuel _ l => (fuel, l.length)

/-! # Part R · Reference entries -/

/-! ## Suffixes and prefixes (`l₁ <:+ l₂`: `l₂` ends with `l₁`; `l₁ <+: l₂`: `l₂` starts with `l₁`) -/

/-! ### R1. `List.suffix_refl` · closes `l <:+ l` -/
example (l : List Nat) : l <:+ l := by
  exact List.suffix_refl l

/-! ### R2. `h.trans (List.suffix_cons a l₂)` · closes `l₁ <:+ a :: l₂` from `h : l₁ <:+ l₂`
`List.suffix_cons a l : l <:+ a :: l`, and `IsSuffix.trans` chains two suffix facts. -/
example (a : Nat) (l₁ l₂ : List Nat) (h : l₁ <:+ l₂) : l₁ <:+ a :: l₂ := by
  exact h.trans (List.suffix_cons a l₂)

/-! ### R3. `rw [List.suffix_cons_iff] at h` · context: `h : l₁ <:+ a :: l₂` → "equal, or a suffix of `l₂`" -/
example (a : Nat) (l₁ l₂ : List Nat) (Q : Prop) (hq : l₁ = a :: l₂ ∨ l₁ <:+ l₂ → Q)
    (h : l₁ <:+ a :: l₂) : Q := by
  rw [List.suffix_cons_iff] at h
  exact hq h

/-! ### R4. `rcases h with h | h` · goal list: one goal per side of `h : A ∨ B`, each with its side as `h` -/
example (A B Q : Prop) (ha : A → Q) (hb : B → Q) (h : A ∨ B) : Q := by
  rcases h with h | h
  exact ha h
  exact hb h

/-! ### R5. `rw [← List.reverse_suffix]` · goal: `l₁ <+: l₂` → `l₁.reverse <:+ l₂.reverse`
The lemma is `List.reverse_suffix : l₁.reverse <:+ l₂.reverse ↔ l₁ <+: l₂`; `←` uses it right to left. -/
example (l₁ l₂ : List Nat) (h : l₁.reverse <:+ l₂.reverse) : l₁ <+: l₂ := by
  rw [← List.reverse_suffix]
  exact h

/-! ### R6. `rw [List.reverse_reverse]` · goal: `l.reverse.reverse` → `l` -/
example (l : List Nat) (P : List Nat → Prop) (h : P l) : P l.reverse.reverse := by
  rw [List.reverse_reverse]
  exact h

/-! ### R7. `rw [List.reverse_cons]` · goal: `(a :: l).reverse` → `l.reverse ++ [a]` -/
example (a : Nat) (l : List Nat) (P : List Nat → Prop) (h : P (l.reverse ++ [a])) :
    P (a :: l).reverse := by
  rw [List.reverse_cons]
  exact h

/-! ## Case splits -/

/-! ### R8. `cases o with` · goal list: one goal per constructor of an inductive type, `Bool` and `List` included -/
example (Q : Op → Prop) (h1 : ∀ n, Q (.push n)) (h2 : Q .nop) (h3 : Q .pop) (o : Op) : Q o := by
  cases o with
  | push n => ?_
  | nop => ?_
  | pop => ?_
  exact h1 n
  exact h2
  exact h3

example (Q : Bool → Prop) (hf : Q false) (ht : Q true) (b : Bool) : Q b := by
  cases b with
  | false => ?_
  | true => ?_
  exact hf
  exact ht

example (Q : List Nat → Prop) (h1 : Q []) (h2 : ∀ x xs, Q (x :: xs)) (l : List Nat) : Q l := by
  cases l with
  | nil => ?_
  | cons x xs => ?_
  exact h1
  exact h2 x xs

/-! ### R9. `simp only [clip]` · goal: a defined name → its body -/
example (n : Nat) (P : Nat → Prop) (h : P (if n > 10 then 10 else n)) : P (clip n) := by
  simp only [clip]
  exact h

/-! ### R10. `split` · goal list: an `if c then a else b` in the goal → two goals, with `c` and with `¬c`
The new hypothesis is unnamed (`h✝`); write `next hc => …` to name it in each goal. -/
example (c : Prop) [Decidable c] (a b : Nat) (P : Nat → Prop) (ha : c → P a) (hb : ¬c → P b) :
    P (if c then a else b) := by
  split
  next hc => exact ha hc
  next hc => exact hb hc

/-! ## Lengths -/

/-! ### R11. `have := congrArg List.length h` · context gains `this`: the lengths of the two sides of `h` -/
example (l₁ l₂ : List Nat) (h : l₁ = l₂) (Q : Prop) (hq : l₁.length = l₂.length → Q) : Q := by
  have := congrArg List.length h
  exact hq this

/-! ### R12. `simp at h₁ h₂` · context: `length` of `::`, `reverse`, `++` → sums of lengths -/
example (a : Nat) (l t : List Nat) (Q : Prop)
    (hq : l.length = t.length + 1 → t.length + 1 > l.length → Q)
    (h₁ : l.reverse.length = (a :: t).length) (h₂ : (a :: t).length > l.length) : Q := by
  simp at h₁ h₂
  exact hq h₁ h₂

/-! ### R13. `omega` · closes a goal when the linear facts over `Nat`/`Int` in the context contradict -/
example (m n : Nat) (Q : Prop) (h₁ : m = n + 1) (h₂ : n + 1 > m) : Q := by
  omega

/-! ## Option equations -/

/-! ### R14. `cases h` · on `h : some a = some r`: `r` becomes `a` everywhere; on `h : none = some r`: closes the goal -/
example (a r : List Nat) (P : List Nat → Prop) (hp : P a) (h : some a = some r) : P r := by
  cases h
  exact hp

example (r : List Nat) (Q : Prop) (h : none = some r) : Q := by
  cases h

/-! ## Recursion: induction, and unfolding a well-founded definition -/

/-! ### R15. `induction l generalizing b with` · goal list: `nil` and `cons`; the IH holds for EVERY `b` -/
example {α β : Type} (P : List α → β → Prop) (hnil : ∀ b, P [] b)
    (hcons : ∀ x xs, (∀ b, P xs b) → ∀ b, P (x :: xs) b) (l : List α) (b : β) : P l b := by
  induction l generalizing b with
  | nil => ?_
  | cons x xs ih => ?_
  exact hnil b
  exact hcons x xs ih b

/-! ### R16. `induction n with` · goal list: `zero` and `succ`; the IH is the goal at `n` -/
example (P : Nat → Prop) (h0 : P 0) (hs : ∀ n, P n → P (n + 1)) (n : Nat) : P n := by
  induction n with
  | zero => ?_
  | succ n ih => ?_
  exact h0
  exact hs n ih

/-! ### R17. `fun_induction expand g fuel acc l with` · goal list: one goal per branch of `expand`
Each goal has that branch's arguments; the call `expand g fuel acc l` in `h` is replaced by what the
branch returns; each recursive call gives an IH. Hypotheses about the arguments (here `h`) are
generalized, so the IH takes them as premises at the recursive call's arguments. -/
example (g : Nat → Option (List Nat)) (fuel : Nat) (acc l r : List Nat) (Q : List Nat → Prop)
    (h1 : ∀ acc, Q acc) (h : expand g fuel acc l = some r) : Q r := by
  fun_induction expand g fuel acc l with
  | case1 fuel acc => ?_
  | case2 fuel acc x xs hx ih => ?_
  | case3 acc x xs ys hx => ?_
  | case4 acc x xs ys hx fuel ih => ?_
  cases h
  exact h1 _
  exact ih h
  cases h
  exact ih h

/-! ### R18. `simp only [expand]` · goal: one step of a recursive definition, when the list's first
constructor is known. A `match` on a value that computes (here `(fun _ => none) x`) is reduced too. -/
example (fuel : Nat) (acc xs : List Nat) (x : Nat) (P : Option (List Nat) → Prop)
    (h : P (expand (fun _ => none) fuel (x :: acc) xs)) :
    P (expand (fun _ => none) fuel acc (x :: xs)) := by
  simp only [expand]
  exact h

/-! ### R19. `rw [expand]` · goal: the one call is replaced by its definition; a `match` on the
lookup stays visible, ready for `rw [hx]` -/
example (g : Nat → Option (List Nat)) (fuel x : Nat) (acc : List Nat) (P : Option (List Nat) → Prop)
    (h : P (match g x with
      | none => expand g fuel (x :: acc) []
      | some ys =>
        match fuel with
        | 0 => none
        | fuel + 1 => expand g fuel acc (ys ++ []))) :
    P (expand g fuel acc [x]) := by
  rw [expand]
  exact h

/-! ### R20. `exact ih` · closes a goal that becomes `ih`'s statement once its `match`es compute
`match some v with …` and `match n + 1 with …` pick their branch by computation, and `exact` checks
up to computation, so no rewriting is needed. `rfl` does the same for `a = a`. -/
example (g : Nat → Option (List Nat)) (n : Nat) (acc : List Nat) (P : Option (List Nat) → Prop)
    (ih : P (expand g n acc [5])) :
    P (match some [5] with
      | none => expand g (n + 1) (5 :: acc) []
      | some ys =>
        match n + 1 with
        | 0 => none
        | fuel + 1 => expand g fuel acc (ys ++ [])) := by
  exact ih

/-! ## Two statements at once -/

/-! ### R21. `constructor` · goal list: `A ∧ B` → two goals, `A` then `B` -/
example (A B : Prop) (ha : A) (hb : B) : A ∧ B := by
  constructor
  exact ha
  exact hb

/-! ### R22. `h.1`, `h.2` · the two halves of `h : A ∧ B`: `exact h.2` closes `B`, `exact h.1` closes `A`
Combined with R20, `exact ih.2` closes a goal that is the second half once its `match`es compute. -/
example (A B : Prop) (h : A ∧ B) : B := by
  exact h.2

example (A B : Prop) (h : A ∧ B) : A := by
  exact h.1

/-! # Part W · Worked combinations on the toy objects (not the exercise's) -/

/-! ### W1. An invariant along `fun_induction` (R17): pushing never shortens `acc`
Each IH asks for `h` at the recursive call; the branch where `x` is pushed needs one arithmetic
step (R12, R13). -/
example (g : Nat → Option (List Nat)) (fuel : Nat) (acc l r : List Nat)
    (h : expand g fuel acc l = some r) : acc.length ≤ r.length := by
  fun_induction expand g fuel acc l with
  | case1 fuel acc => ?_
  | case2 fuel acc x xs hx ih => ?_
  | case3 acc x xs ys hx => ?_
  | case4 acc x xs ys hx fuel ih => ?_
  cases h
  exact Nat.le_refl _
  have := ih h
  simp at this
  omega
  cases h
  exact ih h

/-! ### W2. A macro that expands to itself runs out of fuel: R16, R19, `rw [hg]`, R20 -/
example (g : Nat → Option (List Nat)) (acc : List Nat) (fuel : Nat) (hg : g 7 = some [7]) :
    expand g fuel acc [7] = none := by
  induction fuel with
  | zero => ?_
  | succ n ih => ?_
  rw [expand]
  rw [hg]
  rw [expand]
  rw [hg]
  exact ih

end H152Guide
