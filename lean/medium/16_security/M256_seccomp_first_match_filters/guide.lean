/- Guide for M256 (Seccomp filters: when rule order matters).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
The entries work on toy objects (verdicts `Verdict` with `Verdict.worst`, table entries `Entry` with
`test` and `out`, the predicate `SameOut`, and the list functions `countHits` and `total`), NOT on
the exercise's `Action`, `Rule`, `ConflictFree`, `firstMatch` and `stack`; every tactic behaves the
same way on both.
Part W: worked combinations on the toy objects.
Assumed: Lean basics (E001–E033). Core Lean only.
-/

namespace M256Guide

/-! ## Toy objects used by the entries (not the exercise's) -/

/-- Two verdicts of a packet table: `pass` and `drop`. -/
inductive Verdict where
  | pass | drop
  deriving DecidableEq

/-- `a.worst b`: `drop` if either is `drop`. It matches on its FIRST argument. -/
def Verdict.worst : Verdict → Verdict → Verdict
  | .pass, v => v
  | .drop, _ => .drop

/-- A table entry: a test on port numbers and the verdict it gives. -/
structure Entry where
  test : Nat → Bool
  out : Verdict

/-- Every two entries of `l` give the same verdict. -/
def SameOut (l : List Entry) : Prop :=
  ∀ e₁ ∈ l, ∀ e₂ ∈ l, e₁.out = e₂.out

/-- How many entries of the list fire on port `n`. -/
def countHits (n : Nat) : List Entry → Nat
  | [] => 0
  | e :: es => if e.test n then countHits n es + 1 else countHits n es

/-- The sum of a list of numbers. -/
def total : List Nat → Nat
  | [] => 0
  | a :: l => a + total l

/-! # Part R · Reference entries -/

/-! ## A counterexample to a `∀` -/

/-! ### R1. `intro h` on a goal `¬A` · context gains `h : A`; goal → `False`
`¬A` is `A → False`, so `intro` works as on any implication. -/
example (A : Prop) (k : A → False) : ¬A := by
  intro h
  exact k h

/-! ### R2. `have hx := h ⟨f, v⟩ n` · context gains `h` instantiated
`⟨f, v⟩` builds a structure from its fields in declaration order (here `test`, then `out`); the
infoview prints it as `{ test := …, out := … }`. -/
example (P : Entry → Nat → Prop) (h : ∀ (e : Entry) (n : Nat), P e n) (Q : Prop)
    (k : P ⟨fun n => n == 3, .drop⟩ 3 → Q) : Q := by
  have hx := h ⟨fun n => n == 3, .drop⟩ 3
  exact k hx

/-! ### R3. `List.Perm.swap x y l : (y :: x :: l).Perm (x :: y :: l)` · closes a swap goal
Note the order: the SECOND argument comes first on the left. `List.Perm.swap _ _ []` lets Lean
read `x` and `y` off the goal (or off the lists you gave). -/
example (a b : Entry) : [b, a].Perm [a, b] := by
  exact List.Perm.swap a b []

/-! ### R4. `revert hx` · context loses `hx : A`; goal `G` → `A → G`
`decide` cannot use hypotheses, but it can prove a closed `A → False`. -/
example (A : Prop) (hx : A) (k : A → False) : False := by
  revert hx
  exact k

/-! ## Membership-bounded predicates -/

/-! ### R5. `intro e₁ h₁ e₂ h₂` on `SameOut l` · context gains the entries and their memberships
`∀ e₁ ∈ l, …` is `∀ e₁, e₁ ∈ l → …`, and `intro` looks through the name `SameOut`. Feed the
hypothesis back the same way: `h e₁ h₁ e₂ h₂`. -/
example (l : List Entry) (h : ∀ e₁, e₁ ∈ l → ∀ e₂, e₂ ∈ l → e₁.out = e₂.out) : SameOut l := by
  intro e₁ h₁ e₂ h₂
  exact h e₁ h₁ e₂ h₂

/-! ### R6. `List.mem_cons_of_mem y : a ∈ l → a ∈ y :: l` · goal `a ∈ y :: l` → `a ∈ l` -/
example (e e' : Entry) (l : List Entry) (h : e' ∈ l) : e' ∈ e :: l := by
  apply List.mem_cons_of_mem
  exact h

/-! ### R7. `List.Perm.mem_iff : l₁.Perm l₂ → (a ∈ l₁ ↔ a ∈ l₂)` · goal `a ∈ l₂` → `a ∈ l₁`
`hp.mem_iff.mpr h` is the same step as a term: from `h : a ∈ l₂` to `a ∈ l₁`. -/
example (e : Entry) (l₁ l₂ : List Entry) (hp : l₁.Perm l₂) (h : e ∈ l₁) : e ∈ l₂ := by
  rw [← hp.mem_iff]
  exact h

/-! ## Induction on a permutation -/

/-! ### R8. `induction hp with` on `hp : m.Perm m'` · goal list: nil, cons, swap, trans
`List.Perm` is an inductive proposition with four constructors. A hypothesis `h` that mentions
`m` is moved into each goal, so every IH gets `h`'s statement as a PREMISE. `@cons e l₁ l₂ hp ih`
names the constructor's implicit lists, which would otherwise print as `l₁✝`. The names are
optional: `| cons e hp ih` and `| trans h₁₂ h₂₃ ih₁ ih₂` work just as well. -/
example (m m' : List Entry) (G : List Entry → List Entry → Prop) (hG : ∀ a b, G a b)
    (h : SameOut m) (hp : m.Perm m') : G m m' := by
  induction hp with
  | nil => ?_
  | @cons e l₁ l₂ hp ih => ?_
  | swap a b l => ?_
  | @trans l₁ l₂ l₃ h₁₂ h₂₃ ih₁ ih₂ => ?_
  all_goals exact hG _ _

/-! ### R9. `simp only [f]` · goal: `f` on a `::` → that arm of `f`
`simp only [f] at h` does the same inside a hypothesis. -/
example (n : Nat) (e : Entry) (es : List Entry) (P : Nat → Prop)
    (k : P (if e.test n = true then countHits n es + 1 else countHits n es)) :
    P (countHits n (e :: es)) := by
  simp only [countHits]
  exact k

/-! ### R10. `rw [ih h]` · goal: rewrite with an IH whose premise `h` supplies
`ih : p → x = y` is not an equation; `ih h : x = y` is. With no premise, plain `rw [ih]`. -/
example (x y : Nat) (p : Prop) (ih : p → x = y) (h : p) (P : Nat → Prop) (k : P y) : P x := by
  rw [ih h]
  exact k

/-! ## Case splits -/

/-! ### R11. `cases hb : t` on a Bool term `t` · goal list: `t` → `false`, then `t` → `true`
Each goal also gets the equation, `hb : t = false` or `hb : t = true`. -/
example (e : Entry) (n : Nat) (P : Bool → Prop) (h0 : P false) (h1 : P true) :
    P (e.test n) := by
  cases hb : e.test n
  exact h0
  exact h1

/-! ### R12. `simp` on `if true = true …` / `if false = true …` · goal: each `if` → its branch
When both sides still differ afterwards, `simp` leaves the equation between the branches. -/
example (u v w : Verdict) (h : u = v) :
    (if true = true then u else w) = (if false = true then w else v) := by
  simp
  exact h

/-! ### R13. `by simp` · closes a membership in a list written with `::` -/
example (a b : Entry) (l : List Entry) : b ∈ a :: b :: l := by
  simp

/-! ### R14. `cases t` on a term `t` of a two-constructor type · goal list, one per constructor
`t` need not be a variable: every occurrence of it in the goal is replaced. -/
example (e : Entry) (P : Verdict → Prop) (h1 : P .pass) (h2 : P .drop) : P e.out := by
  cases e.out
  exact h1
  exact h2

/-! # Part W · Worked combinations on the toy objects (not the exercise's) -/

/-! ### W1. A sum does not depend on the order: R8, then R9 → R10 in `cons`, `omega` in `swap` -/
example (l l' : List Nat) (hp : l.Perm l') : total l = total l' := by
  induction hp with
  | nil => rfl
  | @cons a l₁ l₂ hp ih =>
    simp only [total]
    rw [ih]
  | swap a b l =>
    simp only [total]
    omega
  | @trans l₁ l₂ l₃ h₁₂ h₂₃ ih₁ ih₂ =>
    rw [ih₁, ih₂]

/-! ### W2. `SameOut` survives dropping the head: R5, R6 -/
example (e : Entry) (l : List Entry) (h : SameOut (e :: l)) : SameOut l := by
  intro e₁ h₁ e₂ h₂
  exact h e₁ (List.mem_cons_of_mem e h₁) e₂ (List.mem_cons_of_mem e h₂)

/-! ### W3. Two `cases` on verdict terms, then every case computes: R14, `rfl` -/
example (e₁ e₂ : Entry) : e₁.out.worst (e₂.out.worst .drop) = .drop := by
  cases e₁.out <;> cases e₂.out <;> rfl

/-! ### W4. `decide` evaluates functions in concrete entries; R4 moves a hypothesis for it -/
example (h : countHits 3 [⟨fun n => n == 3, .drop⟩, ⟨fun _ => true, .pass⟩] = 1) : False := by
  revert h
  decide

end M256Guide
