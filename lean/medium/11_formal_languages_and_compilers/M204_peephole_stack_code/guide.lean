/- Guide for M204 (Peephole optimisation of stack code is a refinement).
Part R: one reference entry per tactic or lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example, unless the entry is about `h`.
The entries run on toy objects (NOT the exercise's): `squash` on lists of numbers, the running sum
`addAll`, and a counter machine `walk` with the commands `up` and `down`.
Part W: worked combinations on the toy objects.
Assumed: Lean basics (E001–E033). Core Lean only, no Mathlib.
-/

namespace M204Guide

/-! ## The toy objects (not the exercise's) -/

/-- Two neighbouring zeros become one, in one pass from the left. -/
def squash : List Nat → List Nat
  | 0 :: 0 :: l => 0 :: squash l
  | n :: l => n :: squash l
  | [] => []

/-- `addAll l acc` adds the numbers in `l` to `acc`, one at a time. -/
def addAll : List Nat → Nat → Nat
  | [], acc => acc
  | n :: l, acc => addAll l (acc + n)

/-- Commands of a counter machine. -/
inductive Cmd where
  | up
  | down

/-- Run commands from the counter value `n`; `none` means `down` was tried at 0. -/
def walk : List Cmd → Nat → Option Nat
  | [], n => some n
  | .up :: c, n => walk c (n + 1)
  | .down :: c, n + 1 => walk c n
  | .down :: _, 0 => none

/-! # Part R · Reference entries -/

/-! ## Induction along a function -/

/-! ### R1. `fun_induction f l generalizing b` · goal list: one goal per equation of `f`
In each goal `f l` is already replaced by that equation's right side, and there is an IH for every
recursive call. `generalizing b` makes the IH hold for every `b`. In the example, `‹_›` means "the
hypothesis in the context whose type is the one expected here" (the unnamed IH, shown as
`ih1✝`). -/
example (P : List Nat → Nat → Prop)
    (h1 : ∀ l, (∀ b, P (squash l) b) → ∀ b, P (0 :: squash l) b)
    (h2 : ∀ n l, (∀ b, P (squash l) b) → ∀ b, P (n :: squash l) b)
    (h3 : ∀ b, P [] b) (l : List Nat) (b : Nat) : P (squash l) b := by
  fun_induction squash l generalizing b
  · exact h1 _ ‹_› b
  · exact h2 _ _ ‹_› b
  · exact h3 b

/-! ### R2. `fun_induction … with | case1 l ih => … | case2 n l hne ih => …` · context: you choose names
The order is: the variables of the equation, then one hypothesis (`hne`) per earlier equation that
could have matched but did not, then the IH. `h : Q b` mentions the generalised `b`, so it becomes
a premise of `ih`.
Here `=> ?_` keeps each case open for viewing; in the exercise the case's proof goes there. -/
example (P : List Nat → Nat → Prop) (Q : Nat → Prop)
    (h1 : ∀ l b, P (0 :: squash l) b)
    (h2 : ∀ n l, (∀ b, Q b → P (squash l) b) → ∀ b, Q b → P (n :: squash l) b)
    (h3 : ∀ b, P [] b) (l : List Nat) (b : Nat) (h : Q b) : P (squash l) b := by
  fun_induction squash l generalizing b with
    | case1 l ih => ?_
    | case2 n l hne ih => ?_
    | case3 => ?_
  · exact h1 l b
  · exact h2 n l ih b h
  · exact h3 b

/-! ## Running a partial function -/

/-! ### R3. `simp only [f] at h ⊢` · context and goal: each `f …` whose equation is known takes its steps
`at h` changes only `h`; `at h ⊢` changes `h` and the goal. `⊢` is typed `\|-`. -/
example (c : List Cmd) (n r : Nat) (k : walk c (n + 1) = some r → walk c n = some r)
    (h : walk (.up :: c) n = some r) : walk (.down :: c) (n + 1) = some r := by
  simp only [walk] at h ⊢
  exact k h

/-! ### R4. `rcases l with _ | ⟨x, l⟩` · goal list: `l` empty, or `l` with a first element `x`
The new tail may reuse the name `l`. Hypotheses that mention `l` are updated too. -/
example {α : Type} (P : List α → Prop) (h0 : P []) (h1 : ∀ x l, P (x :: l)) (l : List α) : P l := by
  rcases l with _ | ⟨x, l⟩
  · exact h0
  · exact h1 x l

/-! ### R5. `rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩` · goal list: no element, exactly one, at least two
R4's pattern used again in the place of the tail. -/
example {α : Type} (P : List α → Prop) (h0 : P []) (h1 : ∀ x, P [x])
    (h2 : ∀ x y l, P (x :: y :: l)) (l : List α) : P l := by
  rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩
  · exact h0
  · exact h1 x
  · exact h2 x y l

/-! ### R6. `cases h` with `h : none = some r` · closes the goal, whatever it is
`none` and `some r` are different constructors of `Option`, so `h` has no possible proof. -/
example {α : Type} (r : α) (G : Prop) (h : none = some r) : G := by
  cases h

/-! ### R7. `rw [Int.add_zero] at h` · `a + 0 = a` · context: `h` changes, the goal does not -/
example (a : Int) (P : Int → Prop) (h : P (a + 0)) : P a := by
  rw [Int.add_zero] at h
  exact h

/-! ### R8. `rw [Int.mul_one] at h` · `a * 1 = a` · context: `h` changes, the goal does not -/
example (a : Int) (P : Int → Prop) (h : P (a * 1)) : P a := by
  rw [Int.mul_one] at h
  exact h

/-! ### R9. `exact ih _ h` · closes the goal with a generalised IH
`ih` holds for every `b` with `Q b`. Lean finds the `b` (the `_`) by matching `h` and the goal. -/
example {β : Type} (P Q : β → Prop) (b : β) (ih : ∀ b, Q b → P b) (h : Q b) : P b := by
  exact ih _ h

/-! ### R10. `cases i with | up => … | down => …` · goal list: one goal per constructor of `i`'s type
A constructor with an argument names it: `| push n => …`. As in R2, `=> ?_` keeps each case open for
viewing; in the exercise the case's proof goes there (as in W2). -/
example (P : Cmd → Prop) (h1 : P .up) (h2 : P .down) (i : Cmd) : P i := by
  cases i with
    | up => ?_
    | down => ?_
  · exact h1
  · exact h2

/-! ## Giving a counterexample -/

/-! ### R11. `refine ⟨a, b, ?_⟩` · goal: `∃ x y, Q x y` → `Q a b`
One entry per `∃`, then the proof. As a complete term: `⟨a, b, proof⟩`. -/
example {α β : Type} (Q : α → β → Prop) (a : α) (b : β) (h : Q a b) : ∃ x y, Q x y := by
  refine ⟨a, b, ?_⟩
  exact h

/-! ### R12. `decide` · closes a concrete `≠` between results that Lean can compute and compare
Here the results have type `Option Nat`. -/
example : walk [.down, .up] 0 ≠ walk [.up, .down] 0 := by
  decide

/-! # Part W · Worked combinations (toy objects, not the exercise's) -/

/-! ### W1. Induction along `squash` with the accumulator generalised: R1, R2, R3 (goal only)
`squash` drops only zeros, so the sum stays the same from every starting value. `simp only` also closes
case3, where both sides are `addAll [] acc`. -/
theorem addAll_squash (l : List Nat) (acc : Nat) : addAll (squash l) acc = addAll l acc := by
  fun_induction squash l generalizing acc with
    | case1 l ih => ?_
    | case2 n l hne ih => ?_
    | case3 => ?_
  all_goals simp only [addAll]
  · exact ih _
  · exact ih _

/-! ### W2. A run that may fail: R10, then R4's idea on a number, R3, R6, R9
If the commands succeed from `n`, they succeed from `n + 1`, one higher. `down` cannot take a step
until Lean knows whether the counter is 0, so split on it only there. -/
theorem walk_succ (c : List Cmd) (n r : Nat) (h : walk c n = some r) :
    walk c (n + 1) = some (r + 1) := by
  induction c generalizing n with
  | nil =>
    cases h
    rfl
  | cons i c ih =>
    cases i with
    | up =>
      simp only [walk] at h ⊢
      exact ih _ h
    | down =>
      rcases n with _ | n
      · simp only [walk] at h
        cases h
      · simp only [walk] at h ⊢
        exact ih _ h

/-! ### W3. A false general claim, refuted by one example: R11, R12 -/
example : ∃ l acc, addAll l acc ≠ acc :=
  ⟨[3], 0, by decide⟩

end M204Guide
