/- Guide for M254 (A stack-height verifier for straight-line bytecode).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
The entries work on toy objects (operations `Op` on a stack of naturals, with `Op.run` and
`Op.arity`, and a fuel counter `budget`), NOT on the exercise's `Instr`, `step`, `exec` and
`verify`; every tactic behaves the same way on both.
Part W: worked combinations on the toy objects.
Assumed: Lean basics (E001–E033). Core Lean only.
-/

namespace M254Guide

/-! ## Toy objects used by the entries (not the exercise's) -/

/-- Toy operations on a stack of naturals (top = head of the list). -/
inductive Op where
  | put (k : Nat)
  | drop
  | sum2

/-- One operation; `none` when the stack is too short. -/
def Op.run : Op → List Nat → Option (List Nat)
  | .put k, xs => some (k :: xs)
  | .drop, _ :: xs => some xs
  | .sum2, a :: b :: xs => some ((a + b) :: xs)
  | _, _ => none

/-- How many stack entries the operation reads. -/
def Op.arity : Op → Nat
  | .put _ => 0
  | .drop => 1
  | .sum2 => 2

/-- Spend each cost in the list from the budget `n`; `none` as soon as one does not fit. -/
def budget : List Nat → Nat → Option Nat
  | [], n => some n
  | x :: l, n => if x ≤ n then budget l (n - x) else none

/-! # Part R · Reference entries -/

/-! ## Case analysis: which operation, which stack shape -/

/-! ### R1. `cases o` · goal list: one goal per constructor of `Op`
An argument the constructor carries gets an inaccessible name such as `k✝`. -/
example (P : Op → Prop) (h1 : ∀ k, P (.put k)) (h2 : P .drop) (h3 : P .sum2) (o : Op) : P o := by
  cases o
  exact h1 _
  exact h2
  exact h3

/-! ### R2. `rcases xs with _ | ⟨a, _ | ⟨b, xs⟩⟩` · goal list: the stack is `[]`, `[a]` or `a :: b :: xs`
The pattern is nested: `_ | ⟨a, rest⟩` splits off one element, and `rest` is split again. -/
example (P : List Nat → Prop) (h0 : P []) (h1 : ∀ a, P [a]) (h2 : ∀ a b xs, P (a :: b :: xs))
    (xs : List Nat) : P xs := by
  rcases xs with _ | ⟨a, _ | ⟨b, xs⟩⟩
  exact h0
  exact h1 a
  exact h2 a b xs

/-! ### R3. `simp [f, g] at h ⊢` · hypothesis and goal at once; closes the goal if `h` becomes `False`
Here `Op.sum2.arity` computes to `2` and `[a].length` to `1`, so `h` says `2 ≤ 1`. -/
example (a : Nat) (G : Prop) (h : Op.sum2.arity ≤ [a].length) : G := by
  simp [Op.arity] at h ⊢

/-! ### R4. `simp [f] at h` on `h : f … = some ys` · context: `some t = some ys` becomes `t = ys`
When the arm is `none` instead, `h` becomes `False` and the goal closes (W1). -/
example (a b : Nat) (xs ys : List Nat) (P : List Nat → Prop) (k : (a + b) :: xs = ys → P ys)
    (h : Op.sum2.run (a :: b :: xs) = some ys) : P ys := by
  simp [Op.run] at h
  exact k h

/-! ### R5. `subst h` · `h : t = ys` with `ys` a local variable: `ys` is replaced by `t` everywhere -/
example (t ys : List Nat) (P : List Nat → Prop) (k : P t) (h : t = ys) : P ys := by
  subst h
  exact k

/-! ## Induction that generalizes a variable -/

/-! ### R6. `induction l generalizing n with` · goal list; each IH holds for EVERY `n`
`generalizing n` also moves the hypothesis `h` (it mentions `n`) into the IH as a premise:
`ih : ∀ (n : Nat), R n → Q l n`. Apply it to any value: `ih m hm`. -/
example (Q : List Nat → Nat → Prop) (R : Nat → Prop) (hQ : ∀ l n, Q l n) (l : List Nat) (n : Nat)
    (h : R n) : Q l n := by
  induction l generalizing n with
  | nil => ?_
  | cons x l ih => ?_
  all_goals exact hQ _ _

/-! ## Unfolding inside a hypothesis -/

/-! ### R7. `simp only [f] at h` · context: `f` on a constructor inside `h` → that arm of `f` -/
example (x : Nat) (l : List Nat) (n m : Nat) (h : budget (x :: l) n = some m) (Q : Prop)
    (k : (if x ≤ n then budget l (n - x) else none) = some m → Q) : Q := by
  simp only [budget] at h
  exact k h

/-! ### R8. `simp only [Option.some.injEq] at h` · context: `some a = some b` → `a = b` -/
example (a b : Nat) (h : some a = some b) (Q : Prop) (k : a = b → Q) : Q := by
  simp only [Option.some.injEq] at h
  exact k h

/-! ### R9. `exact ⟨w, rfl, h⟩` · closes `∃ k, A k ∧ B k` with witness `w`
`rfl` proves `A w` when it holds by computation: `budget [] n` IS `some n`. -/
example (n m : Nat) (h : n = m) : ∃ k, budget [] k = some k ∧ k = m := by
  exact ⟨n, rfl, h⟩

/-! ### R10. `split at h` · goal list: `h : (if c then a else b) = …` → one goal per branch
Each goal gets the branch condition as an inaccessible hypothesis `h✝ : c` / `h✝ : ¬c`.
Write `next hc => …` to work on the next goal with that hypothesis named `hc`. -/
example (c : Prop) [Decidable c] (a b : Option Nat) (m : Nat) (h : (if c then a else b) = some m)
    (Q : Prop) (k1 : c → a = some m → Q) (k2 : ¬c → b = some m → Q) : Q := by
  split at h
  next hc => exact k1 hc h
  next hc => exact k2 hc h

/-! ### R11. `obtain ⟨x, h1, h2⟩ := e n hn` · context: an `∃ x, A x ∧ B x` → witness and two facts
`e n hn` is a lemma (or an IH) applied to its arguments; its conclusion is the `∃`. -/
example (A B R : Nat → Prop) (Q : Prop) (n : Nat) (hn : R n) (e : ∀ n, R n → ∃ x, A x ∧ B x)
    (k : ∀ x, A x → B x → Q) : Q := by
  obtain ⟨x, h1, h2⟩ := e n hn
  exact k x h1 h2

/-! ### R12. `rw [← e] at h` · context: with `e : xs.length = t`, `t` → `xs.length` inside `h` -/
example (l xs : List Nat) (t m : Nat) (e : xs.length = t) (h : budget l t = some m) (Q : Prop)
    (k : budget l xs.length = some m → Q) : Q := by
  rw [← e] at h
  exact k h

/-! ## `Option.bind`, and an impossible `none = some m` -/

/-! ### R13. `Option.bind_some` · `(some a).bind f = f a` · goal -/
example (a : Nat) (f : Nat → Option Nat) (P : Option Nat → Prop) (k : P (f a)) :
    P ((some a).bind f) := by
  rw [Option.bind_some]
  exact k

/-! ### R14. `contradiction` · closes the goal when a hypothesis is impossible, e.g. `none = some m` -/
example (m : Nat) (Q : Prop) (h : none = some m) : Q := by
  contradiction

/-! ### R15. `Option.bind_eq_some_iff` · `x.bind f = some b ↔ ∃ a, x = some a ∧ f a = some b` · context -/
example (x : Option Nat) (f : Nat → Option Nat) (b : Nat) (h : x.bind f = some b) (Q : Prop)
    (k : (∃ a, x = some a ∧ f a = some b) → Q) : Q := by
  rw [Option.bind_eq_some_iff] at h
  exact k h

/-! ## Unfolding in the goal -/

/-! ### R16. `simp only [f, if_pos hc]` · goal: unfold `f`, then pick the `then` branch
`if_pos hc` (`hc : c`) rewrites `if c then t else e` to `t`. -/
example (x : Nat) (l : List Nat) (n : Nat) (hx : x ≤ n) (P : Option Nat → Prop)
    (k : P (budget l (n - x))) : P (budget (x :: l) n) := by
  simp only [budget, if_pos hx]
  exact k

/-! # Part W · Worked combinations on the toy objects (not the exercise's) -/

/-! ### W1. A fact about every operation and every stack shape: R1, R2, R4, R5, then `simp` -/
example (o : Op) (xs ys : List Nat) (h : o.run xs = some ys) : ys.length ≤ xs.length + 1 := by
  cases o <;> rcases xs with _ | ⟨a, _ | ⟨b, xs⟩⟩ <;> simp [Op.run] at h <;> subst h <;> simp

/-! ### W2. Enough stack means `run` succeeds: R1, R2, R3 (the goal is an `∃`) -/
example (o : Op) (xs : List Nat) (h : o.arity ≤ xs.length) : ∃ ys, o.run xs = some ys := by
  cases o <;> rcases xs with _ | ⟨a, _ | ⟨b, xs⟩⟩ <;> simp [Op.run, Op.arity] at h ⊢

/-! ### W3. A successful `budget` step: R7, R10, R14 -/
example (x : Nat) (l : List Nat) (n m : Nat) (h : budget (x :: l) n = some m) : x ≤ n := by
  simp only [budget] at h
  split at h
  next hx => exact hx
  next hx => contradiction

/-! ### W4. Taking a `bind` apart: R15, R11 -/
example (x : Option Nat) (f : Nat → Option Nat) (b : Nat) (R : Nat → Prop)
    (hf : ∀ a, f a = some b → R a) (h : x.bind f = some b) : ∃ a, x = some a ∧ R a := by
  rw [Option.bind_eq_some_iff] at h
  obtain ⟨a, h1, h2⟩ := h
  exact ⟨a, h1, hf a h2⟩

end M254Guide
