/- Guide for M314 (A cache-sized stride thrashes a direct-mapped cache).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's.
Assumed: Lean basics.
-/
import Mathlib

namespace M314Guide

/-! # Part R · Reference entries -/

/-! ## Address arithmetic: whole lines and whole sets -/

/-- A placeholder definition for R1: the pair index of a word. -/
def pairOf (x : ℕ) : ℕ := x / 2

/-! ### R1. `unfold d` · goal: every `d …` → the body of `d` -/
example (x : ℕ) (P : ℕ → Prop) (h : P (x / 2)) : P (pairOf x) := by
  unfold pairOf
  exact h

/-! ### R2. `Nat.add_mul_div_right` · `0 < z → (x + y * z) / z = x / z + y` · goal
`y` whole blocks of size `z` come out of the quotient. The product must read `y * z`. -/
example (x y z : ℕ) (hz : 0 < z) (P : ℕ → Prop) (h : P (x / z + y)) : P ((x + y * z) / z) := by
  rw [Nat.add_mul_div_right x y hz]
  exact h

/-! ### R3. `Nat.add_mod_right` · `(x + z) % z = x % z` · goal -/
example (x z : ℕ) (P : ℕ → Prop) (h : P (x % z)) : P ((x + z) % z) := by
  rw [Nat.add_mod_right]
  exact h

/-! ### R4. `Nat.add_div_right` · `0 < z → (x + z) / z = x / z + 1` · goal -/
example (x z : ℕ) (hz : 0 < z) (P : ℕ → Prop) (h : P (x / z + 1)) : P ((x + z) / z) := by
  rw [Nat.add_div_right _ hz]
  exact h

/-! ## Induction over a changing state -/

/-! ### R5. `obtain ⟨h1, h2⟩ := t` · context gains both halves of `t : A ∧ B`
`t` can be an earlier theorem applied to its arguments: `obtain ⟨h1, h2⟩ := thm x y hx`. -/
example (A B G : Prop) (t : A ∧ B) (g : A → B → G) : G := by
  obtain ⟨h1, h2⟩ := t
  exact g h1 h2

/-! ### R6. `induction m with` on a goal `∀ c, I c → Q m c` · goal list: `zero`, `succ`
Because `∀ c` is still in the goal, `ih` holds for EVERY state `c`, not one fixed state. -/
example (I : (ℕ → ℕ) → Prop) (Q : ℕ → (ℕ → ℕ) → Prop) (h0 : ∀ c, I c → Q 0 c)
    (hs : ∀ m, (∀ c, I c → Q m c) → ∀ c, I c → Q (m + 1) c) :
    ∀ m (c : ℕ → ℕ), I c → Q m c := by
  intro m
  induction m with
  | zero => ?_
  | succ m ih => ?_
  · exact h0
  · exact hs m ih

/-! ### R7. `simp only [f, g]` on recursive definitions · goal: one equation per matching call
`twice x (m + 1)` matches the `n + 1` line of `twice`; `count (y :: σ)` matches the `::` line. -/

/-- A placeholder trace: `x` twice, `m` times. -/
def twice (x : ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => x :: x :: twice x n

/-- A placeholder counter: the number of zeros in a list. -/
def count : List ℕ → ℕ
  | [] => 0
  | y :: σ => (if y = 0 then 1 else 0) + count σ

example (x m : ℕ) (P : ℕ → Prop)
    (h : P ((if x = 0 then 1 else 0) + ((if x = 0 then 1 else 0) + count (twice x m)))) :
    P (count (twice x (m + 1))) := by
  simp only [twice, count]
  exact h

/-! ### R8. `if_neg` · `¬p → (if p then x else y) = y` · goal (and `if_pos` for `p`)
`c ≠ d` is `¬(c = d)`, so a hypothesis `hc : c ≠ d` fits `if_neg` directly. -/
example (p : Prop) [Decidable p] (x y : ℕ) (hp : ¬p) (P : ℕ → Prop) (h : P y) :
    P (if p then x else y) := by
  rw [if_neg hp]
  exact h

/-! ### R9. `Function.update_self` · `Function.update f k v k = v` · goal
`Function.update f k v` is `f` with the value at `k` replaced by `v`; read at `k`, it gives `v`. -/
example {β : Type} (f : ℕ → β) (k : ℕ) (v : β) (P : β → Prop) (h : P v) :
    P (Function.update f k v k) := by
  rw [Function.update_self]
  exact h

/-! ### R10. `rw [ih _ (by simp)]` · goal: use an `ih : ∀ c, I c → Q c = r` at a new state
`_` is the state found in the goal; `(by simp)` proves `I` of it on the spot. -/
example (Q : (ℕ → Option ℕ) → ℕ) (f : ℕ → Option ℕ) (k t : ℕ)
    (ih : ∀ c : ℕ → Option ℕ, c k ≠ some t → Q c = 0) (P : ℕ → Prop) (h : P 0) :
    P (Q (Function.update f k (some (t + 1)))) := by
  rw [ih _ (by simp)]
  exact h

/-! ### R11. `simp` on `Option` · `some x = some y` → `x = y`; `none ≠ some y`; `x + 1 ≠ x`
So `if some x = some (x + 1) then … else b` becomes `b`, and `(fun _ => none) k ≠ some t` closes. -/
example (x a b : ℕ) (P : ℕ → Prop) (h : P b) : P (if some x = some (x + 1) then a else b) := by
  simp
  exact h

example (k t : ℕ) : (fun _ : ℕ => (none : Option ℕ)) k ≠ some t := by simp

/-! ### R12. `omega` · closes linear arithmetic over `ℕ` and `ℤ`, including a false hypothesis -/
example (m : ℕ) : 1 + (1 + 2 * m) = 2 * (m + 1) := by omega

example (G : Prop) (h : 0 < 0) : G := by omega

/-! ### R13. `rcases n with _ | m` · goal list: one goal for `n = 0`, one for `n = m + 1` -/
example (P : ℕ → Prop) (h0 : P 0) (hs : ∀ m, P (m + 1)) (n : ℕ) : P n := by
  rcases n with _ | m
  exacts [h0, hs m]

/-! ## Lists with a variable in them -/

/-! ### R14. `simp` decides `∈` in a literal list · `x ∈ [x + 2, x]` → `True`, `x + 2 ∈ [x]` → `False`
It compares the entries one by one and knows `x + 2 ≠ x`. -/
example (x a b c d : ℕ) (P : ℕ → ℕ → Prop) (h : P a d) :
    P (if x ∈ [x + 2, x] then a else b) (if x + 2 ∈ [x] then c else d) := by
  simp
  exact h

/-! ### R15. `simp` runs `List.erase` and `List.take` on a literal list
`[x + 2, x].erase x` drops the first `x` (skipping `x + 2 ≠ x`); `take 2` keeps two entries. -/
example (x : ℕ) (P : List ℕ → Prop) (h : P [x, x + 2]) :
    P ((x :: [x + 2, x].erase x).take 2) := by
  simp
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-- A placeholder simulator for W1 and W2: a running total `acc` that each request adds to. -/
def total : ℕ → List ℕ → ℕ
  | acc, [] => acc
  | acc, y :: σ => total (acc + y) σ

/-! ### W1. A concrete run: `decide` evaluates a simulator on fixed numbers -/
example : total 0 (twice 3 2) = 12 := by decide

/-! ### W2. Generalize the state, then induct: R6, R7, R10, R12
The state `acc` changes at every request, so the claim is stated for every `acc`. Inducting on
`total 0 (twice 1 m) = 2 * m` directly would give an `ih` about `acc = 0` only, which is useless. -/
example (m : ℕ) : total 0 (twice 1 m) = 2 * m := by
  have key : ∀ m acc, total acc (twice 1 m) = acc + 2 * m := by
    intro m
    induction m with
    | zero => intro acc; rfl
    | succ m ih =>
      intro acc
      simp only [twice, total]
      rw [ih _]
      omega
  rw [key m 0]
  omega

/-! ### W3. Read a function after two updates at the same key: R9, then R11 -/
example (f : ℕ → Option ℕ) (k t : ℕ) :
    Function.update (Function.update f k (some t)) k (some (t + 1)) k ≠ some t := by
  rw [Function.update_self]
  simp

end M314Guide
