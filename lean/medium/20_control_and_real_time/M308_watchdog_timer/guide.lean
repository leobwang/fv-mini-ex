/- Guide for M308 (A watchdog timer fires exactly after W missed kicks).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`G` stands for "the rest of your goal": the step changes only the part shown inside `G (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (games won, a row of lamps).
Assumed: Lean basics.
-/
import Mathlib

namespace M308Guide

/-! # Part R · Reference entries -/

/-! ## Opening definitions and starting the induction -/

/-! ### R1. `unfold D` · goal: the name `D` and its arguments → its body -/
def enough (m x : ℕ) : Prop := m ≤ x + 2
example (m x : ℕ) (A : Prop) (h : m ≤ x + 2 ↔ A) : enough m x ↔ A := by
  unfold enough
  exact h

/-! ### R2. `induction n generalizing m with` · goal → two goals; the hypothesis `ih` holds for every `m`
Written with `?_`, both cases show up as goals; in a proof you put the tactics after each `=>`. -/
example (Q : ℕ → ℕ → Prop) (h0 : ∀ m, Q m 0) (h1 : ∀ n, (∀ m, Q m n) → ∀ m, Q m (n + 1))
    (m n : ℕ) : Q m n := by
  induction n generalizing m with | zero => ?_ | succ n ih => ?_
  · exact h0 m
  · exact h1 n ih m

/-! ### R3. `rw [f]` for a recursive `f` · goal: `f … (n + 1)` → the right side of that equation -/
def wins (won : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => if won n then wins won n + 1 else wins won n
example (won : ℕ → Bool) (n : ℕ) (G : ℕ → Prop)
    (h : G (if won n then wins won n + 1 else wins won n)) : G (wins won (n + 1)) := by
  rw [wins]
  exact h

/-! ## Splitting the goal -/

/-! ### R4. `split_ifs with hb` · goal with an `if` → one goal per branch; context gains `hb` -/
example (b : Bool) (x y : ℕ) (G : ℕ → Prop) (hx : G x) (hy : G y) : G (if b then x else y) := by
  split_ifs with hb
  · exact hx
  · exact hy

/-! ### R5. `rw [Bool.not_eq_true] at hb` · context: `¬b = true` → `b = false` -/
example (b : Bool) (A : Prop) (h : b = false → A) (hb : ¬b = true) : A := by
  rw [Bool.not_eq_true] at hb
  exact h hb

/-! ### R6. `constructor` on `↔` · goal → two goals, one per direction -/
example (A B : Prop) (h1 : A → B) (h2 : B → A) : A ↔ B := by
  constructor
  · exact h1
  · exact h2

/-! ### R7. `refine ⟨by omega, ?_⟩` on `∧` · goal: `A ∧ B` → `B`; `omega` proves `A` on the spot -/
example (a b : ℕ) (B : Prop) (hab : a < b) (h : B) : a ≤ b ∧ B := by
  refine ⟨by omega, ?_⟩
  exact h

/-! ### R8. `by_cases hx : x = y` · goal → two goals; context gains `x = y` or `¬x = y` -/
example (x y : ℕ) (A : Prop) (h1 : x = y → A) (h2 : ¬x = y → A) : A := by
  by_cases hx : x = y
  · exact h1 hx
  · exact h2 hx

/-! ### R9. `subst hx` with `hx : x = y` · context loses `y` and `hx`; `y` → `x` everywhere -/
example (x y : ℕ) (Q : ℕ → Prop) (hy : Q y) (hx : x = y) : Q x := by
  subst hx
  exact hy

/-! ## Moving things into the context -/

/-! ### R10. `intro`, `rintro ⟨h1, h2⟩` · goal loses a hypothesis or a variable, context gains it -/
example (Q : ℕ → Prop) (a : ℕ) (h : ∀ i, a ≤ i → Q i) : ∀ i, a ≤ i → Q i := by
  intro i hi
  exact h i hi

example (A B D : Prop) (h : A → B → D) : A ∧ B → D := by
  rintro ⟨h1, h2⟩
  exact h h1 h2

/-- `¬A` means `A → False`, so `intro` works on it too. -/
example (A : Prop) (h : A → False) : ¬A := by
  intro ha
  exact h ha

/-! ### R11. `obtain ⟨h1, h2⟩ := (e m).mp ha` · context gains the parts of `B m ∧ D m`
`(e m).mp` is the direction `→` of `e m`, and `(e m).mpr` the direction `←`. -/
example (A B D : ℕ → Prop) (E : Prop) (e : ∀ m, A m ↔ B m ∧ D m) (m : ℕ) (ha : A m)
    (h : B m → D m → E) : E := by
  obtain ⟨h1, h2⟩ := (e m).mp ha
  exact h h1 h2

example (A B D : ℕ → Prop) (E : Prop) (e : ∀ m, A m ↔ B m ∧ D m) (m : ℕ) (hb : B m) (hd : D m)
    (h : A m → E) : E := by
  have h3 := (e m).mpr ⟨hb, hd⟩
  exact h h3

/-! ### R12. `have h3 := hall j (by omega) (by omega)` · context gains the fact for one index `j` -/
example (Q : ℕ → Prop) (A : Prop) (a j : ℕ) (hall : ∀ i, a - 3 ≤ i → i < a + 1 → Q i)
    (h1 : a < j + 2) (h2 : j ≤ a) (h : Q j → A) : A := by
  have h3 := hall j (by omega) (by omega)
  exact h h3

/-! ## Closing a goal -/

/-! ### R13. `omega` · closes linear facts over `ℕ` and `ℤ`; knows that `a - b` stops at 0 in `ℕ` -/
example (a b i : ℕ) (h1 : a + 1 - b ≤ i) (h2 : i < a) : a - (b - 1) ≤ i := by
  omega

/-- It also closes any goal when the number facts in the context contradict each other. -/
example (Q : ℕ → Prop) (a i : ℕ) (h1 : a - 0 ≤ i) (h2 : i < a) : Q i := by
  omega

/-! ### R14. `simp [hb] at h3` · context: `h3` becomes `False`, which closes the goal -/
example (b : Bool) (A : Prop) (hb : b = true) (h3 : b = false) : A := by
  simp [hb] at h3

/-! ## Using one theorem inside another -/

/-! ### R15. `rw [e]`, `rw [e] at ha` with `e : ∀ m, A m ↔ B m` · goal or context: `A m` → `B m` -/
example (A B : ℕ → Prop) (e : ∀ m, A m ↔ B m) (m : ℕ) (h : B m) : A m := by
  rw [e]
  exact h

example (A B : ℕ → Prop) (D : Prop) (e : ∀ m, A m ↔ B m) (m : ℕ) (ha : A m) (h : B m → D) : D := by
  rw [e] at ha
  exact h ha

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. `ih` at another value: you cannot win more games than you play (R2, R3, R4, R13)
`split_ifs at h` splits an `if` inside a hypothesis. -/
example (won : ℕ → Bool) (m n : ℕ) (h : m ≤ wins won n) : m ≤ n := by
  induction n generalizing m with | zero => ?_ | succ n ih => ?_
  · rw [wins] at h
    exact h
  rw [wins] at h
  split_ifs at h with hb
  case neg => exact Nat.le_succ_of_le (ih m h)
  have h1 := ih (m - 1) (by omega)
  omega

/-! ### W2. A range of indices with one more element: the last one, or an earlier one (R10, R8, R9, R12) -/
example (lamp : ℕ → Bool) (a n : ℕ) (h : ∀ i, a ≤ i → i < n → lamp i = true) (hn : lamp n = true) :
    ∀ i, a ≤ i → i < n + 1 → lamp i = true := by
  intro i h1 h2
  by_cases hi : i = n
  · subst hi
    exact hn
  · exact h i h1 (by omega)

/-! ### W3. One index refutes a statement about a whole range (R10, R12, R14) -/
example (lamp : ℕ → Bool) (h5 : lamp 5 = false) : ¬ ∀ i, 2 ≤ i → i < 9 → lamp i = true := by
  intro h
  have h1 := h 5 (by omega) (by omega)
  simp [h5] at h1

end M308Guide
