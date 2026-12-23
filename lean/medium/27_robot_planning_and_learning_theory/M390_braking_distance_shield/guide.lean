/- Guide for M390 (A braking-distance shield for a double integrator).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P (…)` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`, and a
plain `G : Prop` is a goal the step leaves alone. A hypothesis `h` or `g` in an entry is only there to finish
the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a cart with a fuel tank, a counter with a limit).
Assumed: Lean basics.
-/
import Mathlib

namespace M390Guide

/-! The guide's own objects: a cart that still has to cover a distance, and the fuel it has. -/

/-- `left` is the distance still to cover -/
structure Cart where
  left : ℝ
  fuel : ℝ

/-- The fuel lasts for the rest of the way, at `m` units of fuel per unit of distance. -/
def Enough (m : ℝ) (c : Cart) : Prop :=
  0 ≤ c.fuel ∧ c.left ≤ c.fuel / m

/-- Drive the distance `d`, or as far as the fuel goes. -/
noncomputable def drive (m : ℝ) (c : Cart) (d : ℝ) : Cart :=
  if m * d ≤ c.fuel then ⟨c.left - d, c.fuel - m * d⟩ else ⟨c.left - c.fuel / m, 0⟩

/-! # Part R · Reference entries -/

/-! ## A structure, an `if`, and a named `∧` -/

/-! ### R1. `obtain ⟨h1, h2⟩ := h` · context: `h : A ∧ B` → `h1 : A`, `h2 : B`; opens a name like `Enough` -/
example (m : ℝ) (c : Cart) (G : Prop) (h : Enough m c) (g : 0 ≤ c.fuel → c.left ≤ c.fuel / m → G) : G := by
  obtain ⟨h1, h2⟩ := h
  exact g h1 h2

/-! ### R2. `unfold f` · goal: every `f …` → its body -/
example (m d : ℝ) (c : Cart) (P : Cart → Prop)
    (h : P (if m * d ≤ c.fuel then ⟨c.left - d, c.fuel - m * d⟩ else ⟨c.left - c.fuel / m, 0⟩)) :
    P (drive m c d) := by
  unfold drive
  exact h

/-! ### R3. `split_ifs with hc` · goal with `if` → two goals; context gains `hc`, or its negation -/
example (A : Prop) [Decidable A] (x y : ℝ) (P : ℝ → Prop) (h1 : A → P x) (h2 : ¬A → P y) :
    P (if A then x else y) := by
  split_ifs with hc
  · exact h1 hc
  · exact h2 hc

/-! ### R4. `refine ⟨h, ?_⟩` · goal `A ∧ B` → `B`, when `h : A`; sees through a name like `Enough` -/
example (m x y : ℝ) (h : 0 ≤ y) (g : x ≤ y / m) : Enough m ⟨x, y⟩ := by
  refine ⟨h, ?_⟩
  exact g

/-! ### R5. `dsimp only` · goal: a field of an explicit structure → its value -/
example (x y : ℝ) (P : ℝ → Prop) (h : P (x + y)) :
    P ((⟨x, y⟩ : Cart).left + (⟨x, y⟩ : Cart).fuel) := by
  dsimp only
  exact h

/-! ## The equation `key` -/

/-! ### R6. `field_simp` · goal: an equation with `/ d` → one without; needs `d ≠ 0` -/
example (x y d : ℝ) (hd : 0 < d) (h : x * d + y ^ 2 = d * (x + y)) : x + y ^ 2 / d = x + y := by
  field_simp
  exact h

/-! ### R7. `ring` · closes an equation between polynomials -/
example (x y : ℝ) : x * (x + 2 * y) + y ^ 2 = (x + y) ^ 2 := by
  ring

/-! ## Closing the two halves of an `∧` with one term -/

/-! ### R8. `exact ⟨h, fun _ => rfl⟩` · closes `A ∧ (B → x = x)`, when `h : A` -/
example (A B : Prop) (x : ℝ) (h : A) : A ∧ (B → x = x) := by
  exact ⟨h, fun _ => rfl⟩

/-! ### R9. `exact T hm h` · closes the goal that the theorem `T` states, given its hypotheses -/
theorem enough_left {m : ℝ} (hm : 0 < m) {c : Cart} (h : Enough m c) : c.left * m ≤ c.fuel := by
  obtain ⟨h1, h2⟩ := h
  exact (le_div_iff₀ hm).mp h2

example (m : ℝ) (c : Cart) (hm : 0 < m) (h : Enough m c) : c.left * m ≤ c.fuel := by
  exact enough_left hm h

/-! ### R10. `fun h' => absurd h' hn` · closes `A → B`, when `hn : ¬A` -/
example (A B : Prop) (hn : ¬A) : A → B := by
  exact fun h' => absurd h' hn

/-! ## Facts about every step of a run -/

/-! ### R11. `induction n with` · goal `Q n` → `Q 0`, and `Q (n + 1)` with `ih : Q n` in the context -/
example (Q : ℕ → Prop) (h0 : Q 0) (hs : ∀ n, Q n → Q (n + 1)) (n : ℕ) : Q n := by
  induction n with
  | zero => exact h0
  | succ n ih => exact hs n ih

/-! The same step with both new goals left open (`induction'` is a shorter spelling of it). -/
example (Q : ℕ → Prop) (h0 : Q 0) (hs : ∀ n, Q n → Q (n + 1)) (n : ℕ) : Q n := by
  induction' n with n ih
  exacts [h0, hs n ih]

/-! ### R12. `exact (T …).1` · closes `A`, when `T …` proves `A ∧ B` -/
example (A B : ℕ → Prop) (T : ∀ n, A n → A (n + 1) ∧ B n) (n : ℕ) (ih : A n) : A (n + 1) := by
  exact (T n ih).1

/-! ### R13. `have hd : 0 ≤ e := by positivity` · context gains the sign of `e` -/
example (m t : ℝ) (hm : 0 < m) (G : Prop) (g : 0 ≤ t ^ 2 / (3 * m) → G) : G := by
  have hd : 0 ≤ t ^ 2 / (3 * m) := by positivity
  exact g hd

/-! ### R14. `linarith` · closes a linear goal from the hypotheses; `t ^ 2 / m` counts as one unknown -/
example (x c m t : ℝ) (hp : x + t ^ 2 / m ≤ c) (hd : 0 ≤ t ^ 2 / m) : x ≤ c := by
  linarith

/-! ## A concrete state -/

/-! ### R15. `refine ⟨⟨x, y⟩, ?_, ?_⟩` · goal `∃ c : Cart, A c ∧ B c` → `A ⟨x, y⟩` and `B ⟨x, y⟩` -/
example (A B : Cart → Prop) (x y : ℝ) (h1 : A ⟨x, y⟩) (h2 : B ⟨x, y⟩) : ∃ c : Cart, A c ∧ B c := by
  refine ⟨⟨x, y⟩, ?_, ?_⟩
  exacts [h1, h2]

/-! ### R16. `norm_num [f]` · opens `f`, decides an `if` on numbers, and closes the numeric goal -/
example : (drive 2 ⟨7, 10⟩ 3).fuel = 4 := by
  norm_num [drive]

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A quantity that a step keeps in balance: R1, R2, R3, then one of the two branch proofs below
Branch 1, the fuel lasts for the distance `d`: R4, R5, `key` by R6, then R14. -/
theorem branch1 {m d : ℝ} (hm : 0 < m) {c : Cart} (h2 : c.left ≤ c.fuel / m) (hc : m * d ≤ c.fuel) :
    Enough m ⟨c.left - d, c.fuel - m * d⟩ := by
  refine ⟨sub_nonneg.mpr hc, ?_⟩
  dsimp only
  have key : (c.fuel - m * d) / m = c.fuel / m - d := by
    field_simp
  rw [key]
  linarith

/-! Branch 2, the fuel ends on the way: R4, R5, `key` by R6 and R7, then R14. -/
theorem branch2 {m : ℝ} (hm : 0 < m) {c : Cart} (h2 : c.left ≤ c.fuel / m) :
    Enough m ⟨c.left - c.fuel / m, 0⟩ := by
  refine ⟨le_refl 0, ?_⟩
  dsimp only
  have key : (0 : ℝ) / m = 0 := by
    field_simp
    ring
  rw [key]
  linarith

/-! The whole step. In one long proof, each branch would stand after its own `·`. -/
example (m d : ℝ) (hm : 0 < m) (c : Cart) (h : Enough m c) : Enough m (drive m c d) := by
  obtain ⟨h1, h2⟩ := h
  unfold drive
  split_ifs with hc
  · exact branch1 hm h2 hc
  · exact branch2 hm h2

/-- a counter that skips an addition if the result would be more than 5 -/
noncomputable def add (x y : ℝ) : ℝ := if x + y ≤ 5 then x + y else x

/-- the counter after `n` steps; step `n` tries to add `u n` -/
noncomputable def count (u : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => add (count u n) (u n)

/-! ### W2. A filter that is an `if`: R2, R3, then one term per branch (R8, R10) -/
theorem add_spec {x : ℝ} (h : x ≤ 5) (y : ℝ) : add x y ≤ 5 ∧ (x + y ≤ 5 → add x y = x + y) := by
  unfold add
  split_ifs with hx
  · exact ⟨hx, fun _ => rfl⟩
  · exact ⟨h, fun h' => absurd h' hx⟩

/-! ### W3. A bound for every step of a run, then its use at one step: R11, R12, R13, R14
The case `n + 1` on its own: -/
example (u : ℕ → ℝ) (n : ℕ) (ih : count u n ≤ 5) : count u (n + 1) ≤ 5 := by
  exact (add_spec ih (u n)).1

/-! The whole proof: -/
example (u : ℕ → ℝ) (t : ℝ) (k : ℕ) : count u k - t ^ 2 / 2 ≤ 5 := by
  have hall : ∀ n, count u n ≤ 5 := by
    intro n
    induction n with
    | zero => norm_num [count]
    | succ n ih => exact (add_spec ih (u n)).1
  have hk := hall k
  have hd : 0 ≤ t ^ 2 / 2 := by positivity
  linarith

end M390Guide
