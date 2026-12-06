/- Guide for M288 (No-arbitrage band for the futures basis with a borrow/lend spread).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
The guide's own objects, which are NOT the exercise's:
  `tilt k c`         a penalised balance: a balance `c ≥ 0` counts as it is, a negative balance
                     counts `k` times (`if 0 ≤ c then c else k * c`);
  `bet s t`          a bet that returns its stake `t` and adds the penalised balance `tilt 3 s`;
  `Lucky g`          the gain function `g : ℝ → ℝ` is never negative on `t ≥ 0` and positive at
                     some `t ≥ 0`.
Part W: worked combinations on these objects.
Assumed: Lean basics (E001–E033) and M277/M281 (`by_contra`, `not_le`, `apply` on a "no portfolio
works" hypothesis, `refine` and `rintro` through a definition, `nlinarith`, `linarith [hdom ω]`).
-/
import Mathlib

namespace M288Guide

/-- A guide-only penalised balance: `c ≥ 0` counts as `c`, a negative `c` counts `k` times. -/
noncomputable def tilt (k c : ℝ) : ℝ := if 0 ≤ c then c else k * c

/-- A guide-only bet: it returns the stake `t` and adds the penalised balance `tilt 3 s`. -/
noncomputable def bet (s t : ℝ) : ℝ := t - t + tilt 3 s

/-- A guide-only predicate: the gain `g t` is never negative for `t ≥ 0`, and positive at some
`t ≥ 0`. -/
def Lucky (g : ℝ → ℝ) : Prop := (∀ t, 0 ≤ t → 0 ≤ g t) ∧ ∃ t, 0 ≤ t ∧ 0 < g t

/-! # Part R · Reference entries -/

/-! ## An `↔`: two directions -/

/-! ### R1. `constructor` on `A ↔ B` · goal list: `A ↔ B` → `A → B` (case `mp`), `B → A` (`mpr`) -/
example (A B : Prop) (hab : A → B) (hba : B → A) : A ↔ B := by
  constructor
  exacts [hab, hba]

/-! ### R2. `intro h` · goal `A → B` → context gains `h : A`, goal `B`
For a goal `∀ t, Q t`, `intro t` puts a new `t` in the context. -/
example (A B : Prop) (hab : A → B) : A → B := by
  intro h
  exact hab h

/-! ## An `if` in a definition -/

/-! ### R3. `rw [tilt]` · goal: the defined name applied to arguments → its body
`rw` with the name of a `def` unfolds one occurrence, with the arguments substituted. Several names
in one `rw [d₁, d₂]` unfold one after the other. -/
example (k c : ℝ) (P : ℝ → Prop) (h : P (if 0 ≤ c then c else k * c)) : P (tilt k c) := by
  rw [tilt]
  exact h

/-! ### R4. `if_pos` · `c → (if c then a else b) = a` · goal: the `if` → its `then` branch
Write `rw [if_pos hc]`, or `rw [if_pos (by linarith)]` to prove the condition on the spot. -/
example {α : Type} (c : Prop) [Decidable c] (a b : α) (P : α → Prop) (hc : c) (h : P a) :
    P (if c then a else b) := by
  rw [if_pos hc]
  exact h

/-! ### R5. `if_neg` · `¬c → (if c then a else b) = b` · goal: the `if` → its `else` branch -/
example {α : Type} (c : Prop) [Decidable c] (a b : α) (P : α → Prop) (hc : ¬c) (h : P b) :
    P (if c then a else b) := by
  rw [if_neg hc]
  exact h

/-! ## Contradiction: building an arbitrage -/

/-! ### R6. `by_contra h` · goal `G` → context gains `h : ¬G`, goal `False` -/
example (G : Prop) (hG : ¬¬G) : G := by
  by_contra h
  exact hG h

/-! ### R7. `rw [not_le] at h` · context: `h : ¬a ≤ b` → `h : b < a`
`not_le : ¬a ≤ b ↔ b < a`. Only for readability: `linarith` reads `¬a ≤ b` as it is. -/
example (a b : ℝ) (h : ¬a ≤ b) : b < a := by
  rw [not_le] at h
  exact h

/-! ### R8. `apply hno` · goal `False` → goal `Q`, when `hno : ¬Q`
`¬Q` is `Q → False`, so `apply` leaves `Q` to prove. -/
example (Q : Prop) (hno : ¬Q) (hq : Q) : False := by
  apply hno
  exact hq

/-! ### R9. `refine ⟨a, b, fun t ht => ?_, s, hs, ?_⟩` · goal
`∃ x y, (∀ t, 0 ≤ t → A x y t) ∧ ∃ t, 0 ≤ t ∧ B x y t` → two goals: `A a b t` for a new `t` with
`ht : 0 ≤ t`, and `B a b s`. The anonymous constructor `⟨…⟩` fills the two `∃`s, the `∧`s and the
inner `∃` in one go; `refine` sees through a `def` whose body has this shape (W1). -/
example (A B : ℝ → ℝ → ℝ → Prop) (a b s : ℝ) (hs : 0 ≤ s) (hA : ∀ t, A a b t) (hB : B a b s) :
    ∃ x y, (∀ t, 0 ≤ t → A x y t) ∧ ∃ t, 0 ≤ t ∧ B x y t := by
  refine ⟨a, b, fun t ht => ?_, s, hs, ?_⟩
  exacts [hA t, hB]

/-! ### R10. `linarith` · closes a goal `<`, `≤`, `=`, `¬ … ≤ …` or `False` that follows linearly
from the hypotheses. It treats a product of two unknowns as one unknown, and it never instantiates a
`∀` (R14). Products of a number and an unknown are fine. -/
example (a b c : ℝ) (h1 : a < b) (h2 : b ≤ 2 * c) : ¬2 * c ≤ a := by
  linarith

/-! ## Naming many hypotheses at once -/

/-! ### R11. `rintro ⟨h₁, h₂⟩ ⟨x, y, hA, t, ht, hB⟩` · goal `A ∧ B → ¬∃ x y, C x y ∧ ∃ t, …` →
goal `False` with every part named. `¬X` is `X → False`, so the second pattern takes `X` apart.
`rintro` sees through `def`s whose bodies have this shape. -/
example (A B : Prop) (C : ℝ → ℝ → Prop) (D : ℝ → ℝ → ℝ → Prop)
    (hE : ∀ x y t, C x y → 0 ≤ t → D x y t → False) :
    A ∧ B → ¬∃ x y, C x y ∧ ∃ t, 0 ≤ t ∧ D x y t := by
  rintro ⟨h₁, h₂⟩ ⟨x, y, hA, t, ht, hB⟩
  exact hE x y t hA ht hB

/-! ## Inequalities with products -/

/-! ### R12. `split_ifs with h` · goal containing `if c then a else b` → two goals: `pos` with
`h : c` and the `then` branch, `neg` with `h : ¬c` and the `else` branch -/
example {α : Type} (c : Prop) [Decidable c] (a b : α) (P : α → Prop) (ha : c → P a)
    (hb : ¬c → P b) : P (if c then a else b) := by
  split_ifs with h
  · exact ha h
  · exact hb h

/-! ### R13. `nlinarith` · closes a goal that follows from the hypotheses and their pairwise products
`linarith` fails here: it would need the product of `c < 0` and `a ≤ b`. `nlinarith` multiplies
pairs of hypotheses (and the negated goal), then runs `linarith`. Like `linarith`, it never
instantiates a `∀` (R14). -/
example (a b c : ℝ) (hc : c < 0) (hab : a ≤ b) : c * b ≤ c * a := by
  nlinarith

/-! ### R14. `linarith [hall t ht, …]` · closes the goal using extra facts: each term in the list is
an instance of a `∀`. `hall t ht : Q t` is the instance at `t` of `hall : ∀ t, 0 ≤ t → Q t`
(`ht : 0 ≤ t` proves the premise; `(le_refl 0)` proves `0 ≤ 0`, `(by linarith)` any other).
`nlinarith [hall t ht, …]` works the same way. To keep the instance, write `have h := hall t ht`.
Plain `linarith` fails here: it cannot use `hall` itself. -/
example (g : ℝ → ℝ) (hall : ∀ t, 0 ≤ t → 1 ≤ g t) : 2 ≤ g 0 + g 3 := by
  linarith [hall 0 (le_refl 0), hall 3 (by linarith)]

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A constant gain is `Lucky`: R3, R4, R9, R10
First compute the gain as a `have` (with `ring` after the `rw`s), then use it in both goals. -/
example (s : ℝ) (hs : 0 < s) : Lucky (bet s) := by
  have hg : ∀ t, bet s t = s := by
    intro t
    rw [bet, tilt, if_pos (by linarith)]
    ring
  refine ⟨fun t ht => ?_, 0, le_refl 0, ?_⟩
  · rw [hg]; linarith
  · rw [hg]; linarith

/-! ### W2. An `if` below one of its lines: R3, R12, R10, R13 -/
example (k c : ℝ) (hk : 1 ≤ k) : tilt k c ≤ c := by
  rw [tilt]
  split_ifs with h
  · linarith
  · nlinarith

/-! ### W3. Testing at two points: R14, R13
`m` is a slope, `p > 0` a price; the line `m * (t - p)` is never negative for `t ≥ 0`. At `t = 0`
it is `-m * p`, at `t = 2 * p` it is `m * p`, so `m = 0`. -/
example (m p : ℝ) (hp : 0 < p) (h : ∀ t, 0 ≤ t → 0 ≤ m * (t - p)) : m = 0 := by
  have hle : m ≤ 0 := by nlinarith [h 0 (le_refl 0)]
  have hge : 0 ≤ m := by nlinarith [h (2 * p) (by linarith)]
  linarith

end M288Guide
