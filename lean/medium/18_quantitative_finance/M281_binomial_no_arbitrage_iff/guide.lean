/- Guide for M281 (The one-step binomial model is arbitrage-free iff d < 1 + r < u).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
The guide's own objects, which are NOT the exercise's:
  `Shop`             a two-item shop: item `i` costs `tag i` today and resells for `resale i t`
                     tomorrow in weather `t` (`true` = sunny, `false` = rainy);
  `spend s w`        what buying `w i` units of each item costs today;
  `resell s w t`     what those units resell for tomorrow in weather `t`;
  `kiosk a k`        a shop whose item 0 costs 1 and resells for 2, and whose item 1 costs `a`
                     and resells for `k * a` when sunny and `a` when rainy.
Part W: worked combinations on these objects.
Assumed: Lean basics (E001–E033), E156 (the one-period market of topic 18, `![…]` vectors, `cases`
on a `Bool`) and M277 (`by_contra`, `rw [not_le] at h` / `rw [not_lt] at h`, `apply hM θ` on a
"no portfolio works" hypothesis, `refine ⟨?_, fun ω => ?_, …⟩`).
-/
import Mathlib

namespace M281Guide

/-- A guide-only two-item shop. Item `i` costs `tag i` today and resells for `resale i t`
tomorrow in weather `t` (`true` = sunny). -/
structure Shop where
  tag : Fin 2 → ℝ
  resale : Fin 2 → Bool → ℝ

/-- What buying `w i` units of each item costs today. -/
def spend (s : Shop) (w : Fin 2 → ℝ) : ℝ := ∑ i, w i * s.tag i

/-- What the units bought resell for tomorrow in weather `t`. -/
def resell (s : Shop) (w : Fin 2 → ℝ) (t : Bool) : ℝ := ∑ i, w i * s.resale i t

/-- Item 0 costs 1 and resells for 2. Item 1 costs `a` and resells for `k * a` (sunny) or `a`
(rainy). -/
def kiosk (a k : ℝ) : Shop where
  tag := ![1, a]
  resale := ![fun _ => 2, fun t => if t then k * a else a]

/-! # Part R · Reference entries -/

/-! ## An `↔`: two directions -/

/-! ### R1. `constructor` on `A ↔ B` · goal list: `A ↔ B` → `A → B` (case `mp`), `B → A` (`mpr`) -/
example (A B : Prop) (hab : A → B) (hba : B → A) : A ↔ B := by
  constructor
  exacts [hab, hba]

/-! ### R2. `intro h` · goal `A → B` → context gains `h : A`, goal `B` -/
example (A B : Prop) (hab : A → B) : A → B := by
  intro h
  exact hab h

/-! ## Contradiction: building an arbitrage -/

/-! ### R3. `by_contra h` · goal `G` → context gains `h : ¬G`, goal `False` -/
example (G : Prop) (hG : ¬¬G) : G := by
  by_contra h
  exact hG h

/-! ### R4. `rw [not_lt] at h` · context: `h : ¬a < b` → `h : b ≤ a`
`not_lt : ¬a < b ↔ b ≤ a`. Only for readability: `nlinarith` (R9) reads `¬a < b` as it is. -/
example (a b : ℝ) (h : ¬a < b) : b ≤ a := by
  rw [not_lt] at h
  exact h

/-! ### R5. `apply hN ![x, y]` · goal `False` → goal `A ![x, y]`, when `hN : ∀ v, ¬A v`
`![x, y] : Fin 2 → ℝ` is the vector with entries `x` (index 0) and `y` (index 1). `apply` unfolds
a `def` whose body is `∀ v, ¬A v`, too. -/
example (A : (Fin 2 → ℝ) → Prop) (hN : ∀ v, ¬A v) (x y : ℝ) (hA : A ![x, y]) : False := by
  apply hN ![x, y]
  exact hA

/-! ### R6. `refine ⟨?_, fun ω => ?_, Or.inr ⟨w, ?_⟩⟩` · goal `A ∧ (∀ ω, B ω) ∧ (C ∨ ∃ ω, D ω)`
→ three goals: `A`, `B ω` for a new `ω`, and `D w` (the right side of `∨`, at the witness `w`).
`refine` sees through a `def` whose body is such a conjunction. -/
example {Ω : Type} (A C : Prop) (B D : Ω → Prop) (w : Ω) (ha : A) (hb : ∀ ω, B ω) (hd : D w) :
    A ∧ (∀ ω, B ω) ∧ (C ∨ ∃ ω, D ω) := by
  refine ⟨?_, fun ω => ?_, Or.inr ⟨w, ?_⟩⟩
  exacts [ha, hb ω, hd]

/-! ## Computing a two-asset sum -/

/-! ### R7. `simp [spend, kiosk]`, `simp [resell, kiosk]` · goal: a sum over `Fin 2` of vector entries → two terms, simplified
Naming the two definitions unfolds them; `simp` then applies `Fin.sum_univ_two`
(`∑ i, f i = f 0 + f 1` over `Fin 2`), reads the entries of `![…]`, picks the branch of an `if` on
`true`/`false`, and simplifies `x * 1`, `-x * y + …` and the like. -/
example (a k : ℝ) (w : Fin 2 → ℝ) : spend (kiosk a k) w = w 0 + w 1 * a := by
  simp [spend, kiosk]

example (a k : ℝ) (h : 2 ≤ k * a) : 0 ≤ resell (kiosk a k) ![-1, 1] true := by
  simp [resell, kiosk]
  exact h

/-! ### R8. `cases b` · context loses `b : Bool`; goal list → one goal per value, `false` first -/
example (P : Bool → Prop) (hf : P false) (ht : P true) (b : Bool) : P b := by
  cases b
  exacts [hf, ht]

/-! ## Inequalities with products -/

/-! ### R9. `nlinarith` · closes a goal that follows from the hypotheses and their pairwise products
`linarith` treats `a * b` as an unknown of its own and fails here. `nlinarith` also multiplies pairs
of hypotheses (here `0 < a` and `b ≤ c` give `a * b ≤ a * c`), then runs `linarith`. It never
instantiates a `∀` (R12), and it multiplies only two hypotheses at a time: a positive product it
needs as one factor, such as `0 < x * y`, must be in the context first (R11). -/
example (a b c : ℝ) (ha : 0 < a) (h : b ≤ c) : a * b ≤ c * a := by
  nlinarith

/-! ## Naming many hypotheses at once -/

/-! ### R10. `rintro ⟨h₁, h₂⟩ x ⟨ha, hb, hc⟩` · goal `A ∧ B → ∀ x, ¬(C x ∧ D x ∧ E x)` → goal
`False` with all parts named. `¬X` is `X → False`, so the last pattern takes `X` apart. `rintro`
sees through `def`s whose bodies have this shape. -/
example {α : Type} (A B : Prop) (C D E : α → Prop) (hE : ∀ x, D x → E x → C x → False) :
    A ∧ B → ∀ x, ¬(C x ∧ D x ∧ E x) := by
  rintro ⟨h₁, h₂⟩ x ⟨ha, hb, hc⟩
  exact hE x hb hc ha

/-! ### R11. `mul_pos` · `0 < a → 0 < b → 0 < a * b` · context gains a positive product
Write `have hk : 0 < x * y := mul_pos (by linarith) (by linarith)`: each `by linarith` proves one
factor positive. -/
example (a b c : ℝ) (hab : b < a) (hc : 0 < c) : 0 < (a - b) * c := by
  have hk : 0 < (a - b) * c := mul_pos (by linarith) (by linarith)
  exact hk

/-! ### R12. `have h := hv x` · context gains `h : Q x`, the instance at `x` of `hv : ∀ y, Q y` -/
example {α : Type} (Q : α → Prop) (hv : ∀ y, Q y) (x : α) : Q x := by
  have h := hv x
  exact h

/-! ### R13. `rcases h with h | ⟨w, hw⟩` · `h : C ∨ ∃ x, D x` → two goals: one with `h : C`,
one with a witness `w` and `hw : D w` -/
example {α : Type} (C G : Prop) (D : α → Prop) (h : C ∨ ∃ x, D x) (hC : C → G)
    (hD : ∀ x, D x → G) : G := by
  rcases h with h | ⟨w, hw⟩
  · exact hC h
  · exact hD w hw

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A deal that never loses, weather by weather: R8, R7, R9 -/
example (a k : ℝ) (ha : 2 ≤ a) (hk : 1 ≤ k) : ∀ t, 0 ≤ resell (kiosk a k) ![-1, 1] t := by
  intro t
  cases t <;> simp [resell, kiosk]
  · linarith
  · nlinarith

/-! ### W2. A weighted sum of the two resale values is a multiple of the spend: R7, `ring`
One `simp` naming all three definitions computes every sum; `ring` checks the identity that is left. -/
example (a k : ℝ) (w : Fin 2 → ℝ) :
    resell (kiosk a k) w true + (k - 2) * resell (kiosk a k) w false
      = 2 * (k - 1) * spend (kiosk a k) w := by
  simp [spend, resell, kiosk]
  ring

/-! ### W3. Positive weights rule out "costs ≤ 0, pays ≥ 0, strictly good somewhere": R13, R9
`x`, `y` are two payoffs, `c` a cost, `p`, `p'` the weights, `m` the multiple. -/
example (x y c p p' m : ℝ) (hp : 0 < p) (hp' : 0 < p') (hm : 0 < m)
    (key : p * x + p' * y = m * c) (hc : c ≤ 0) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hpos : c < 0 ∨ 0 < x) : False := by
  rcases hpos with hneg | hx'
  · nlinarith
  · nlinarith

end M281Guide
