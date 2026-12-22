/- Guide for M291 (Von Neumann's fair coin from a biased one).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
In the exercise steps R2–R5 and R10–R12 act on a hypothesis: write the same tactic with `at e` at the end (R2).
Part W: worked combinations on objects that are NOT the exercise's (other loops, other equations).
Assumed: Lean basics.
-/
import Mathlib

namespace M291Guide

/-! # Part R · Reference entries -/

/-! ## From an equation between distributions to an equation between numbers -/

/-! ### R1. `have e := DFunLike.congr_fun h b` · context gains `e : p b = q b`; goal unchanged -/
example {β : Type} (p q : PMF β) (b : β) (h : p = q) (G : Prop) (g : p b = q b → G) : G := by
  have e := DFunLike.congr_fun h b
  exact g e

/-! ### R2. `rw [d] at e` · context: in `e`, the defined name `d` → its body; goal unchanged -/
noncomputable def twice (c : PMF Bool) : PMF Bool := c.bind fun a => c.bind fun b => PMF.pure (a && b)
example (c : PMF Bool) (P : PMF Bool → Prop) (G : Prop)
    (g : P (c.bind fun a => c.bind fun b => PMF.pure (a && b)) → G) (e : P (twice c)) : G := by
  rw [twice] at e
  exact g e

/-! ### R3. `rw [PMF.bind_apply]` · goal: probability of `b` after `bind` → sum over the first draw -/
example {α β : Type} (c : PMF α) (f : α → PMF β) (b : β) (P : ENNReal → Prop)
    (h : P (∑' a, c a * f a b)) : P ((c.bind f) b) := by
  rw [PMF.bind_apply]
  exact h

/-! ### R4. `rw [tsum_bool]` · goal: sum over `Bool` → two terms, `false` first -/
example (f : Bool → ENNReal) (P : ENNReal → Prop) (h : P (f false + f true)) : P (∑' a, f a) := by
  rw [tsum_bool]
  exact h

/-! ### R5. `simp` on `if`s and `PMF.pure` with concrete values · goal: every `if` and `pure` is evaluated
By hand: `if_pos rfl` picks the first branch, and `PMF.pure_apply` says `(PMF.pure a) b` is 1 or 0. -/
example (x : ENNReal) (q : PMF Bool) (P : ENNReal → Prop) (h : P (x * q true)) :
    P (x * (if false = false then q else PMF.pure false) true) := by
  simp
  exact h

example (x y : ENNReal) (q : PMF Bool) (P : ENNReal → Prop) (h : P x) :
    P (x * (if true = false then q else PMF.pure true) true + y * (PMF.pure false) true) := by
  simp
  exact h

/-! ## Facts about every distribution -/

/-! ### R6. `have s := c.tsum_coe` · context gains `s`: the probabilities add up to 1; goal unchanged -/
example {α : Type} (c : PMF α) (G : Prop) (g : ∑' a, c a = 1 → G) : G := by
  have s := c.tsum_coe
  exact g s

/-! ### R7. `have ct := c.apply_ne_top a` · context gains `ct`: a probability is not `∞`; goal unchanged -/
example {α : Type} (c : PMF α) (a : α) (G : Prop) (g : c a ≠ ⊤ → G) : G := by
  have ct := c.apply_ne_top a
  exact g ct

/-! ### R8. `have a0 := ENNReal.toReal_pos h ht` · context gains `a0 : 0 < x.toReal`; goal unchanged -/
example (x : ENNReal) (h : x ≠ 0) (ht : x ≠ ⊤) (G : Prop) (g : 0 < x.toReal → G) : G := by
  have a0 := ENNReal.toReal_pos h ht
  exact g a0

/-! ## From `ℝ≥0∞` to `ℝ` -/

/-! ### R9. `have er := congrArg ENNReal.toReal e` · context gains the equation in `ℝ`; goal unchanged -/
example (x y : ENNReal) (e : x = y) (G : Prop) (g : x.toReal = y.toReal → G) : G := by
  have er := congrArg ENNReal.toReal e
  exact g er

/-! ### R10. `rw [ENNReal.toReal_add hx hy]` · goal: `toReal` of a sum → sum of `toReal`s
It needs both terms finite. `(by finiteness)` in place of `hx` proves that (R12). -/
example (x y : ENNReal) (hx : x ≠ ⊤) (hy : y ≠ ⊤) (P : ℝ → Prop) (h : P (x.toReal + y.toReal)) :
    P (x + y).toReal := by
  rw [ENNReal.toReal_add hx hy]
  exact h

/-! ### R11. `rw [ENNReal.toReal_mul]`, `rw [ENNReal.toReal_one]` · goal: `toReal` moves inwards; no conditions -/
example (x y : ENNReal) (P : ℝ → Prop) (h : P (x.toReal * y.toReal)) : P (x * y).toReal := by
  rw [ENNReal.toReal_mul]
  exact h

example (P : ℝ → Prop) (h : P 1) : P (1 : ENNReal).toReal := by
  rw [ENNReal.toReal_one]
  exact h

/-! ### R12. `finiteness` · closes a goal `… ≠ ⊤` built from finite parts
It uses hypotheses such as `hx : x ≠ ⊤` from the context, so do R7 first. -/
example (x y z : ENNReal) (hx : x ≠ ⊤) (hy : y ≠ ⊤) (hz : z ≠ ⊤) : x * (y + x * z) ≠ ⊤ := by
  finiteness

/-! ### R13. `rw [← ENNReal.toReal_eq_toReal_iff' hx hy]` · goal: equation in `ℝ≥0∞` → equation in `ℝ` -/
example (x y : ENNReal) (hx : x ≠ ⊤) (hy : y ≠ ⊤) (h : x.toReal = y.toReal) : x = y := by
  rw [← ENNReal.toReal_eq_toReal_iff' hx hy]
  exact h

/-! ### R14. `norm_num` · goal: `toReal` of a numeral → the real number -/
example (r : ℝ) (h : r = 3 / 4) : r = (3 / 4 : ENNReal).toReal := by
  norm_num
  exact h

/-! ## Algebra in `ℝ` -/

/-! ### R15. `have hb : b = … := by linarith`, then `rw [hb] at …` · context: `b` is replaced everywhere named -/
example (a b : ℝ) (P : ℝ → Prop) (G : Prop) (s : b + a = 1) (e : P b) (g : P (1 - a) → G) : G := by
  have hb : b = 1 - a := by linarith
  rw [hb] at e
  exact g e

/-! ### R16. `nlinarith [mul_pos ha hb]` · closes a goal over `ℝ` that follows after multiplying facts
Here `x = 3` follows from `e` because the common factor `a * b` is positive. -/
example (a b x : ℝ) (ha : 0 < a) (hb : 0 < b) (e : a * b * x = 3 * (a * b)) : x = 3 := by
  nlinarith [mul_pos ha hb]

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Two nested draws, "both flips are `true`": R2 → R3 → R4 → R3, R3 → R4, R4 → R5 -/
example (c : PMF Bool) (P : ENNReal → Prop) (h : P (c true * c true)) : P (twice c true) := by
  rw [twice]
  rw [PMF.bind_apply]
  rw [tsum_bool]
  rw [PMF.bind_apply, PMF.bind_apply]
  rw [tsum_bool, tsum_bool]
  simp
  exact h

/-! ### W2. Another loop as a fixed point: "flip until `true`, then output `true`". Its equation at `true`
is `e`, and in `ℝ` it is linear in `p true`: R6 → R4, R7, R9 → R10, R11 -/
example (c p : PMF Bool) (G : Prop) (e : c false * p true + c true = p true)
    (g : (c false).toReal * (p true).toReal + (c true).toReal = (p true).toReal →
      (c false).toReal + (c true).toReal = 1 → G) : G := by
  have ct := c.apply_ne_top true
  have cf := c.apply_ne_top false
  have pt := p.apply_ne_top true
  have er := congrArg ENNReal.toReal e
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)] at er
  rw [ENNReal.toReal_mul] at er
  have s := c.tsum_coe
  rw [tsum_bool] at s
  have sr := congrArg ENNReal.toReal s
  rw [ENNReal.toReal_add cf ct] at sr
  rw [ENNReal.toReal_one] at sr
  exact g er sr

/-! ### W3. The algebra for that loop: substitute, then cancel a positive factor (R15 → R16) -/
example (a b x : ℝ) (a0 : 0 < a) (sr : b + a = 1) (er : b * x + a = x) : x = 1 := by
  have hb : b = 1 - a := by linarith
  rw [hb] at er
  nlinarith [a0]

end M291Guide
