/- M312 | Response-time analysis: the iteration terminates at the least fixed point | 15-20 min | Monotone, Finset.sum_le_sum, Nat.div_le_div_right, induction, bounded monotone sequence, by_contra, mathlib
GOAL
  One processor runs tasks by fixed priority: a task runs only while no task of higher priority has work left.
  The task under analysis needs `C` slots of work. Each of its `m` higher-priority tasks, `j : Fin m`, releases
  `Ch j` slots of work every `Th j` slots, the first time at slot 0. So in the first `x` slots, `[0, x)`, task `j`
  releases work `⌈x / Th j⌉` times, and `rbf x` (the request-bound function) is the total work that must be done:
  `C` plus everything the higher-priority tasks release. The task is finished by `x` once `rbf x ≤ x`.
  Response-time analysis looks for the least such `x` by iteration: `R 0 = C`, `R (k + 1) = rbf (R k)`. Prove:
  (1) `rbf` is monotone; (2) if `rbf F ≤ F`, the iteration never exceeds `F`; (3) if `rbf F ≤ F` (say, with `F`
  the deadline), then after at most `F` steps the iteration stands still, at a fixed point of `rbf` that lies
  below every `y` with `rbf y ≤ y`.
  Model: real task sets have `0 < Th j`. No proof needs it, because Lean's `n / 0` is `0`. That `rbf x ≤ x` really
  means "finished by `x`" is a fact about schedules. It is assumed here, not proved.

GUIDE
  Entries R1–R14: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M312

-- BEGIN SPEC
/-- `a / b` rounded up; for `0 < b`, the number of multiples of `b` (0 included) in `[0, a)` -/
def ceilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

/-- request-bound function: the task's own work `C`, plus all higher-priority work released in `[0, x)` -/
def rbf {m : ℕ} (C : ℕ) (Ch Th : Fin m → ℕ) (x : ℕ) : ℕ := C + ∑ j, ceilDiv x (Th j) * Ch j

/-- the response-time iteration: start at `C`, then apply `rbf` again and again -/
def R {m : ℕ} (C : ℕ) (Ch Th : Fin m → ℕ) : ℕ → ℕ
  | 0 => C
  | k + 1 => rbf C Ch Th (R C Ch Th k)
-- END SPEC

/- SKELETON · rbf_monotone
  1. Turn `Monotone` into an inequality between two values of `rbf`:           R1
  2. Open the two definitions `rbf` and `ceilDiv`:                             R2
  3. Both sides have the same shape. Peel it off from the outside in:
     the summand `C`, the sum, the factor `Ch j`, the division:                R3 → R4 → R5 → R6
     State now:
       h : x ≤ y
       ⊢ x + Th j - 1 ≤ y + Th j - 1
  4. Linear arithmetic:                                                        omega
  R7 does step 3 and step 4 in one call. Do it by hand once first.
-/
-- BEGIN SPEC
theorem rbf_monotone {m : ℕ} (C : ℕ) (Ch Th : Fin m → ℕ) : Monotone (rbf C Ch Th) :=
-- END SPEC
  by
    intro x y h
    unfold rbf ceilDiv
    apply Nat.add_le_add_left
    apply Finset.sum_le_sum
    intro j hj
    apply Nat.mul_le_mul_right
    apply Nat.div_le_div_right
    omega

/- SKELETON · R_stays_below
  1. Induction on `k`:                                                         R8
  2. Case 0: open `R` in the goal and `rbf` in `hF`. State now:                R9, R2
       hF : C + ∑ j, ceilDiv F (Th j) * Ch j ≤ F
       ⊢ C ≤ F
     Linear arithmetic, with the sum as one unknown:                           omega
  3. Case k + 1: open one step of `R`. State now:                              R9
       ih : R C Ch Th k ≤ F
       ⊢ rbf C Ch Th (R C Ch Th k) ≤ F
     Apply `rbf` to both sides of `ih` (the first theorem allows it), then
     chain the result with `hF`:                                               R10 → R11
-/
-- BEGIN SPEC
theorem R_stays_below {m : ℕ} (C : ℕ) (Ch Th : Fin m → ℕ) (F : ℕ) (hF : rbf C Ch Th F ≤ F) (k : ℕ) :
    R C Ch Th k ≤ F :=
-- END SPEC
  by
    induction k with
    | zero =>
      rw [R]
      unfold rbf at hF
      omega
    | succ k ih =>
      rw [R]
      exact (rbf_monotone C Ch Th ih).trans hF

/- SKELETON · R_stops_at_least_fixed_point
  1. The iteration never goes down. State this as a fact:
       hup : ∀ k, R C Ch Th k ≤ R C Ch Th (k + 1)
     and prove it by induction:                                                R8
     Case 0: open `R`, then `rbf`, then linear arithmetic:                     R9, R2, omega
     Case k + 1: open `R`, then use the first theorem at `ih`:                 R9, R10
  2. Some step `k ≤ F` stands still. State only this part as a fact:
       hfix : ∃ k ≤ F, rbf C Ch Th (R C Ch Th k) = R C Ch Th k
     and prove it by contradiction. State after R12 → R13:
       hne : ∀ k ≤ F, rbf C Ch Th (R C Ch Th k) ≠ R C Ch Th k
       ⊢ False
     2a. Now each of the steps 0, 1, …, F goes strictly up. On paper: how
         large must `R C Ch Th k` be at least, after `k` such steps? State
         that bound for all `k ≤ F + 1`, and prove it by induction:            R8, R9, omega (see W3)
     2b. Take the bound at the last `k` it covers. The second theorem says
         something else about that value:                                       omega
  3. Take `k` out of `hfix` and use it for the goal:                           R14
     What is left is `∀ y, rbf C Ch Th y ≤ y → R C Ch Th k ≤ y`. You have
     already proved it.
-/
-- BEGIN SPEC
theorem R_stops_at_least_fixed_point {m : ℕ} (C : ℕ) (Ch Th : Fin m → ℕ) (F : ℕ) (hF : rbf C Ch Th F ≤ F) :
    ∃ k ≤ F, rbf C Ch Th (R C Ch Th k) = R C Ch Th k ∧ ∀ y, rbf C Ch Th y ≤ y → R C Ch Th k ≤ y :=
-- END SPEC
  by
    have hup : ∀ k, R C Ch Th k ≤ R C Ch Th (k + 1) := by
      intro k
      induction k with
      | zero =>
        rw [R, R]
        unfold rbf
        omega
      | succ k ih =>
        rw [R, R]
        exact rbf_monotone C Ch Th ih
    have hfix : ∃ k ≤ F, rbf C Ch Th (R C Ch Th k) = R C Ch Th k := by
      by_contra hne
      push Not at hne
      -- WHY: `k ≤ F + 1`, not all `k`: `hne` speaks only about the steps `k ≤ F`.
      have hgrow : ∀ k, k ≤ F + 1 → k ≤ R C Ch Th k := by
        intro k
        induction k with
        | zero => intro _; omega
        | succ k ih =>
          intro hk
          have h1 := ih (by omega)
          have h2 := hup k
          have h3 := hne k (by omega)
          rw [R] at h2 ⊢
          omega
      have h1 := hgrow (F + 1) le_rfl
      have h2 := R_stays_below C Ch Th F hF (F + 1)
      omega
    obtain ⟨k, hk, h⟩ := hfix
    exact ⟨k, hk, h, fun y hy => R_stays_below C Ch Th y hy k⟩

end M312

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. (1) More time can only release more work, term by term. (2) `F` is a ceiling: `rbf` maps numbers up to `F` to
    numbers up to `F`. (3) A sequence of natural numbers that goes strictly up at every step soon passes any bound.
H2. (1) R1, R2, then R3 → R4 → R5 → R6 and `omega`. (2) Induction on `k` (R8); in the step, `rbf_monotone` at `ih`
    (R10), then `.trans hF` (R11). (3) Prove `hup` by induction (R8): case 0 by R9, R2 and `omega`, case
    `k + 1` by R9 and R10. If no step `k ≤ F` stands still (R12, R13), each one gains at least 1 (W3), so step
    `F + 1` contradicts `R_stays_below`. The least-fixed-point half is `R_stays_below` with `y` in place of `F`.
H3. (2), step: `exact (rbf_monotone C Ch Th ih).trans hF`.
    (3) `have hgrow : ∀ k, k ≤ F + 1 → k ≤ R C Ch Th k`; in its step, after `rw [R]`:
    `have h1 := ih (by omega)`, `have h2 := hup k`, `rw [R] at h2`, `have h3 := hne k (by omega)`, `omega`.
    Then `have h1 := hgrow (F + 1) le_rfl` and `have h2 := R_stays_below C Ch Th F hF (F + 1)`.
    End: `exact ⟨k, hk, h, fun y hy => R_stays_below C Ch Th y hy k⟩`.
-/
