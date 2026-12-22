/- M311 | Periodic tasks with U ≤ 1 pass the processor-demand test | 15-20 min | Finset.biUnion, PairwiseDisjoint, card_le_card, sum_le_sum, casts ℕ → ℚ, real-time scheduling, mathlib
GOAL
  One processor runs `n` periodic tasks in unit time slots; slot `s` is the interval `[s, s+1)`. Every `T i` slots
  (the *period*) task `i` releases a *job*, a piece of work that needs `C i` slots. Job `p = 0, 1, …` of task `i` is
  released at `p * T i` and due at `(p + 1) * T i`; the time between the two is its *window*. `jobsIn T N i a b`
  counts the jobs among the first `N` of task `i` whose whole window lies in `[a, b)`. All their work must be done
  inside `[a, b)`, so it is called the *demand* of that interval. The *processor-demand test* asks that no interval
  has more demand than slots. The *utilization* `U = ∑ i, C i / T i` is the share of the processor's time that the
  tasks ask for. Prove (a) the counted windows of one task fit in `[a, b)`: their number times `T i` is at most
  `b - a`; (b) if every period is positive and `U ≤ 1`, the tasks pass the test on every interval.
  (`b - a` is subtraction in `ℕ`: it is 0 when `b < a`, and then no window is counted.)

GUIDE
  Entries R1–R22: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M311

-- BEGIN SPEC
/-- The number of jobs `p < N` of task `i` whose window `[p * T i, (p + 1) * T i)` lies in `[a, b)`. -/
def jobsIn {n : ℕ} (T : Fin n → ℕ) (N : ℕ) (i : Fin n) (a b : ℕ) : ℕ :=
  ((Finset.range N).filter (fun p => a ≤ p * T i ∧ (p + 1) * T i ≤ b)).card

/-- The share of the processor's time that tasks with work `C i` and period `T i` ask for. -/
def utilization {n : ℕ} (C T : Fin n → ℕ) : ℚ :=
  ∑ i, (C i : ℚ) / T i
-- END SPEC

/- SKELETON · windows_fit
  Idea: collect the slots of all counted windows in one set, and count that set in two ways.
  1. Show the set of counted jobs and call it `J`:                          R1, R2
       ⊢ J.card * T i ≤ b - a
  2. Windows of different jobs share no slot:                               W1
       hdisj : (↑J).PairwiseDisjoint fun p => Finset.Ico (p * T i) ((p + 1) * T i)
       two jobs `p ≠ q` and a slot `s` in both windows:                     R3 → R4 → R5
         hp : p * T i ≤ s ∧ s < (p + 1) * T i
         hq : q * T i ≤ s ∧ s < (q + 1) * T i
         ⊢ False
       compare `p` with `q + 1`, and `q` with `p + 1`, then finish:         R6, R7
  3. So the union of the windows has `J.card * T i` slots:                  W2
       hcard : (J.biUnion fun p => Finset.Ico (p * T i) ((p + 1) * T i)).card = J.card * T i
       card of a union → sum of cards → sum of a constant → product:        R8 → R9 → R10 → R11
  4. Every window lies in `[a, b)`, so the union does:                      W3
       hsub : (J.biUnion fun p => Finset.Ico (p * T i) ((p + 1) * T i)) ⊆ Finset.Ico a b
       one window at a time; what `p ∈ J` says; compare the ends:           R12 → R13 → R14
  5. A subset has at most as many elements. Rewrite both counts:            R15, rw [hcard, R9] at it
-/
-- BEGIN SPEC
theorem windows_fit {n : ℕ} (T : Fin n → ℕ) (N : ℕ) (i : Fin n) (a b : ℕ) :
    jobsIn T N i a b * T i ≤ b - a :=
-- END SPEC
  by
  unfold jobsIn
  set J := (Finset.range N).filter (fun p => a ≤ p * T i ∧ (p + 1) * T i ≤ b) with hJ
  have hdisj : (J : Set ℕ).PairwiseDisjoint (fun p => Finset.Ico (p * T i) ((p + 1) * T i)) := by
    intro p _ q _ hpq
    rw [Function.onFun, Finset.disjoint_left]
    intro s hp hq
    rw [Finset.mem_Ico] at hp hq
    -- WHY: `omega` cannot multiply `p` by `T i`; cancel the common factor `T i` first.
    have h1 : p < q + 1 := lt_of_mul_lt_mul_right (hp.1.trans_lt hq.2) (Nat.zero_le _)
    have h2 : q < p + 1 := lt_of_mul_lt_mul_right (hq.1.trans_lt hp.2) (Nat.zero_le _)
    omega
  have hcard : (J.biUnion (fun p => Finset.Ico (p * T i) ((p + 1) * T i))).card = J.card * T i := by
    rw [Finset.card_biUnion hdisj]
    simp only [Nat.card_Ico]
    simp only [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left]
    rw [Finset.sum_const, smul_eq_mul]
  have hsub : J.biUnion (fun p => Finset.Ico (p * T i) ((p + 1) * T i)) ⊆ Finset.Ico a b := by
    rw [Finset.biUnion_subset]
    intro p hp
    rw [hJ, Finset.mem_filter] at hp
    exact Finset.Ico_subset_Ico hp.2.1 hp.2.2
  have h := Finset.card_le_card hsub
  rw [hcard, Nat.card_Ico] at h
  exact h

/- SKELETON · demand_fits
  1. On paper: `windows_fit` bounds (number of jobs) * `T i`. Turn it into a bound on (number of jobs) * `C i`,
     the demand of one task, that has the task's own utilization `C i / T i` in it.
  2. State that bound in `ℚ`, for every `i`, as `hone`. For its proof:      W4
       cast `hT i` and `windows_fit T N i a b` to `ℚ`:                      R16
       move the division away:                                              R17 → R18
         hw : ↑(jobsIn T N i a b) * ↑(T i) ≤ ↑(b - a)
         ⊢ ↑(jobsIn T N i a b) * ↑(C i) * ↑(T i) ≤ ↑(C i) * ↑(b - a)
       multiply `hw` by a number that is not negative:                      R19
  3. Still in `ℚ`, chain from the total demand to `↑(b - a)`:               R20, W5
       add up `hone` over the tasks:                                        R21
       take the common factor out of the sum; `utilization` appears:        R22
       use `hU`:                                                            R19
  4. Cast the result back to `ℕ`:                                           R16
-/
-- BEGIN SPEC
theorem demand_fits {n : ℕ} (C T : Fin n → ℕ) (N : ℕ) (hT : ∀ i, 0 < T i)
    (hU : utilization C T ≤ 1) (a b : ℕ) :
    ∑ i, jobsIn T N i a b * C i ≤ b - a :=
-- END SPEC
  by
  have hone : ∀ i, (jobsIn T N i a b * C i : ℚ) ≤ C i / T i * (b - a : ℕ) := by
    intro i
    have hTi : (0 : ℚ) < T i := by exact_mod_cast hT i
    have hw : (jobsIn T N i a b * T i : ℚ) ≤ (b - a : ℕ) := by
      exact_mod_cast windows_fit T N i a b
    rw [div_mul_eq_mul_div, le_div_iff₀ hTi]
    linarith [mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α := ℚ) (C i))]
  -- WHY: `(b - a : ℕ)` keeps the truncated subtraction inside the cast, as in the goal.
  have hsum : (∑ i, (jobsIn T N i a b * C i : ℚ)) ≤ (b - a : ℕ) := by
    calc (∑ i, (jobsIn T N i a b * C i : ℚ))
        ≤ ∑ i, (C i / T i * (b - a : ℕ) : ℚ) := Finset.sum_le_sum (fun i _ => hone i)
      _ = utilization C T * (b - a : ℕ) := by rw [utilization, Finset.sum_mul]
      _ ≤ 1 * (b - a : ℕ) := mul_le_mul_of_nonneg_right hU (Nat.cast_nonneg _)
      _ = (b - a : ℕ) := one_mul _
  exact_mod_cast hsum

end M311

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. (a) Each window has `T i` slots, the windows do not overlap, and all of them are inside `[a, b)`, which has
    `b - a` slots. (b) Utilization is a sum of fractions, so work in `ℚ`: a task asks for at most the share
    `C i / T i` of the interval, and the shares add up to at most 1.
H2. (a) Three facts about `J.biUnion (fun p => Finset.Ico (p * T i) ((p + 1) * T i))`: `hdisj` (R3–R7), `hcard`
    (R8–R11), `hsub` (R12–R14); then R15. (b) `hone` is `jobs * C i ≤ C i / T i * (b - a)` in `ℚ`, by R16–R19; then a
    `calc` with four steps, by R21, R22, R19 and `one_mul`.
H3. (a) In `hdisj`: `have h1 : p < q + 1 := lt_of_mul_lt_mul_right (hp.1.trans_lt hq.2) (Nat.zero_le _)`, the same
    with `p` and `q` swapped, then `omega`.
    (b) `have hone : ∀ i, (jobsIn T N i a b * C i : ℚ) ≤ C i / T i * (b - a : ℕ)`. After R18 it is closed by
    `linarith [mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α := ℚ) (C i))]`.
-/
