/- H184 | The Liu-Layland bound for two tasks under rate-monotonic | 1.5-2 h | Finset.filter, card, induction, Nat.div, Nat.mod, omega, Real.sqrt, min, field_simp, nlinarith, exact_mod_cast, real-time scheduling, mathlib
GOAL
  A processor runs two tasks in unit slots; slot `s` is `[s, s+1)`. From slot 0 on, every `T1` slots task 1 releases a
  *job* of `C1` slots, due at its next release (`0 < T1`, `C1 ≤ T1`); task 2 does the same with `T2` and `C2`.
  *Rate-monotonic*: the shorter period goes first, here task 1 (`T1 ≤ T2`). So task 1 owns the slots with `s % T1 < C1`,
  and task 2 gets the rest. The first job of task 2 is on time exactly when `C2` is at most `rmFree C1 T1 T2`, the
  number of slots below `T2` that task 1 leaves free. The *utilization* `C1 / T1 + C2 / T2` is the requested share of time.
  Prove: if the utilization is at most `2 * (√2 - 1)`, about 0.828, then the first job of task 2 is on time.
  (Not proved here: the first job is the worst case for task 2. See the cheatsheet.)

GUIDE
  Entries R1–R25: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace H184

-- BEGIN SPEC
/-- The number of slots `s < T2` that task 1 (work `C1`, period `T1`, higher priority) leaves free for task 2. -/
def rmFree (C1 T1 T2 : ℕ) : ℕ :=
  ((Finset.range T2).filter (fun s => ¬ s % T1 < C1)).card
-- END SPEC

/- SKELETON · owned_slots   (milestone 1: count the slots of task 1; used by milestone 2)
  `[0, t)` holds `t / T1` whole periods with `C1` slots each, and `t % T1` slots of one more period.
  1. Induction on `t`; `simp` closes the case `0`:                          R1
  2. `t + 1`: what does the new slot `t` add to the count? As a fact:       R2 → R3 → R4 → R5
       hstep : ((Finset.range (t + 1)).filter (fun s => s % T1 < C1)).card =
                 ((Finset.range t).filter (fun s => s % T1 < C1)).card + if t % T1 < C1 then 1 else 0
     Then `rw [hstep, ih]`.
       checkpoint: ⊢ (t / T1 * C1 + min C1 (t % T1) + if t % T1 < C1 then 1 else 0) =
                       (t + 1) / T1 * C1 + min C1 ((t + 1) % T1)
  3. Two facts about `t`, for `omega`:                                      R6
       hlt : t % T1 < T1        hsplit : T1 * (t / T1) + t % T1 = t
  4. Is `t` the last slot of its period?  `t % T1 + 1 = T1` or not:         R7
     In each case say what `(t + 1) / T1` and `(t + 1) % T1` are:           R8, W2
     and put both into the goal with `rw`.
  5. Finish each case: one goal per value of the `if`, then arithmetic:     R4, R9
     In the case "last slot", first open `(t / T1 + 1) * C1`:               `rw [Nat.add_mul]`
-/
-- MILESTONE (optional: change or delete)
theorem owned_slots {C1 T1 : ℕ} (hT1 : 0 < T1) (hC1 : C1 ≤ T1) (t : ℕ) :
    ((Finset.range t).filter (fun s => s % T1 < C1)).card = t / T1 * C1 + min C1 (t % T1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hstep : ((Finset.range (t + 1)).filter (fun s => s % T1 < C1)).card =
        ((Finset.range t).filter (fun s => s % T1 < C1)).card + if t % T1 < C1 then 1 else 0 := by
      rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs with h
      · rw [Finset.card_insert_of_notMem (by simp)]
      · rfl
    rw [hstep, ih]
    have hlt : t % T1 < T1 := Nat.mod_lt t hT1
    have hsplit : T1 * (t / T1) + t % T1 = t := Nat.div_add_mod t T1
    by_cases hw : t % T1 + 1 = T1
    · obtain ⟨hq, hr⟩ : (t + 1) / T1 = t / T1 + 1 ∧ (t + 1) % T1 = 0 :=
        (Nat.div_mod_unique hT1).2 ⟨by rw [Nat.mul_add]; omega, hT1⟩
      -- WHY: `omega` treats `t / T1 * C1` as one unknown, so the product must be opened first.
      rw [hq, hr, Nat.add_mul]
      split_ifs <;> omega
    · obtain ⟨hq, hr⟩ : (t + 1) / T1 = t / T1 ∧ (t + 1) % T1 = t % T1 + 1 :=
        (Nat.div_mod_unique hT1).2 ⟨by omega, by omega⟩
      rw [hq, hr]
      split_ifs <;> omega

/- SKELETON · free_slots   (milestone 2: count the slots left for task 2; used by the theorem)
  1. Milestone 1 from right to left, then open `rmFree`:                    `rw [← owned_slots hT1 hC1, rmFree]`
       checkpoint: ⊢ {s ∈ Finset.range T2 | s % T1 < C1}.card + {s ∈ Finset.range T2 | ¬s % T1 < C1}.card = T2
  2. A slot has the property or it does not:                                R10
-/
-- MILESTONE (optional: change or delete)
theorem free_slots {C1 T1 : ℕ} (hT1 : 0 < T1) (hC1 : C1 ≤ T1) (T2 : ℕ) :
    T2 / T1 * C1 + min C1 (T2 % T1) + rmFree C1 T1 T2 = T2 := by
  rw [← owned_slots hT1 hC1, rmFree, Finset.card_filter_add_card_filter_not, Finset.card_range]

/- SKELETON · sqrt_bound   (milestone 3: where `2 * (√2 - 1)` comes from; used by milestone 5)
  1. What you need to know about `√2`:                                      R11
       hs : √2 ^ 2 = 2
  2. The denominator is positive:  hpos : 0 < 1 + x                         R12
  3. Get the fraction alone on the left, then multiply by `1 + x`:          R13 → R14
       checkpoint: ⊢ x * (1 - x) ≤ (1 - 2 * (√2 - 1)) * (1 + x)
  4. On paper: right side minus left side, with `√2 ^ 2 = 2`, is one square. Find it, then:   R15, W3
-/
-- MILESTONE (optional: change or delete)
theorem sqrt_bound {x : ℝ} (hx : 0 ≤ x) : 2 * (√2 - 1) ≤ 1 - x * (1 - x) / (1 + x) := by
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < 1 + x := by linarith
  rw [le_sub_comm, div_le_iff₀ hpos]
  nlinarith [sq_nonneg (x + 1 - √2)]

/- SKELETON · share_bound   (milestone 4: the share of a full processor; used by milestone 5)
  Time is measured in periods of task 1. Task 1 uses the share `c`; the deadline of task 2 is at `k + x`, that is `k`
  whole periods and a part `x` of one more. The big fraction is the free share of `[0, k + x)`.
  1. How much more than its share `c` does task 1 take from the last, incomplete period?   R16, R17, R15, W4
       hwaste : min c x - c * x ≤ x * (1 - x)
  2. Add up the right side of the goal. As a fact:                          R18
       hsum : c + (k + x - (k * c + min c x)) / (k + x) = 1 - (min c x - c * x) / (k + x)
  3. Bigger top, smaller bottom, bigger fraction (here `1 + x ≤ k + x`):    R19
       hfrac : (min c x - c * x) / (k + x) ≤ x * (1 - x) / (1 + x)
  4. `rw [hsum]`, then combine:                                             R12
-/
-- MILESTONE (optional: change or delete)
theorem share_bound {k x c : ℝ} (hk : 1 ≤ k) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    1 - x * (1 - x) / (1 + x) ≤ c + (k + x - (k * c + min c x)) / (k + x) := by
  have hwaste : min c x - c * x ≤ x * (1 - x) := by
    rcases le_total c x with h | h
    · rw [min_eq_left h]
      nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hx1)]
    · rw [min_eq_right h]
      nlinarith [mul_nonneg hx (sub_nonneg.2 h)]
  have hsum : c + (k + x - (k * c + min c x)) / (k + x) = 1 - (min c x - c * x) / (k + x) := by
    field_simp
    ring
  have hfrac : (min c x - c * x) / (k + x) ≤ x * (1 - x) / (1 + x) :=
    div_le_div₀ (mul_nonneg hx (sub_nonneg.2 hx1)) hwaste (by linarith) (by linarith)
  rw [hsum]
  linarith

/- SKELETON · full_load   (milestone 5: milestones 3 and 4 in slots; used by the theorem)
  Here `p` is the period of task 1, `c` its work, and `k * p + r` the deadline of task 2.
  1. Milestones 3 and 4 will be used at `x = r / p`. Their conditions:      R20
       hx : 0 ≤ r / p        hx1 : r / p ≤ 1
  2. Milestone 4 at `x = r / p` and task 1's share `c / p`, as `hshare`:    R21
  3. Its fraction has `/ p` everywhere. Remove that; as a fact:             R22 → R18
       hscale : (k + r / p - (k * (c / p) + min (c / p) (r / p))) / (k + r / p) =
                  (k * p + r - (k * c + min c r)) / (k * p + r)
  4. `rw [hscale] at hshare`, then combine with milestone 3:                R12
-/
-- MILESTONE (optional: change or delete)
theorem full_load {p k c r : ℝ} (hp : 0 < p) (hk : 1 ≤ k) (hr : 0 ≤ r) (hrp : r ≤ p) :
    2 * (√2 - 1) ≤ c / p + (k * p + r - (k * c + min c r)) / (k * p + r) := by
  have hx : 0 ≤ r / p := div_nonneg hr hp.le
  have hx1 : r / p ≤ 1 := (div_le_one hp).2 hrp
  have hshare := share_bound (c := c / p) hk hx hx1
  have hscale : (k + r / p - (k * (c / p) + min (c / p) (r / p))) / (k + r / p) =
      (k * p + r - (k * c + min c r)) / (k * p + r) := by
    rw [min_div_div_right hp.le]
    field_simp
  rw [hscale] at hshare
  linarith [sqrt_bound hx]

/- SKELETON · first_job_meets_deadline   (after milestones 2 and 5)
  Replace the `sorry` by `by` and indented tactics. Idea: if task 2 needs more slots than are free, then the two tasks
  ask for more than the full load of milestone 5.
  1. Suppose the job is late:                                               R23
       hmiss : rmFree C1 T1 T2 < C2
  2. Three facts from `ℕ`, now in `ℝ`:                                      R24, R6
       hT2 : 0 < ↑T2        hsplit : ↑(T2 / T1) * ↑T1 + ↑(T2 % T1) = ↑T2
       hfree : ↑(T2 / T1) * ↑C1 + min ↑C1 ↑(T2 % T1) + ↑(rmFree C1 T1 T2) = ↑T2      (milestone 2)
  3. Milestone 5 with `p := T1`, `k := (T2 / T1 : ℕ)`, `c := C1`, `r := (T2 % T1 : ℕ)`, as `hload`:   R21, R24
  4. Rewrite in `hload`: the deadline by `hsplit`, and the slots left over by a fact that follows from `hfree`:   R12
       checkpoint: hload : 2 * (√2 - 1) ≤ ↑C1 / ↑T1 + ↑(rmFree C1 T1 T2) / ↑T2
  5. Divide `hmiss` by `T2`, then compare with `hU` and `hload`:            R24, R25, R12, W5
       hlt : ↑(rmFree C1 T1 T2) / ↑T2 < ↑C2 / ↑T2
-/
-- BEGIN SPEC
theorem first_job_meets_deadline {C1 T1 C2 T2 : ℕ} (hT1 : 0 < T1) (hT : T1 ≤ T2) (hC1 : C1 ≤ T1)
    (hU : (C1 : ℝ) / T1 + (C2 : ℝ) / T2 ≤ 2 * (√2 - 1)) :
    C2 ≤ rmFree C1 T1 T2 :=
-- END SPEC
  by
    by_contra hmiss
    rw [not_le] at hmiss
    have hT2 : (0 : ℝ) < T2 := by exact_mod_cast hT1.trans_le hT
    -- WHY: `((T2 / T1 : ℕ) : ℝ)` is the rounded quotient; `(T2 : ℝ) / T1` would be the exact one.
    have hsplit : ((T2 / T1 : ℕ) : ℝ) * T1 + (T2 % T1 : ℕ) = T2 := by
      exact_mod_cast Nat.div_add_mod' T2 T1
    have hfree : ((T2 / T1 : ℕ) : ℝ) * C1 + min (C1 : ℝ) (T2 % T1 : ℕ) + rmFree C1 T1 T2 = T2 := by
      exact_mod_cast free_slots hT1 hC1 T2
    have hload := full_load (p := T1) (k := (T2 / T1 : ℕ)) (c := C1) (r := (T2 % T1 : ℕ))
      (by exact_mod_cast hT1) (by exact_mod_cast Nat.div_pos hT hT1) (by exact_mod_cast Nat.zero_le _)
      (by exact_mod_cast (Nat.mod_lt T2 hT1).le)
    have hrest : (T2 : ℝ) - ((T2 / T1 : ℕ) * C1 + min (C1 : ℝ) (T2 % T1 : ℕ)) = rmFree C1 T1 T2 := by
      linarith
    rw [hsplit, hrest] at hload
    have hlt : (rmFree C1 T1 T2 : ℝ) / T2 < C2 / T2 :=
      (div_lt_div_iff_of_pos_right hT2).2 (by exact_mod_cast hmiss)
    linarith

end H184

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Argue backwards. Suppose task 2 gets too few slots by its deadline. Then its work and the slots of task 1 fill the
    processor completely, so you can compute how large the utilization must be. The free slots depend only on how many
    whole periods of task 1 fit below `T2` and on what is left over.
H2. Milestone 1: R1, the new slot R2–R5, then quotient and remainder of `t + 1` in two cases (R7, R8); W1 and W2.
    Milestone 2: R10. Milestone 3: R11, R13, R14, then R15 with a square that is zero at the worst `x`; W3.
    Milestone 4: two cases for `min` (R16, R17, W4), then R18, R19. Milestone 5: R20–R22.
    The theorem: R23, casts with R24, milestone 5, then R25 and `linarith`; W5.
H3. Milestone 1, last slot of a period: `obtain ⟨hq, hr⟩ : (t + 1) / T1 = t / T1 + 1 ∧ (t + 1) % T1 = 0 :=
    (Nat.div_mod_unique hT1).2 ⟨by rw [Nat.mul_add]; omega, hT1⟩`. The other case has `t / T1` and `t % T1 + 1`.
    Milestone 3: `nlinarith [sq_nonneg (x + 1 - √2)]`. The worst case is `x = √2 - 1`.
    Milestone 4: for `c ≤ x` the product is `(x - c) * (1 - x) ≥ 0`, for `x ≤ c` it is `x * (c - x) ≥ 0`.
    The theorem: `hfree` is `by exact_mod_cast free_slots hT1 hC1 T2`; the last line is `linarith`.
-/
