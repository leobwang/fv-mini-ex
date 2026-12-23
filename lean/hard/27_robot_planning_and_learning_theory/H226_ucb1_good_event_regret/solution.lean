/- H226 | UCB1 with two arms: logarithmic pulls of the bad arm on the good event | 45-75 min | bandits, UCB1, regret, Finset.filter, Finset.card, Nat.le_induction, Real.sqrt, Real.log, mathlib
GOAL
  A robot has two grasps, called arms 0 and 1. Each pull of arm `i` gives a random reward with unknown mean `μ i`,
  and arm 1 is the worse one: `μ 1 < μ 0`. In each round `t = 0, 1, 2, …` the robot pulls one arm, `pulls t`.
  `cnt pulls i t` counts the pulls of arm `i` in the rounds before `t`, and `est i t` is the robot's estimate of
  `μ i` at round `t`. The rule UCB1 (`IsUCB`) pulls each arm once. Then it always pulls the arm with the larger
  index: the estimate plus the bonus `√(2 log t / n)`, where `log` is the natural logarithm and `n` is the number of
  pulls of that arm. A tie goes to arm 0.
  `GoodEvent` assumes that from round 2 on every estimate is within its bonus of the true mean. With this assumption
  nothing is random: you prove the deterministic half of the standard UCB1 analysis. The other half, which bounds the
  probability of a violation in each round, is not proved.
  `bad_pulls_le`: before round `T`, arm 1 was pulled at most `8 log T / (μ 0 - μ 1)² + 1` times.
  `regret_le`: the pseudo-regret, which is the gap `μ 0 - μ 1` times that count, grows only like `log T`.

GUIDE
  Entries R1–R22: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace H226

-- BEGIN SPEC
/-- how often arm `i` was pulled in the rounds `0, …, t - 1` -/
def cnt (pulls : ℕ → Fin 2) (i : Fin 2) (t : ℕ) : ℕ :=
  ((Finset.range t).filter fun s => pulls s = i).card

/-- the confidence radius after `n` pulls, at round `t` -/
noncomputable def bonus (n t : ℕ) : ℝ := √(2 * Real.log t / n)

/-- the upper confidence bound of arm `i` at round `t` -/
noncomputable def index (est : Fin 2 → ℕ → ℝ) (pulls : ℕ → Fin 2) (i : Fin 2) (t : ℕ) : ℝ :=
  est i t + bonus (cnt pulls i t) t

/-- `pulls` follows UCB1: arm 0, then arm 1, then the larger index, with ties to arm 0 -/
def IsUCB (pulls : ℕ → Fin 2) (est : Fin 2 → ℕ → ℝ) : Prop :=
  pulls 0 = 0 ∧ pulls 1 = 1 ∧
    ∀ t, 2 ≤ t → (pulls t = 0 ↔ index est pulls 1 t ≤ index est pulls 0 t)

/-- from round 2 on, every estimate is within its confidence radius of the true mean -/
def GoodEvent (μ : Fin 2 → ℝ) (est : Fin 2 → ℕ → ℝ) (pulls : ℕ → Fin 2) : Prop :=
  ∀ i t, 2 ≤ t → |est i t - μ i| ≤ bonus (cnt pulls i t) t
-- END SPEC

/- SKELETON · cnt_succ   (milestone 1: used by `bad_pulls_le`)
  One more round adds 1 to the count of the arm that was pulled.
  1. Open the definition, take round `t` out of the range, then out of
     the filter:                                                               R1 → R2 → R3
       checkpoint: the left side is `(if pulls t = i then insert t … else …).card`
  2. Two cases, by the condition of the `if`:                                  R4
  3. Pulled: the set has one new element. Show that it is new:                 R5, `simp`
  4. Not pulled: both sides agree by computation:                              `rfl`
-/
-- MILESTONE (optional: change or delete)
theorem cnt_succ (pulls : ℕ → Fin 2) (i : Fin 2) (t : ℕ) :
    cnt pulls i (t + 1) = cnt pulls i t + (if pulls t = i then 1 else 0) := by
  unfold cnt
  rw [Finset.range_add_one]
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    simp
  · rfl

/- SKELETON · cnt_pos   (milestone 2: used by milestone 4)
  1. Open the definition. A count is positive when the set is nonempty:        R1, R6
       checkpoint: ⊢ {s ∈ Finset.range t | pulls s = 1}.Nonempty
  2. Name a round in which arm 1 was pulled for sure, and write its
     membership as two facts:                                                  R7
  3. One fact is arithmetic, the other is a part of `hU`:                      R8, R9
-/
-- MILESTONE (optional: change or delete)
theorem cnt_pos {pulls : ℕ → Fin 2} {est : Fin 2 → ℕ → ℝ} (hU : IsUCB pulls est)
    {t : ℕ} (ht : 2 ≤ t) : 1 ≤ cnt pulls 1 t := by
  unfold cnt
  apply Finset.card_pos.mpr
  refine ⟨1, ?_⟩
  rw [Finset.mem_filter, Finset.mem_range]
  exact ⟨by omega, hU.2.1⟩

/- SKELETON · gap_lt_bonus   (milestone 3: used by milestone 4)
  On paper: the index of arm 0 is at least `μ 0`, and the index of arm 1 is at
  most `μ 1` plus two bonuses. The rule chose arm 1, so its index is larger.
  1. State what the rule says about round `t`, and prove it:
       hlt : index est pulls 0 t < index est pulls 1 t
     as a negated `≤`, then with the rule `hU.2.2 t ht`:                       R10 → R9
       checkpoint: ⊢ ¬pulls t = 0
     then `rw [hp]` and `decide`.
  2. The good event at `t`, for arm 0 and for arm 1, as two `∧` facts:         R11, twice
       h0 : -bonus (cnt pulls 0 t) t ≤ est 0 t - μ 0 ∧ est 0 t - μ 0 ≤ bonus (cnt pulls 0 t) t
  3. Open `index` in `hlt`:                                                    R1
  4. Which half of `h0` and which half of `h1` do you need? Add them up:       R12
-/
-- MILESTONE (optional: change or delete)
theorem gap_lt_bonus {μ : Fin 2 → ℝ} {est : Fin 2 → ℕ → ℝ} {pulls : ℕ → Fin 2}
    (hU : IsUCB pulls est) (hG : GoodEvent μ est pulls) {t : ℕ} (ht : 2 ≤ t)
    (hp : pulls t = 1) : μ 0 - μ 1 < 2 * bonus (cnt pulls 1 t) t := by
  have hlt : index est pulls 0 t < index est pulls 1 t := by
    rw [← not_le]
    rw [← hU.2.2 t ht]
    rw [hp]
    decide
  have h0 := abs_le.mp (hG 0 t ht)
  have h1 := abs_le.mp (hG 1 t ht)
  unfold index at hlt
  linarith [h0.1, h1.2]

/- SKELETON · pull_bad_bound   (milestone 4: used by `bad_pulls_le`)
  Solve milestone 3 for the count.
  1. Collect three facts:
       hgap : μ 0 - μ 1 < 2 * bonus (cnt pulls 1 t) t                          milestone 3
       hΔ : 0 < μ 0 - μ 1                                                      R13
       hn : (0 : ℝ) < cnt pulls 1 t                                            R13, milestone 2
  2. Open `bonus` in `hgap`, then get the root alone on one side:              R1, R12
       hhalf : (μ 0 - μ 1) / 2 < √(2 * Real.log t / cnt pulls 1 t)
  3. Square away the root:                                                     R14
       hhalf : ((μ 0 - μ 1) / 2) ^ 2 < 2 * Real.log ↑t / ↑(cnt pulls 1 t)
  4. Multiply out the denominator in `hhalf`, then the one in the goal:        R15, twice
       checkpoint: hhalf : ((μ 0 - μ 1) / 2) ^ 2 * ↑(cnt pulls 1 t) < 2 * Real.log ↑t
                   ⊢ ↑(cnt pulls 1 t) * (μ 0 - μ 1) ^ 2 < 8 * Real.log ↑t
  5. The goal is 4 times `hhalf`:                                              R12
-/
-- MILESTONE (optional: change or delete)
theorem pull_bad_bound {μ : Fin 2 → ℝ} {est : Fin 2 → ℕ → ℝ} {pulls : ℕ → Fin 2}
    (hU : IsUCB pulls est) (hG : GoodEvent μ est pulls) (hμ : μ 1 < μ 0) {t : ℕ} (ht : 2 ≤ t)
    (hp : pulls t = 1) : (cnt pulls 1 t : ℝ) < 8 * Real.log t / (μ 0 - μ 1) ^ 2 := by
  have hgap := gap_lt_bonus hU hG ht hp
  have hΔ : 0 < μ 0 - μ 1 := sub_pos.mpr hμ
  have hn : (0 : ℝ) < cnt pulls 1 t := Nat.cast_pos.mpr (cnt_pos hU ht)
  unfold bonus at hgap
  have hhalf : (μ 0 - μ 1) / 2 < √(2 * Real.log t / cnt pulls 1 t) := by linarith
  rw [Real.lt_sqrt (by linarith)] at hhalf
  rw [lt_div_iff₀ hn] at hhalf
  rw [lt_div_iff₀ (pow_pos hΔ 2)]
  linarith

/- SKELETON · bad_pulls_le   (after milestones 1 and 4)
  Replace the `sorry` by `by` and indented tactics.
  1. Induction on `T`, starting at 2:                                          R16
  2. Base case.
       h2 : cnt pulls 1 2 = 1
     from milestone 1 used twice, then `rw` with the first two parts of `hU`:  R9
       checkpoint: ⊢ ((cnt pulls 1 0 + if 0 = 1 then 1 else 0) + if 1 = 1 then 1 else 0) = 1
     then `simp [cnt]`. Put `h2` into the goal, with `Nat.cast_one`:           R20
       hpos : 0 ≤ 8 * Real.log (2 : ℕ) / (μ 0 - μ 1) ^ 2                       R19
     and add up:                                                               R12
  3. Step from `t` to `t + 1`. First, the bound grows with `t`:
       hlog : Real.log t ≤ Real.log (t + 1 : ℕ)                                R17, R19, R20
       hmono : 8 * Real.log t / (μ 0 - μ 1) ^ 2 ≤ 8 * Real.log (t + 1 : ℕ) / (μ 0 - μ 1) ^ 2
     where `hmono` follows from `hlog`:                                        R18
  4. Rewrite the count with milestone 1 and split the `if`:                    R4
       arm 1 was pulled: which bound on the OLD count do you have now?
         milestone 4, then move the cast inside, then add up                   R20, R12
         checkpoint: ⊢ ↑(cnt pulls 1 t) + 1 ≤ 8 * Real.log ↑(t + 1) / (μ 0 - μ 1) ^ 2 + 1
       arm 0 was pulled: `rw [add_zero]`, then `ih` and `hmono`                R12
-/
-- BEGIN SPEC
theorem bad_pulls_le {μ : Fin 2 → ℝ} {est : Fin 2 → ℕ → ℝ} {pulls : ℕ → Fin 2}
    (hU : IsUCB pulls est) (hG : GoodEvent μ est pulls) (hμ : μ 1 < μ 0) {T : ℕ} (hT : 2 ≤ T) :
    (cnt pulls 1 T : ℝ) ≤ 8 * Real.log T / (μ 0 - μ 1) ^ 2 + 1 :=
-- END SPEC
  by
    induction T, hT using Nat.le_induction with
    | base =>
      have h2 : cnt pulls 1 2 = 1 := by
        rw [cnt_succ, cnt_succ, hU.1, hU.2.1]
        simp [cnt]
      rw [h2, Nat.cast_one]
      have hpos : 0 ≤ 8 * Real.log (2 : ℕ) / (μ 0 - μ 1) ^ 2 := by positivity
      linarith
    | succ t ht ih =>
      have hlog : Real.log t ≤ Real.log (t + 1 : ℕ) := by
        apply Real.log_le_log
        · positivity
        · exact Nat.cast_le.mpr (Nat.le_succ t)
      have hmono : 8 * Real.log t / (μ 0 - μ 1) ^ 2 ≤ 8 * Real.log (t + 1 : ℕ) / (μ 0 - μ 1) ^ 2 := by
        gcongr
      rw [cnt_succ]
      split_ifs with hp
      · -- WHY: `ih` is useless here (it would give + 2). The pull itself bounds the old count.
        have hb := pull_bad_bound hU hG hμ ht hp
        rw [Nat.cast_add, Nat.cast_one]
        linarith
      · rw [add_zero]
        linarith

/- SKELETON · regret_le   (after `bad_pulls_le`)
  1. The gap is positive:                                                      R13
       hΔ : 0 < μ 0 - μ 1
  2. Multiply `bad_pulls_le` by the gap:                                       R21
       h : (μ 0 - μ 1) * ↑(cnt pulls 1 T) ≤ (μ 0 - μ 1) * (8 * Real.log ↑T / (μ 0 - μ 1) ^ 2 + 1)
  3. The right side of `h` equals the right side of the goal. State this
     equation as a `have` and cancel the fractions:                            R22
  4. `rw` with it in `h`, and `exact`.
-/
-- BEGIN SPEC
theorem regret_le {μ : Fin 2 → ℝ} {est : Fin 2 → ℕ → ℝ} {pulls : ℕ → Fin 2}
    (hU : IsUCB pulls est) (hG : GoodEvent μ est pulls) (hμ : μ 1 < μ 0) {T : ℕ} (hT : 2 ≤ T) :
    (μ 0 - μ 1) * (cnt pulls 1 T : ℝ) ≤ 8 * Real.log T / (μ 0 - μ 1) + (μ 0 - μ 1) :=
-- END SPEC
  by
    have hΔ : 0 < μ 0 - μ 1 := sub_pos.mpr hμ
    have h := mul_le_mul_of_nonneg_left (bad_pulls_le hU hG hμ hT) hΔ.le
    have he : (μ 0 - μ 1) * (8 * Real.log T / (μ 0 - μ 1) ^ 2 + 1)
        = 8 * Real.log T / (μ 0 - μ 1) + (μ 0 - μ 1) := by
      field_simp
    rw [he] at h
    exact h

end H226

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Look at the rounds in which arm 1 is pulled. In such a round its index won, although `μ 1 < μ 0`, so its bonus
    must still be large. A large bonus means a small count. So the count can only grow while it is small, and at the
    last pull of arm 1 it was below `8 log t / (μ 0 - μ 1)²`.
H2. Milestone 3 uses the lower half of the good event for arm 0 and the upper half for arm 1 (R11, R12); the bonus of
    arm 0 cancels. Milestone 4 is R14, then R15 twice. `bad_pulls_le` is R16 with milestone 1 in the step. When arm 1
    is pulled, use milestone 4 and not `ih`. When it is not, use `ih`. Both need R17 and R18 to go from `t` to `t + 1`.
H3. Milestone 3 ends with `linarith [h0.1, h1.2]`. In milestone 4 the root goes away with
    `rw [Real.lt_sqrt (by linarith)] at hhalf`, `rw [lt_div_iff₀ hn] at hhalf`, `rw [lt_div_iff₀ (pow_pos hΔ 2)]`.
    `bad_pulls_le` starts with `induction T, hT using Nat.le_induction with`. Its step is `rw [cnt_succ]`,
    `split_ifs with hp`, and in the first case `have hb := pull_bad_bound hU hG hμ ht hp`,
    `rw [Nat.cast_add, Nat.cast_one]`, `linarith`.
    `regret_le`: `mul_le_mul_of_nonneg_left (bad_pulls_le hU hG hμ hT) hΔ.le`, then `field_simp` for the equation.
-/
