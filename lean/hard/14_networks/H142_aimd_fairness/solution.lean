/- H142 | AIMD congestion control converges to fairness | 1-1.5 h | networks, congestion control, AIMD, Function.iterate, split_ifs, Nat.ceil, Antitone, Filter.Tendsto, squeeze, mathlib
GOAL
  Two senders share one link. `run α β C x₀ t` is the pair of their rates after `t` cycles of AIMD (see MODEL below).
  `aimd_bounded`: the sum of the rates never exceeds the larger of its initial value and `C + 2 * α`.
  `aimd_fair`: the difference of the two rates tends to 0 as `t → ∞`, however unequal they are at the start.

GUIDE
  Entries R1–R35: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

open Filter Topology

namespace H142

/- MODEL: synchronous cycles; one cycle is one application of `step` (Chiu and Jain's model).
  · The link carries `C` units of data per cycle. A state `x : ℝ × ℝ` holds the sending rates `x.1` and `x.2` of the
    two flows (senders). The sum `x.1 + x.2` is the load; the link is congested when the load is above `C`.
  · AIMD, the rule behind TCP, means "additive increase, multiplicative decrease": in a cycle without congestion both
    flows add `α > 0` to their rate; in a congested cycle both multiply it by `β`, where `0 < β < 1`.
  · `run α β C x₀ t` is the state after `t` cycles, starting from rates `x₀` that are not negative.
  · Both flows get the same signal at the same time: "the load of this cycle is above `C`", or not.
  · Both flows use the same `α` and the same `β`. No flow joins or leaves.
  · Rates are real numbers. `C` may be any real number.
  · `f^[t] x` is `f` applied `t` times to `x`.
-/

-- BEGIN SPEC
-- One cycle: multiplicative decrease if the load is above `C`, additive increase if not.
noncomputable def step (α β C : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  if C < x.1 + x.2 then (β * x.1, β * x.2) else (x.1 + α, x.2 + α)

-- The two rates after `t` cycles.
noncomputable def run (α β C : ℝ) (x₀ : ℝ × ℝ) (t : ℕ) : ℝ × ℝ :=
  (step α β C)^[t] x₀
-- END SPEC

/- SKELETON · run_succ   (milestone 1: used by every proof that looks at one cycle)
  1. Unfold `run`, then move the last step to the front                                     R1, R2
-/
-- MILESTONE (optional: change or delete)
theorem run_succ (α β C : ℝ) (x₀ : ℝ × ℝ) (t : ℕ) :
    run α β C x₀ (t + 1) = step α β C (run α β C x₀ t) := by
  unfold run
  rw [Function.iterate_succ_apply']

/- SKELETON · nonneg   (milestone 2: used by `aimd_bounded` and `congestion_soon`)
  1. Induction on `t`                                                                       R3
  2. zero: `run α β C x₀ 0` is `x₀` by definition, so `exact` accepts `h1` and `h2`
  3. succ: take `ih` apart BEFORE you rewrite the goal                                      R4
           milestone 1, then the definition of `step`                                       rw
           one goal per branch of the `if`                                                  R5
           both parts, in both branches                                                     R6
-/
-- MILESTONE (optional: change or delete)
theorem nonneg (α β C : ℝ) (x₀ : ℝ × ℝ) (hα : 0 < α) (hβ0 : 0 < β) (h1 : 0 ≤ x₀.1)
    (h2 : 0 ≤ x₀.2) (t : ℕ) : 0 ≤ (run α β C x₀ t).1 ∧ 0 ≤ (run α β C x₀ t).2 := by
  induction t with
  | zero =>
    exact ⟨h1, h2⟩
  | succ t ih =>
    obtain ⟨ih1, ih2⟩ := ih
    rw [run_succ, step]
    split_ifs with h
    · constructor <;> positivity
    · constructor <;> positivity

/- SKELETON · aimd_bounded
  Replace the `sorry` by `by` and indented tactics.
  1. Induction on `t`                                                                       R3
  2. zero: the initial load is the left argument of `max`                                   R7
  3. succ: get `hx`, `hy` (both rates are ≥ 0 at time `t`) from milestone 2                 R4
           milestone 1, the definition of `step`, one goal per branch                       rw, R5
       congested: the load shrinks, so `ih` is enough                                       R8, R9
           checkpoint: ⊢ β * (run α β C x₀ t).1 + β * (run α β C x₀ t).2 ≤
                           (run α β C x₀ t).1 + (run α β C x₀ t).2
           factor out `β`; a factor `β ≤ 1` does not increase a number that is ≥ 0          R10 → R11, R12
       not congested: use the right argument of `max`                                       R13, R9
           checkpoint: h : ¬C < (run α β C x₀ t).1 + (run α β C x₀ t).2
                       ⊢ (run α β C x₀ t).1 + α + ((run α β C x₀ t).2 + α) ≤ C + 2 * α
           finish                                                                           R14
-/
-- BEGIN SPEC
theorem aimd_bounded (α β C : ℝ) (x₀ : ℝ × ℝ) (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1)
    (h1 : 0 ≤ x₀.1) (h2 : 0 ≤ x₀.2) (t : ℕ) :
    (run α β C x₀ t).1 + (run α β C x₀ t).2 ≤ max (x₀.1 + x₀.2) (C + 2 * α) :=
-- END SPEC
  by
    induction t with
    | zero =>
      exact le_max_left _ _
    | succ t ih =>
      obtain ⟨hx, hy⟩ := nonneg α β C x₀ hα hβ0 h1 h2 t
      rw [run_succ, step]
      split_ifs with h
      · refine le_trans ?_ ih
        dsimp only
        rw [← mul_add]
        exact mul_le_of_le_one_left (add_nonneg hx hy) hβ1.le
      · apply le_max_of_le_right
        dsimp only
        linarith

/- SKELETON · gap_step   (milestone 3: used twice by `contract`)
  The gap is `|(run α β C x₀ t).1 - (run α β C x₀ t).2|`. No induction: this is about one cycle.
  1. Milestone 1 and the definition of `step`, then one goal per branch                     rw, R5, R9
  2. congested:
       checkpoint: ⊢ |β * (run α β C x₀ t).1 - β * (run α β C x₀ t).2| =
                       β * |(run α β C x₀ t).1 - (run α β C x₀ t).2|
       factor out `β`, then move it out of the absolute value                               R10 → R15
  3. not congested: the two `α` cancel                                                      R16
-/
-- MILESTONE (optional: change or delete)
theorem gap_step (α β C : ℝ) (x₀ : ℝ × ℝ) (hβ0 : 0 < β) (t : ℕ) :
    |(run α β C x₀ (t + 1)).1 - (run α β C x₀ (t + 1)).2| =
      if C < (run α β C x₀ t).1 + (run α β C x₀ t).2
      then β * |(run α β C x₀ t).1 - (run α β C x₀ t).2|
      else |(run α β C x₀ t).1 - (run α β C x₀ t).2| := by
  rw [run_succ, step]
  split_ifs with h
  · dsimp only
    rw [← mul_sub, abs_mul, abs_of_pos hβ0]
  · dsimp only
    rw [add_sub_add_right_eq_sub]

-- A number of cycles in which congestion must occur (`congestion_soon`). `⌈r⌉₊` is the least natural number ≥ r.
-- Not frozen: change it together with the milestones if you prefer another bound.
noncomputable def window (α C : ℝ) : ℕ := ⌈C / (2 * α)⌉₊ + 2

/- SKELETON · congestion_soon   (milestone 4: used by `contract`)
  Without congestion the load grows by `2 * α` per cycle, and it cannot do that for a whole window.
  1. Unfold `window`, then assume the opposite                                              R1, R17
       hno : ∀ (u : ℕ), t ≤ u → u < t + (⌈C / (2 * α)⌉₊ + 2) →
               (run α β C x₀ u).1 + (run α β C x₀ u).2 ≤ C
  2. The growth, as a fact of its own:
       grow : ∀ j : ℕ, j ≤ ⌈C / (2 * α)⌉₊ + 1 →
                2 * α * j ≤ (run α β C x₀ (t + j)).1 + (run α β C x₀ (t + j)).2
     `intro j hj`, then induction on `j`                                                    R3
       zero: the left side is 0, and both rates are ≥ 0 (milestone 2)                       R18, R25, R12
       succ: `ih` asks for `j ≤ …` first; `hno` at time `t + j` says "not congested"        R19
             write `t + (j + 1)` as `t + j + 1`; milestone 1; `step`; choose the else-branch   rw [←], R20
               checkpoint, after R18:
                 ⊢ 2 * α * (↑j + 1) ≤ (run α β C x₀ (t + j)).1 + α + ((run α β C x₀ (t + j)).2 + α)
             finish                                                                         R14
  3. The contradiction is at the last cycle, `j = ⌈C / (2 * α)⌉₊ + 1`: use `grow` and `hno` there.
     The ceiling is at least `C / (2 * α)`; clear the division                              R21 → R22
       checkpoint: hceil : C ≤ ↑⌈C / (2 * α)⌉₊ * (2 * α)
     Push the cast in the fact from `grow`, then finish                                     R18, R14
-/
-- MILESTONE (optional: change or delete)
theorem congestion_soon (α β C : ℝ) (x₀ : ℝ × ℝ) (hα : 0 < α) (hβ0 : 0 < β) (h1 : 0 ≤ x₀.1)
    (h2 : 0 ≤ x₀.2) (t : ℕ) :
    ∃ u, t ≤ u ∧ u < t + window α C ∧ C < (run α β C x₀ u).1 + (run α β C x₀ u).2 := by
  unfold window
  by_contra! hno
  have grow : ∀ j : ℕ, j ≤ ⌈C / (2 * α)⌉₊ + 1 →
      2 * α * j ≤ (run α β C x₀ (t + j)).1 + (run α β C x₀ (t + j)).2 := by
    intro j hj
    induction j with
    | zero =>
      obtain ⟨hx, hy⟩ := nonneg α β C x₀ hα hβ0 h1 h2 t
      push_cast
      rw [mul_zero, add_zero]
      exact add_nonneg hx hy
    | succ j ih =>
      have hj' := ih (by omega)
      have hle := hno (t + j) (by omega) (by omega)
      rw [← add_assoc, run_succ, step, if_neg (not_lt.mpr hle)]
      push_cast
      linarith
  have hlast := grow _ le_rfl
  have hle := hno (t + (⌈C / (2 * α)⌉₊ + 1)) (by omega) (by omega)
  have hceil : C / (2 * α) ≤ ⌈C / (2 * α)⌉₊ := Nat.le_ceil _
  rw [div_le_iff₀ (by positivity)] at hceil
  push_cast at hlast
  linarith

/- SKELETON · contract   (milestone 5: used by `aimd_fair`)
  After `k` windows the gap has been multiplied by `β` at least `k` times.
  1. First, BEFORE the induction, the gap never grows:
       hmono : Antitone (fun s => |(run α β C x₀ s).1 - (run α β C x₀ s).2|)
     It is enough to compare `s + 1` with `s`                                               R23
     Rewrite with milestone 3, one goal per branch                                          rw, R5
       checkpoint (congested): ⊢ β * |(run α β C x₀ s).1 - (run α β C x₀ s).2| ≤
                                   |(run α β C x₀ s).1 - (run α β C x₀ s).2|                R11, R12
  2. Induction on `k`, for every `t`                                                        R24
       zero: `β ^ 0 = 1`, then `hmono` from 0 to `t`                                        R25, R26
       succ: milestone 4 at the START of window number `k` gives a congested cycle `u`      R4
             hs : the gap at `u + 1` is `β` times the gap at `u` (milestone 3)              R20
             in `ht`, multiply out `(k + 1) * window α C`                                   R25
               checkpoint: ht : k * window α C + window α C ≤ t
                           hu : k * window α C ≤ u
                           hut : u < k * window α C + window α C
             so `u + 1 ≤ t`. Chain, with g for the gap:                                     R27
               g t ≤ g (u + 1)              `hmono`                                         R26, R19
               _   = β * g u                `hs`
               _   ≤ β * (β ^ k * g 0)      `ih u hu`                                       R28
               _   = β ^ (k + 1) * g 0      `ring`
-/
-- MILESTONE (optional: change or delete)
theorem contract (α β C : ℝ) (x₀ : ℝ × ℝ) (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1)
    (h1 : 0 ≤ x₀.1) (h2 : 0 ≤ x₀.2) (k t : ℕ) (ht : k * window α C ≤ t) :
    |(run α β C x₀ t).1 - (run α β C x₀ t).2| ≤ β ^ k * |x₀.1 - x₀.2| := by
  have hmono : Antitone (fun s => |(run α β C x₀ s).1 - (run α β C x₀ s).2|) := by
    apply antitone_nat_of_succ_le
    intro s
    rw [gap_step α β C x₀ hβ0]
    split_ifs with h
    · exact mul_le_of_le_one_left (abs_nonneg _) hβ1.le
    · exact le_rfl
  induction k generalizing t with
  | zero =>
    rw [pow_zero, one_mul]
    exact hmono (Nat.zero_le t)
  | succ k ih =>
    obtain ⟨u, hu, hut, hc⟩ := congestion_soon α β C x₀ hα hβ0 h1 h2 (k * window α C)
    have hs := gap_step α β C x₀ hβ0 u
    rw [if_pos hc] at hs
    rw [add_one_mul] at ht
    calc |(run α β C x₀ t).1 - (run α β C x₀ t).2|
        ≤ |(run α β C x₀ (u + 1)).1 - (run α β C x₀ (u + 1)).2| := hmono (by omega)
      _ = β * |(run α β C x₀ u).1 - (run α β C x₀ u).2| := hs
      _ ≤ β * (β ^ k * |x₀.1 - x₀.2|) := mul_le_mul_of_nonneg_left (ih u hu) hβ0.le
      _ = β ^ (k + 1) * |x₀.1 - x₀.2| := by ring

/- SKELETON · aimd_fair
  At time `t`, `t / window α C` whole windows are over (division in ℕ, rounded down). So milestone 5 bounds the
  gap by `β ^ (t / window α C) * |x₀.1 - x₀.2|`, and this bound tends to 0.
  1. hN : window α C ≠ 0                                                                    R1, R19
  2. Build the limit of the bound forward, as a hypothesis `hbound`:
       `β ^ n → 0`, compose with `t / window α C → ∞`, multiply by a constant               R29, R30, R31, R32
         checkpoint: hbound : Tendsto (fun x => ((fun n => β ^ n) ∘ fun x => x / window α C) x * |x₀.1 - x₀.2|)
                                atTop (𝓝 0)
  3. A function whose norm is below such a bound tends to 0                                 R33
         checkpoint, after `intro t`: ⊢ ‖(run α β C x₀ t).1 - (run α β C x₀ t).2‖ ≤
                                          ((fun n => β ^ n) ∘ fun x => x / window α C) t * |x₀.1 - x₀.2|
     The norm of a real number is its absolute value; `apply` milestone 5                   R34
         checkpoint: ⊢ (fun x => x / window α C) t * window α C ≤ t                         R35
-/
-- BEGIN SPEC
theorem aimd_fair (α β C : ℝ) (x₀ : ℝ × ℝ) (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1)
    (h1 : 0 ≤ x₀.1) (h2 : 0 ≤ x₀.2) :
    Tendsto (fun t => (run α β C x₀ t).1 - (run α β C x₀ t).2) atTop (𝓝 0) :=
-- END SPEC
  by
    have hN : window α C ≠ 0 := by
      unfold window
      omega
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1
    have hbound := (hpow.comp (Nat.tendsto_div_const_atTop hN)).mul_const |x₀.1 - x₀.2|
    rw [zero_mul] at hbound
    apply squeeze_zero_norm _ hbound
    intro t
    rw [Real.norm_eq_abs]
    apply contract α β C x₀ hα hβ0 hβ1 h1 h2
    exact Nat.div_mul_le_self t _

end H142

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Look at the gap `|rate 1 - rate 2|`. What does an additive increase do to it? And a multiplicative decrease? So
    you need infinitely many decreases, and a bound on the time between two of them. For `aimd_bounded`: in which
    branch of `step` can the load grow, and how large was it before that cycle?
H2. `aimd_bounded`: induction (R3), `split_ifs` (R5); congested: `le_trans` with `ih` (R8); not congested: the load was
    at most `C` (R13, R14). `congestion_soon`: `by_contra!` (R17), a lower bound on the load by induction on `j`, then
    the ceiling (R21, R22). `contract`: the gap is antitone (R23), then induction on `k` generalizing `t` (R24).
    `aimd_fair`: use `contract` with `k = t / window α C`, and squeeze (R33).
H3. Congested branch of `aimd_bounded`: `rw [← mul_add]; exact mul_le_of_le_one_left (add_nonneg hx hy) hβ1.le`.
    `congestion_soon`, succ: `have hle := hno (t + j) (by omega) (by omega)`, then
    `rw [← add_assoc, run_succ, step, if_neg (not_lt.mpr hle)]; push_cast; linarith`.
    `contract`, succ: `obtain ⟨u, hu, hut, hc⟩ := congestion_soon α β C x₀ hα hβ0 h1 h2 (k * window α C)`, then
    `have hs := gap_step α β C x₀ hβ0 u; rw [if_pos hc] at hs`.
    `aimd_fair`: `have hbound := ((tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1).comp
    (Nat.tendsto_div_const_atTop hN)).mul_const |x₀.1 - x₀.2|`, then `rw [zero_mul] at hbound` and
    `apply squeeze_zero_norm _ hbound`.
-/
