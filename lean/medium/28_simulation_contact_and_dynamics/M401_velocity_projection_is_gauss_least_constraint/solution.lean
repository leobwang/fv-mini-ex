/- M401 | Velocity projection is Gauss's principle of least constraint | 20 min | velocity constraint, mass metric, Finset.sum_pos', Finset.mul_sum, Finset.sum_congr, orthogonality, mathlib
GOAL
  A system has `n` velocity coordinates `v : Fin n → ℝ` with masses `m i > 0`. One constraint row `J ≠ 0` calls a
  velocity `u` admissible when `∑ i, J i * u i = 0`. `vproj m J v` is `v` corrected by an impulse along `J`, and
  `KEw m u` is the kinetic energy `∑ i, m i * u i ^ 2 / 2`. Prove: `vproj m J v` is admissible; no admissible `u`
  is closer to `v`, measured by the energy of the change (Gauss's principle); the correction never adds energy.

GUIDE
  Entries R1–R13: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M401

-- BEGIN SPEC
/-- The velocity after the constraint impulse: `v - α * (J i / m i)`, with `α` chosen to cancel `J · v`. -/
noncomputable def vproj {n : ℕ} (m J v : Fin n → ℝ) : Fin n → ℝ :=
  fun i => v i - (∑ k, J k * v k) / (∑ k, J k ^ 2 / m k) * (J i / m i)

/-- Kinetic energy of the velocity `u` under the masses `m`. -/
noncomputable def KEw {n : ℕ} (m u : Fin n → ℝ) : ℝ :=
  ∑ i, m i * u i ^ 2 / 2
-- END SPEC

/- SKELETON · vproj_admissible
  Write D for the denominator `∑ k, J k ^ 2 / m k` and α for the whole quotient in `vproj`.
  1. Prove `hD : 0 < D` first, as a fact:                                  `have`
       `J ≠ 0` → some coordinate `i` has `J i ≠ 0`                         R1 → R2
       a sum of terms ≥ 0 with one term > 0 is > 0 (two goals)             R3
       in each goal, bring in the mass that occurs, then read the sign     R4
     Checkpoint, after R3:
       ⊢ ∀ i ∈ Finset.univ, 0 ≤ J i ^ 2 / m i
       ⊢ ∃ i ∈ Finset.univ, 0 < J i ^ 2 / m i
  2. Prove, as a second fact, that the goal's sum is
       `∑ i, J i * v i - α * D`   (write α and D out)
       merge the right side into one sum                                   R5 → R6
       compare the two sums term by term, unfold `vproj`                   R7 → R8 → `ring`
     Checkpoint, after R5 → R6 (Lean prints α written out):
       ⊢ ∑ i, J i * vproj m J v i = ∑ x, (J x * v x - α * (J x ^ 2 / m x))
  3. Rewrite with that fact and cancel D, which is not 0 by step 1:        `rw`, R9 → `ring`
     Checkpoint, after R9:
       ⊢ ∑ i, J i * v i - ∑ k, J k * v k = 0
-/
-- BEGIN SPEC
theorem vproj_admissible {n : ℕ} (m J v : Fin n → ℝ) (hm : ∀ i, 0 < m i) (hJ : J ≠ 0) :
    ∑ i, J i * vproj m J v i = 0 :=
-- END SPEC
  by
    have hD : 0 < ∑ k, J k ^ 2 / m k := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hJ
      rw [Pi.zero_apply] at hi
      apply Finset.sum_pos'
      · intro k _
        have h := hm k
        positivity
      · refine ⟨i, Finset.mem_univ i, ?_⟩
        have h := hm i
        positivity
    have hsplit : ∑ i, J i * vproj m J v i
        = ∑ i, J i * v i - (∑ k, J k * v k) / (∑ k, J k ^ 2 / m k) * ∑ i, J i ^ 2 / m i := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [vproj]
      ring
    rw [hsplit, div_mul_cancel₀ _ hD.ne']
    ring

/-- Pythagoras in the kinetic metric: the correction is orthogonal to the admissible velocities. -/
theorem pythagoras {n : ℕ} (m J v u : Fin n → ℝ) (hm : ∀ i, 0 < m i) (hJ : J ≠ 0)
    (hu : ∑ i, J i * u i = 0) :
    KEw m (u - v) = KEw m (vproj m J v - v) + KEw m (u - vproj m J v) := by
  have hmixed : ∑ i, m i * (vproj m J v i - v i) * (u i - vproj m J v i) = 0 := by
    have h : ∑ i, m i * (vproj m J v i - v i) * (u i - vproj m J v i)
        = -((∑ k, J k * v k) / (∑ k, J k ^ 2 / m k))
          * (∑ i, J i * u i - ∑ i, J i * vproj m J v i) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      have h := hm i  -- WHY: `field_simp` cancels `m i` only if it knows that `m i` is not 0.
      simp only [vproj]
      field_simp
      ring
    rw [h, hu, vproj_admissible m J v hm hJ]
    ring
  have hsum : KEw m (u - v) = KEw m (vproj m J v - v) + KEw m (u - vproj m J v)
      + ∑ i, m i * (vproj m J v i - v i) * (u i - vproj m J v i) := by
    simp only [KEw, Pi.sub_apply]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsum, hmixed]
  ring

theorem KEw_nonneg {n : ℕ} (m a : Fin n → ℝ) (hm : ∀ i, 0 < m i) : 0 ≤ KEw m a := by
  simp only [KEw]
  apply Finset.sum_nonneg
  intro i _
  have h := hm i
  positivity

/- SKELETON · vproj_least
  1. State your own lemma ABOVE this theorem (the next theorem needs it too). It is Pythagoras, with the
     energy of a difference as the squared distance. For every admissible `u`:
       KEw m (u - v) = KEw m (vproj m J v - v) + (one more energy)
     Find the third side. Test case: n = 2, m = (1, 1), J = (0, 1), v = (1, 1), u = (x, 0). Then
     vproj m J v = (1, 0), the left side is ((x - 1) ^ 2 + 1) / 2, and the first energy is 1 / 2.
  2. Prove the lemma in two facts:
       a. The mixed sum is 0: `∑ i, m i * (vproj m J v i - v i) * (w i) = 0`, where `w` is your third side.
          The factor `m i * (vproj m J v i - v i)` is a multiple of `J i`, the same multiple for every i.
          So the sum is a number times (`∑ i, J i * _` - `∑ i, J i * _`), and both of these are 0.
            one sum per side, then term by term                            R6 → R5 → R7
            the terms contain `/ m i`                                      R8 → R10 → `ring`
            then put in the two zeros                                      `rw` → `ring`
       b. The left side is the two energies plus the mixed sum.
            energies → sums of numbers                                     R8 with R11
            one sum per side, then term by term                            R6 → R7 → `ring`
          Put a into b:                                                    `rw` → `ring`
  3. An energy is ≥ 0, whatever the velocity:                              R12, R4
  4. Combine your lemma with step 3:                                       R13
-/
-- BEGIN SPEC
theorem vproj_least {n : ℕ} (m J v : Fin n → ℝ) (hm : ∀ i, 0 < m i) (hJ : J ≠ 0)
    (u : Fin n → ℝ) (hu : ∑ i, J i * u i = 0) :
    KEw m (vproj m J v - v) ≤ KEw m (u - v) :=
-- END SPEC
  by
    have h := pythagoras m J v u hm hJ hu
    have h0 := KEw_nonneg m (u - vproj m J v) hm
    linarith

/- SKELETON · vproj_energy_le
  1. Choose one admissible `u` for which `KEw m (u - v)` has the same value as `KEw m v`.
     Apply your lemma from `vproj_least` to it:                            `have`
     The lemma also asks for a proof that your `u` is admissible:          `simp`
  2. Bring both outer energies into the form of the goal. Prove one equation
     about `KEw m`, for every velocity, and rewrite with it twice:         R8 with R11, `rw … at`
  3. The remaining energy is ≥ 0; combine:                                 R12, R4, R13
-/
-- BEGIN SPEC
theorem vproj_energy_le {n : ℕ} (m J v : Fin n → ℝ) (hm : ∀ i, 0 < m i) (hJ : J ≠ 0) :
    KEw m (vproj m J v) ≤ KEw m v :=
-- END SPEC
  by
    -- WHY: the system at rest, `u = 0`, is admissible, and `0 - v` has the same energy as `v`.
    have h := pythagoras m J v 0 hm hJ (by simp)
    have e : ∀ a : Fin n → ℝ, KEw m (0 - a) = KEw m a := by
      intro a
      simp only [KEw, Pi.sub_apply, Pi.zero_apply, zero_sub, neg_sq]
    rw [e, e] at h
    have h0 := KEw_nonneg m (vproj m J v - v) hm
    linarith

end M401

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. `vproj m J v - v` has coordinates `-α * (J i / m i)`. Weighted by the masses it is `-α * J i`, so it is
    orthogonal to every admissible velocity. A difference of two admissible velocities is admissible.
H2. The lemma, for admissible `u`:
    `KEw m (u - v) = KEw m (vproj m J v - v) + KEw m (u - vproj m J v)`.
    In its proof, `hu` and `vproj_admissible` make the mixed sum 0 (R5, R6, R7, R10). For
    `vproj_energy_le`, take `u := 0`: the system at rest is admissible, and `0 - v` has the energy of `v`.
H3. Denominator: `apply Finset.sum_pos'` (R3); in the second goal, `refine ⟨i, Finset.mem_univ i, ?_⟩`.
    Mixed sum: first prove that it equals
    `-((∑ k, J k * v k) / (∑ k, J k ^ 2 / m k)) * (∑ i, J i * u i - ∑ i, J i * vproj m J v i)` by
    `rw [← Finset.sum_sub_distrib, Finset.mul_sum]`, `apply Finset.sum_congr rfl`, `intro i _`,
    `have h := hm i`, `simp only [vproj]`, `field_simp`, `ring`.
    Rest velocity: `by simp` proves `∑ i, J i * (0 : Fin n → ℝ) i = 0`, and
    `have e : ∀ a : Fin n → ℝ, KEw m (0 - a) = KEw m a := by intro a; simp [KEw]`.
-/
