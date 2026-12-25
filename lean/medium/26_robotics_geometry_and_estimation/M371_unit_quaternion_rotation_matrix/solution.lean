/- M371 | Unit quaternions: rotation matrix, composition, kernel {1, -1} | 15-20 min | Quaternion, normSq, rotation matrix, specialOrthogonalGroup, det_fin_three, ring, nlinarith, mathlib
GOAL
  A quaternion `q = a + b·i + c·j + d·k` stores a robot's orientation (attitude); `qmat q` is its 3×3 matrix.
  Prove: if `normSq q = a² + b² + c² + d²` is 1, `qmat q` is a rotation (in SO(3)); `qmat` turns products into
  products; `q` and `-q` give the same matrix, and only `1` and `-1` give the identity.
  So exactly two unit quaternions stand for each rotation that `qmat` reaches (the "double cover" of SO(3)). That it
  reaches every rotation is true, but not claimed here.

GUIDE
  Entries R1–R24: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

open Matrix Quaternion

namespace M371

/- `q.re`, `q.imI`, `q.imJ`, `q.imK` are the coordinates `a`, `b`, `c`, `d`. `qmat q` sends a vector `v` to
   `q v q*` (`q*` = conjugate of `q`). That formula is not part of a statement, and neither is the fact that
   every rotation is `qmat q` for some `q`. -/
-- BEGIN SPEC
def qmat (q : ℍ[ℝ]) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![q.re ^ 2 + q.imI ^ 2 - q.imJ ^ 2 - q.imK ^ 2,
       2 * (q.imI * q.imJ - q.re * q.imK), 2 * (q.imI * q.imK + q.re * q.imJ);
     2 * (q.imI * q.imJ + q.re * q.imK),
       q.re ^ 2 - q.imI ^ 2 + q.imJ ^ 2 - q.imK ^ 2, 2 * (q.imJ * q.imK - q.re * q.imI);
     2 * (q.imI * q.imK - q.re * q.imJ),
       2 * (q.imJ * q.imK + q.re * q.imI), q.re ^ 2 - q.imI ^ 2 - q.imJ ^ 2 + q.imK ^ 2]
-- END SPEC

/- SKELETON · qmat_mem_SO3
  1. Two identities that hold for EVERY quaternion, unit or not:                R1
       h : (qmat q)ᵀ * qmat q = normSq q ^ 2 • 1
         proof: write `normSq q` in coordinates                                R2
                matrix equation → nine entry goals                             R3, R4
                evaluate the entries; `simp` leaves nine polynomial identities  R5–R9
                close them all                                                 R10
       hdet : (qmat q).det = normSq q ^ 3
         proof: R2, then expand the determinant and unfold                     R11 with R5
                one polynomial identity is left                                R10
  2. Membership → an equation and a determinant:                               R12, R13
  3. Split the `∧`:                                                            refine ⟨?_, ?_⟩
  4. Substitute the identity, then `normSq q = 1`; remove the powers of 1:
       first goal                                                              rw [h], rw [hq], R14, R15
       second goal                                                             rw [hdet], rw [hq], R14
-/
-- BEGIN SPEC
theorem qmat_mem_SO3 (q : ℍ[ℝ]) (hq : Quaternion.normSq q = 1) :
    qmat q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
-- END SPEC
  by
    have h : (qmat q)ᵀ * qmat q = normSq q ^ 2 • 1 := by
      rw [normSq_def']
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [qmat, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
    have hdet : (qmat q).det = normSq q ^ 3 := by
      rw [normSq_def']
      simp [qmat, Matrix.det_fin_three]
      ring
    rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff']
    refine ⟨?_, ?_⟩
    · rw [h, hq, one_pow, one_smul]
    · rw [hdet, hq, one_pow]

/- SKELETON · qmat_mul
  1. Matrix equation → nine entry goals:                                       R3, R4
  2. Evaluate the entries on both sides. The coordinates of `p * q` appear
     (R16, applied by `simp` itself); nine polynomial identities are left:      R5, R7, R8 with R16
  3. Close them all:                                                           R10
-/
-- BEGIN SPEC
theorem qmat_mul (p q : ℍ[ℝ]) : qmat (p * q) = qmat p * qmat q :=
-- END SPEC
  by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [qmat, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/- SKELETON · qmat_double_cover
  1. Split the `∧`:                                                            refine ⟨?_, ?_⟩
  2. First goal: every entry has degree 2, so the signs cancel in pairs:        R5 with R17
  3. Second goal: `intro hq h`, then write `hq` in coordinates:                 R2 (at hq)
  4. Read two diagonal entries off `h`:                                        R1
       h0 : qmat q 0 0 = 1,  h1 : qmat q 1 1 = 1          proof: rw [h], R18
     and turn both into equations between coordinates:                         R19
  5. The three imaginary coordinates vanish:                                   R1
       hb : q.imI = 0,  hc : q.imJ = 0,  hd : q.imK = 0    proof: R20 for each
  6. Only the real part is left in `hq`:                                       rw [hb, hc, hd] at hq
       ha : q.re ^ 2 = 1                                  proof: R21
  7. Two values for `q.re`, so two cases:                                      R22, R23
  8. In each case pick the side, then compare the four coordinates:            left / right, R24
-/
-- BEGIN SPEC
theorem qmat_double_cover (q : ℍ[ℝ]) :
    qmat (-q) = qmat q ∧
      (Quaternion.normSq q = 1 → qmat q = 1 → q = 1 ∨ q = -1) :=
-- END SPEC
  by
    refine ⟨?_, ?_⟩
    · simp [qmat]
    · intro hq h
      rw [normSq_def'] at hq
      have h0 : qmat q 0 0 = 1 := by rw [h, one_apply_eq]
      have h1 : qmat q 1 1 = 1 := by rw [h, one_apply_eq]
      simp [qmat] at h0 h1
      have hb : q.imI = 0 := by nlinarith
      have hc : q.imJ = 0 := by nlinarith
      have hd : q.imK = 0 := by nlinarith
      rw [hb, hc, hd] at hq
      have ha : q.re ^ 2 = 1 := by linarith
      rw [sq_eq_one_iff] at ha
      rcases ha with ha | ha
      · left
        ext <;> simp [ha, hb, hc, hd]
      · right
        ext <;> simp [ha, hb, hc, hd]

end M371

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Everything is a polynomial identity in the four coordinates. `ring` proves such identities but does
    not use hypotheses (R10), so ask what `(qmat q)ᵀ * qmat q` and `(qmat q).det` are when `q` is NOT a unit.
    For the last part, compare the diagonal of `qmat q = 1` with `normSq q = 1`.
H2. For any `q`, the product is `normSq q ^ 2 • 1` and the determinant is `normSq q ^ 3`. Prove both first
    (R2–R11), then substitute `hq` (R12–R15). For the kernel, entry (0, 0) and `hq` differ by
    `2 * (c² + d²) = 0`, and entry (1, 1) and `hq` by `2 * (b² + d²) = 0`; R20 does the rest.
H3. State `h : (qmat q)ᵀ * qmat q = normSq q ^ 2 • 1` and `hdet : (qmat q).det = normSq q ^ 3`; R2 comes first
    in both. The call that evaluates an entry, also in `qmat_mul`, is
    `simp [qmat, Matrix.mul_apply, Fin.sum_univ_three]`; for `hdet` give `simp` R11 instead. Kernel: get
    `h0 : qmat q 0 0 = 1` and `h1 : qmat q 1 1 = 1` from `h`, then `simp [qmat] at h0 h1`. With `hq` in
    coordinates, `nlinarith` proves `q.imI = 0`.
-/
