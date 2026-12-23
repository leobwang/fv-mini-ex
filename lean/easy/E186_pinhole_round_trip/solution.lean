/- E186 | Pinhole camera: back-projection at known depth | 2-3 min | structure, Prod, vector literal, funext, ext, fin_cases, field_simp, mathlib
GOAL
  A pinhole camera sits at the origin and looks along the z axis. A point in space is
  `P : Fin 3 → ℝ`, with coordinates `P 0` (x), `P 1` (y) and `P 2` (z, the depth). The camera's intrinsics
  `K` are the focal length `f` and the image centre `(cx, cy)`, all in pixels. `project K P` is the pixel
  where `P` appears, and `backproject K uv d` is the point at depth `d` seen at pixel `uv`. Projection
  forgets the depth. Prove that the pixel together with the depth gives the point back, if `f` and the depth
  are nonzero.

GUIDE
  Entries R1–R7: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace E186

-- BEGIN SPEC
structure Intr where
  f : ℝ
  cx : ℝ
  cy : ℝ

noncomputable def project (K : Intr) (P : Fin 3 → ℝ) : ℝ × ℝ :=
  (K.f * P 0 / P 2 + K.cx, K.f * P 1 / P 2 + K.cy)

noncomputable def backproject (K : Intr) (uv : ℝ × ℝ) (d : ℝ) : Fin 3 → ℝ :=
  ![d * (uv.1 - K.cx) / K.f, d * (uv.2 - K.cy) / K.f, d]
-- END SPEC

/- SKELETON · backproject_project
  1. Equation between points → one goal per coordinate, three in all:       R1, R2
  2. In every goal, one `simp` with the names of the two definitions:       R3
     (`simp` itself reads the pair and the vector, and cancels `cx`, `cy`)  R4, R5, R6
     It closes the depth coordinate and leaves the other two:
       P 2 * (K.f * P 0 / P 2) / K.f = P 0
       P 2 * (K.f * P 1 / P 2) / K.f = P 1
  3. In both, cancel the denominators; `hf` and `hz` allow it:              R7
-/
-- BEGIN SPEC
theorem backproject_project (K : Intr) (P : Fin 3 → ℝ) (hf : K.f ≠ 0) (hz : P 2 ≠ 0) :
    backproject K (project K P) (P 2) = P :=
-- END SPEC
  by
    ext i
    fin_cases i <;> simp [backproject, project] <;> field_simp

end E186

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Two points are equal when their three coordinates are. Get one goal per coordinate first (R1, R2).
H2. Each goal is then arithmetic hidden behind two definitions. Unfold both with one `simp` in every goal
    (R3–R6), then clear the fractions that are left (R7).
H3. After `ext i`, `fin_cases i <;> simp [backproject, project]` leaves two goals, and R7 closes each. Use
    `<;>` or `all_goals` to reach both.
-/
