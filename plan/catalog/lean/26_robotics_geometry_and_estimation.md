# Lean 26 · Robotics: geometry and estimation

Catalog section for `lean/medium|hard/26_robotics_geometry_and_estimation/` (warm-ups in `lean/easy/`). Part of `plan/BUILD_SPEC.md`; index and change log in [`../lean.md`](../lean.md). Source: catalog run, reviewed.

## Topic conventions

**Topic conventions** (from the pilot: E184–E186 and M370. Learner run on M370: solved with no hints opened. The first `./check` failed only because `by` was typed on the marker line. The learner's time estimate of 10–15 min matches the header.)

- **Layout.** Easy: `lean/easy/E…_<slug>/`. Medium and hard: `lean/<tier>/26_robotics_geometry_and_estimation/<ID>_<slug>/`. Each has 4 files: problem, solution, guide, cheatsheet. The header is `/- <ID> | <Title> | <time> | <tags>, mathlib`, with title and time copied from the catalog. GOAL defines each object in robot terms and says what is excluded. GUIDE uses the standard wording. HINTS H1–H3 come after `end <ID>`: H1 is the idea, H2 the route, H3 nearly the script.
- **Imports and names.** `import Mathlib`, then `open Matrix` (needed for `*ᵥ`, `ᵥ*`, `⬝ᵥ`, `ᵀ`, `⨯₃`; E186 needs no `open`, `![…]` parses without it), then `namespace <ID>`. The guide uses the same opens and `namespace <ID>Guide`. Theorems are snake_case and named after the claim, one per spec part: `comp_act`, `inv_act_act`, `act_inv_act`, `act_dotProduct_act`, `backproject_project`, `Rz_mem_SO3`. Binders: data first, then hypotheses (`hf`, `hz`).
- **Frozen SE3 block.** Never import a definition from another problem. Copy this code verbatim into `BEGIN SPEC` (E185 also has `--` comments inside the block; M370 does not):
  ```lean
  structure SE3 where
    R : Matrix.specialOrthogonalGroup (Fin 3) ℝ
    t : Fin 3 → ℝ

  def SE3.act (T : SE3) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
    (T.R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x + T.t

  def SE3.comp (A B : SE3) : SE3 :=
    ⟨A.R * B.R, (A.R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ B.t + A.t⟩
  ```
  `SE3.inv A` is `⟨A.R⁻¹, -(((A.R⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ A.t)⟩`, in its own SPEC region. If a frozen definition is unused in the problem, GOAL says so (as M370 does for `comp`).
- **Other frozen names.** `Rz θ` is a `!![…]` literal with `Real.cos`/`Real.sin`. The camera is `structure Intr` (`f cx cy : ℝ`), `project K P : ℝ × ℝ` and `backproject K uv d : Fin 3 → ℝ`; depth is `P 2`. Mark definitions that divide or use trig `noncomputable`. The catalog also requires identical text for `fk` (M373, H218) and for the `S`/gain definitions (M377, H221). The pilot built neither, so the medium fixes the text and the hard copies it.
- **Model.** No state machine, channel, crash or leakage model here. Semantics are pure functions over ℝ or ℂ: an action on points, a sensor map, a covariance map or a finite sum. Exclusions are explicit hypotheses (`K.f ≠ 0`, `P 2 ≠ 0`), and the guide shows why one is needed (E186 W2: `a / 0 = 0`).
- **SKELETONs.** `/- SKELETON · <thm>`, then numbered steps in plain words with right-aligned entry refs (`R3 → R4 → R6`; repeats as `R9, R9`; `rw [h], R10`). Show a helper fact with its name and statement (`h : ↑A.R⁻¹ * ↑A.R = 1`, `hd : ∀ u v, …`) and its proof route indented under it. Show the goals left after a big `simp`, and say how many goals it closes. If a displayed `↑` fact must be typed, point to the trap "Typing a cast".
- **Order of a matrix proof.** Prove the matrix fact first (`have h`), unfold with `simp only [defs]`, use `rw` until the two matrices form one product, then `rw [h]` and `one_mulVec` / `vecMul_one`.
- **Guide placeholders.** One entry per lemma, with "rest of goal" `P (…)` and a closing `h`. Use another letter if the problem owns `P` (E186 uses `C`; the Kalman problems, with covariance `P`, need the same). Steps that add a hypothesis use `G` with `g : … → G`.
  - Stand-ins for structures: `Rect` (`turn`, `cut`) and `Line` (`eval`, `swap`) for SE3; `enc`/`dec` with gain `k` and offset `o` for the camera.
  - Stand-ins for matrices: `D a`, `A` and the mirror `F` for `Rz`; `U : orthogonalGroup (Fin 2) ℝ`, or bare rotations `Q S`, for `A.R`; `N K` with `Nᵀ * K = 1` for `RᵀR = 1`.
  - W examples change the size, the group or the shape. They never use the exercise's objects.
- **Cheatsheet.** Order: How to read an entry, Reading the goals, one Part per theorem, Traps, Cheatsheet table. "Reading the goals" covers `↑A.R`, `↑A.R⁻¹` against `(↑A.R)⁻¹`, right-nested `M *ᵥ N *ᵥ v`, and `(fun i => i) ⟨0, ⋯⟩` after `fin_cases`.
- **Casts (the main trap).** Statements and `have`s write types, never bare arrows.
  - `(↑A.R)ᵀ * ↑A.R = 1` fails to elaborate (`failed to synthesize instance … HMul`).
  - `↑A.R⁻¹ * ↑A.R = 1` silently becomes an equation in the group, and the later `rw [h]` finds no match.
  - `(A.R⁻¹ : Matrix ..)` is the matrix inverse `(↑A.R)⁻¹`, on which `← Submonoid.coe_mul` fails. Use the double cast from `SE3.inv`.
- **Measured: SO(3).**
  - Group facts: `rw [← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one]` (or `mul_inv_cancel`). `rfl` also proves the `coe_one` step. `Matrix.specialOrthogonalGroup.coe_inv` does not exist.
  - `RᵀR = 1`: `have hR := A.R.property; rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff'] at hR; exact hR.1`. The unprimed lemma gives `R * Rᵀ = 1`.
  - To prove membership, rewrite with `mem_specialOrthogonalGroup_iff` before `refine ⟨?_, ?_⟩`. Otherwise the first goal shows `unitaryGroup` and the O(3) lemma does not match.
- **Measured: closers.**
  - 3×3 matrix equation: `ext i j; fin_cases i <;> fin_cases j <;> simp [D, Matrix.mul_apply, Fin.sum_univ_three]`. Determinant: `simp [D, Matrix.det_fin_three]`.
  - Trig leftovers: `linarith [Real.sin_sq_add_cos_sq θ]` closes them. `ring` and `simp` with that fact do not.
  - Vector equation: `ext i; fin_cases i <;> simp [defs] <;> field_simp`. `field_simp` does not unfold your definitions, and `ring` cannot cancel a denominator.
  - Dot products: `rw [dotProduct_mulVec, vecMul_mulVec, h, vecMul_one]`. Translations cancel by `add_sub_add_right_eq_sub`, then `← mulVec_sub`.
  - Unfold with `simp only [SE3.act, SE3.comp]`. `rw [SE3.act, SE3.comp]` unfolds only the first `act` and leaves `{ R := …, t := … }.R` unread.
  - `rw` with a general lemma fixes its arguments at the first match, so repeat it for each instance (`rw [hd, hd]`).
  - Tier (catalog probes): `simp` leaves M370's inverse law at `(↑A.R⁻¹ * ↑A.R) *ᵥ x = x`, and `grind` fails. One `simp` with the right lemmas closes E185, which is acceptable only at easy.
- **Avoid (learner notes).** Each theorem ends `:=`, then `-- END SPEC`, then `sorry`. A `by` typed on the marker line becomes part of the comment, and the checker reports a misleading `nested BEGIN SPEC`. In later cheatsheets add the trap: "Replace `sorry` with `by …` on its own line; leave the `-- END SPEC` line alone." The four pilot problems do not have this note yet.


**Scope:** Topic 26 covers the mathematics of robot geometry and state estimation, proved over ℝ (and over ℂ for planar geometry) with Mathlib. The geometry half covers SO(3) and SE(3) rigid transforms, unit quaternions, pinhole cameras and the epipolar constraint, planar 2R arm kinematics (Jacobian, workspace, closed-form IK), unicycle arc odometry, and one simulated range-sensor beam (a ray cast against a circle). Separating-axis collision tests belong to topic 28. The estimation half covers scalar and matrix Kalman updates (optimal gain, Joseph form, information form), log-odds occupancy grids, Markov localization and the Bayes-filter recursion, ICP/Kabsch registration and the RANSAC trial count. Boundaries: physics simulation (impulses and restitution, friction cones, LCP/PGS contact, position-based dynamics, inertia tensors, fixed-timestep loops) belongs to topic 28. Planning and decision-making (finite-MDP Bellman operators, grid BFS, behaviour trees, RRT output safety) belong to topic 27. Lyapunov, PID and EDF belong to topic 20. Fixed-point and contraction arguments (M107, H071) and integrators belong to 07. Bayes and PMF basics belong to 06 (M081). Least squares belongs to H074. Interval bound propagation belongs to 17.

**Libraries and features:** Mathlib only (`import Mathlib`). `open Matrix` gives `⨯₃` (scoped, U+2A2F), `*ᵥ`, `ᵥ*` and `⬝ᵥ`. `open scoped InnerProductSpace` gives ⟪·,·⟫_ℝ. Use `open Complex Quaternion` where needed. No physlib.

The API, by group:
- **Rotation groups:** Matrix.specialOrthogonalGroup and orthogonalGroup. Both are Submonoids, and the subtype has a Group instance. Also mem_specialOrthogonalGroup_iff and mem_orthogonalGroup_iff / mem_orthogonalGroup_iff'.
- **Matrix and vector algebra:** det_fin_two_of, det_fin_three, mulVec_mulVec, dotProduct_mulVec, vecMul_mulVec, vecMul_one, root dotProduct_self_eq_zero.
- **Cross product:** crossProduct (⨯₃), cross_apply, cross_self, dot_self_cross, dot_cross_self, triple_product_eq_det.
- **Quaternions:** ℍ[ℝ] with Quaternion.normSq_def', re_mul/imI_mul/imJ_mul/imK_mul and Quaternion.ext.
- **Positive (semi)definite matrices:** PosSemidef.mul_mul_conjTranspose_same, PosDef.add_posSemidef (PosSemidef.add_posDef does not exist), PosDef.isUnit, PosDef.inv and conjTranspose_eq_transpose_of_trivial.
- **Matrix inverses:** isUnit_iff_isUnit_det, nonsing_inv_mul, mul_nonsing_inv, inv_eq_right_inv.
- **Probability:** ProbabilityTheory.variance, IndepFun.variance_add, variance_const_mul, IndepFun.comp, MemLp.const_mul.
- **Logarithms:** Real.log_prod, log_div, log_mul, log_pow, log_neg, log_le_log_iff, div_le_iff_of_neg.
- **Counting:** Fintype.piFinset, mem_piFinset, card_piFinset_const, card_pi, Finset.card_compl, Finset.sum_comm, mul_sum, sum_div.
- **Lists and Fin re-indexing:** List.Perm.foldl_eq with RightCommutative, Fin.snocEquiv, Fin.prod_univ_castSucc, Fintype.sum_equiv.
- **Complex plane:** Complex.sq_norm, normSq_apply, normSq_add/sub, re_le_norm, mul_conj, norm_mul_exp_arg_mul_I, exp_ofReal_mul_I_re/_im, Complex.arg.
- **Square roots and arccos:** Real.sqrt, Real.sq_sqrt, Real.arccos, Real.cos_arccos.
- **Derivatives:** HasDerivAt.sin/.cos/.const_mul/.const_add/.add/.congr_deriv.
- **Convexity and separation:** convexHull_min, convex_halfSpace_lt/gt with (innerₛₗ ℝ v).isLinear, geometric_hahn_banach_compact_closed, Set.Finite.isCompact_convexHull, InnerProductSpace.toDual_symm_apply.

**Modeling rules** (every problem in this topic states these):

- Points and vectors in 3-D are Fin 3 → ℝ, and rotations are Matrix (Fin 3) (Fin 3) ℝ. SO(3) membership is always Matrix.specialOrthogonalGroup (Fin 3) ℝ (orthogonal and det = 1), and O(3) is Matrix.orthogonalGroup. There are no Euler angles. A rotation about one axis is written with Real.cos and Real.sin of an angle θ : ℝ.
- A rigid transform is the frozen structure SE3 := {R : specialOrthogonalGroup (Fin 3) ℝ, t : Fin 3 → ℝ}, acting by act T x := (T.R : Matrix _ _ ℝ) *ᵥ x + T.t. Composition is ⟨A.R * B.R, A.R *ᵥ B.t + A.t⟩ and the inverse is ⟨A.R⁻¹, -((A.R⁻¹ : Matrix _ _ ℝ) *ᵥ A.t)⟩. The SO(3) part lives in the subtype, so closure under composition and inverse holds by construction, and the problems prove the action laws. compose_rigid_transforms and se3_inverse_and_isometry share this block byte-identically.
- Planar geometry is over ℂ. A point is z = x + y·I, a rotation is multiplication by a unit u (‖u‖ = 1), and a translation is addition. A planar arm or pose that comes from angles uses Real.cos/sin of θ : ℝ. Complex.arg plays atan2. The inner product ⟪u, w⟫ of planar vectors is written (conj u * w).re.
- Cameras use the pinhole model in the camera frame. z points forward, there is no lens distortion, intrinsics are {f, cx, cy : ℝ} with f ≠ 0, and depth is the z coordinate. project P := (f·P0/P2 + cx, f·P1/P2 + cy). A correspondence is X' = R X + t, with image rays x, x' satisfying X = z•x and X' = z'•x', where z, z' ≠ 0.
- Range sensors: one beam of a sensor_msgs/LaserScan, reduced to the named subset {origin p : ℂ, unit direction u : ℂ, range : Option ℝ}. none plays the role of 'no return' (LaserScan's +inf). The world for the ray cast is one circular obstacle (c, r) with the sensor outside it. Intensities, angle_min/angle_increment, range_min/range_max and timing are left out.
- Time is discrete, except in the arc-odometry and Jacobian problems, whose statements are about a continuous trajectory. Those use HasDerivAt along an explicit closed-form curve and never ODE existence or uniqueness.
- Estimation is exact. Kalman updates are deterministic covariance maps over ℝ (Matrix (Fin n) (Fin n) ℝ with PosDef/PosSemidef). Stochastic content appears only as exact variances or probabilities, either through ProbabilityTheory.variance with IndepFun or as uniform counting over a Fintype. There are no sampled estimates and no floats.
- Finite state spaces are Fin n with weights Fin n → ℝ. A transition kernel T : Fin n → Fin n → ℝ is row-stochastic (T i j ≥ 0, ∑ j T i j = 1), and likelihoods L are ≥ 0. Mathlib has no Markov chains, so the path weight is the explicit product π0(x0)·L0(x0)·∏ T·L. Time-indexed likelihoods L : ℕ → Fin n → ℝ are indexed by (k : ℕ) + 1, written with an explicit cast, never by Fin addition.
- Occupancy grids: cells are independent. That is a frozen modeling assumption, so each problem treats one cell. Measurements are conditionally independent given the cell state, with likelihoods a_i = P(z_i | occ) > 0 and b_i = P(z_i | free) > 0, and logit p := Real.log (p / (1 - p)). Products are parenthesized as (π * ∏ i, a i).
- RANSAC: points are Fin N, the inliers are a Finset I, and a minimal sample is a function Fin n → Fin N drawn uniformly with replacement. That is the frozen approximation behind the w^n formula. A run is Fin k → Fin n → Fin N, also uniform. Probability means card / card. There are no probabilistic-completeness or asymptotic statements.
- Registration: correspondences are a function c : Fin N → Fin M, and the error is a sum of ‖·‖² over ℂ. A nearest-neighbour step is specified by the frozen predicate ∀ i j, ‖p i + t − q (c' i)‖ ≤ ‖p i + t − q j‖, not by an algorithm.

| ID | Title | Tier | Time | Was |
|---|---|---|---|---|
| E184 | A yaw rotation lies in SO(3) | easy | 2-3 min |  |
| E185 | Composing rigid transforms | easy | 2-3 min |  |
| E186 | Pinhole camera: back-projection at known depth | easy | 2-3 min |  |
| M370 | SE(3) inverse, and rigid motions preserve geometry | medium | 10-15 min |  |
| M371 | Unit quaternions: rotation matrix, composition, double cover | medium | 15-20 min |  |
| M372 | The epipolar constraint and the essential matrix | medium | 10-15 min |  |
| M373 | Velocity kinematics and singularities of a planar 2R arm | medium | 15-20 min |  |
| M374 | Differential-drive arc odometry solves the unicycle model | medium | 15-20 min |  |
| M375 | A simulated LiDAR beam returns the first hit | medium | 15-20 min |  |
| M376 | The scalar Kalman gain minimises posterior variance | medium | 15-20 min |  |
| M377 | Joseph-form covariance: always PSD, and the short form at the optimal gain | medium | 15-20 min |  |
| M378 | Log-odds occupancy updates commute and equal the batch posterior | medium | 15-20 min |  |
| M379 | One step of Markov localization is the exact Bayes posterior | medium | 10-15 min |  |
| M380 | One translation-only ICP step does not increase the error | medium | 15-20 min |  |
| M381 | Orthogonal maps scale cross products by their determinant | medium | 15-20 min |  |
| H218 | Workspace and closed-form inverse kinematics of a 2-link planar arm | hard | 1-1.5 h |  |
| H219 | Closed-form 2-D rigid registration (Kabsch in the plane) | hard | 1-1.5 h |  |
| H220 | How many RANSAC iterations are enough | hard | 45-75 min |  |
| H221 | The information form of the Kalman update equals the covariance form | hard | 1-1.5 h |  |
| H222 | The recursive Bayes filter computes the exact trajectory posterior | hard | 1-1.5 h |  |

#### E184 · A yaw rotation lies in SO(3)

`yaw_rotation_in_so3` · easy · 2-3 min

- **Spec:** Define Rz θ := !![Real.cos θ, -Real.sin θ, 0; Real.sin θ, Real.cos θ, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ, the rotation by θ about the z (yaw) axis. Prove Rz θ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, which unfolds to (Rz θ)ᵀ * Rz θ = 1 ∧ (Rz θ).det = 1.
- **Constructs:** Matrix.specialOrthogonalGroup, mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff', det_fin_three, ext/fin_cases, Real.sin_sq_add_cos_sq
- **Notes:** This warm-up introduces the SO(3) API. It is 3-D on purpose, because the @[simp] lemma of_mem_specialOrthogonalGroup_fin_two_iff makes SO(2) a single simp call. Reviewer re-probe: simp with the membership lemmas, and grind, both fail. The refine + ext/fin_cases + nlinarith [sin_sq_add_cos_sq θ] path compiles. Traps bullet: SO(3) is a Submonoid, and membership is a conjunction.

#### E185 · Composing rigid transforms

`compose_rigid_transforms` · easy · 2-3 min

- **Spec:** Frozen structure SE3 := {R : Matrix.specialOrthogonalGroup (Fin 3) ℝ, t : Fin 3 → ℝ}, with act T x := (T.R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x + T.t and comp A B := ⟨A.R * B.R, (A.R : Matrix _ _ ℝ) *ᵥ B.t + A.t⟩. Prove (A.comp B).act x = A.act (B.act x): the composed transform acts as the composition of the actions (the frame chain world←A←B).
- **Constructs:** structure over a Submonoid subtype, coercion ↑, Submonoid.coe_mul, Matrix.mulVec_mulVec, Matrix.mulVec_add, add_assoc
- **Notes:** This warm-up introduces the frozen SE3 block, shared byte-identically with se3_inverse_and_isometry. simp [SE3.act, SE3.comp, mulVec_mulVec, mulVec_add, add_assoc] closes it, which is acceptable for easy. The card explains that A.R * B.R stays in SO(3) by construction.

#### E186 · Pinhole camera: back-projection at known depth

`pinhole_round_trip` · easy · 2-3 min

- **Spec:** Intrinsics are structure Intr {f cx cy : ℝ}. project K P := (K.f * P 0 / P 2 + K.cx, K.f * P 1 / P 2 + K.cy) maps a camera-frame point to pixel coordinates. backproject K uv d := ![d * (uv.1 - K.cx) / K.f, d * (uv.2 - K.cy) / K.f, d] maps a pixel and a depth to a point. Prove that K.f ≠ 0 and P 2 ≠ 0 imply backproject K (project K P) (P 2) = P.
- **Constructs:** field_simp with nonzero hypotheses, funext over Fin 3 (ext i; fin_cases i), ![..] vector notation
- **Notes:** This warm-up introduces the camera model used by epipolar_constraint. Draft probe: ext i; fin_cases i <;> simp [backproject, project] <;> field_simp compiles. Traps bullet: depth means the z coordinate, not the ray length.

#### M370 · SE(3) inverse, and rigid motions preserve geometry

`se3_inverse_and_isometry` · medium · 10-15 min

- **Spec:** With the frozen SE3, act and comp, define inv A := ⟨A.R⁻¹, -(((A.R⁻¹ : specialOrthogonalGroup (Fin 3) ℝ) : Matrix _ _ ℝ) *ᵥ A.t)⟩. Prove (a) A.inv.act (A.act x) = x; (b) A.act (A.inv.act y) = y; (c) for all o x y, (A.act x - A.act o) ⬝ᵥ (A.act y - A.act o) = (x - o) ⬝ᵥ (y - o). Part (c) says rigid motions preserve dot products of displacements, hence lengths and angles.
- **Constructs:** group inverse in the SO(3) subtype (Submonoid.coe_mul, inv_mul_cancel / mul_inv_cancel), mem_orthogonalGroup_iff', Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, vecMul_one, mulVec_sub
- **Notes:** Reviewer re-probe: simp leaves (↑A.R⁻¹ * ↑A.R) *ᵥ x = x and grind fails. The coercion fact h : ↑(A.R⁻¹) * ↑A.R = 1 := by rw [← Submonoid.coe_mul, inv_mul_cancel]; rfl unlocks (a) and (b). For (c), simp reaches a goal with (↑A.R)ᵀ * ↑A.R, so RᵀR = 1 must be pulled from membership. Traps: Matrix.specialOrthogonalGroup.coe_inv does not exist, so go through the group law.

#### M371 · Unit quaternions: rotation matrix, composition, double cover

`unit_quaternion_rotation_matrix` · medium · 15-20 min

- **Spec:** For q : ℍ[ℝ] with a = q.re, b = q.imI, c = q.imJ, d = q.imK, the spec defines the homogeneous rotation matrix qmat q := !![a²+b²-c²-d², 2(bc-ad), 2(bd+ac); 2(bc+ad), a²-b²+c²-d², 2(cd-ab); 2(bd-ac), 2(cd+ab), a²-b²-c²+d²]. Prove (a) Quaternion.normSq q = 1 → qmat q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ; (b) qmat (p * q) = qmat p * qmat q, so quaternion multiplication composes rotations; (c) qmat (-q) = qmat q, and normSq q = 1 ∧ qmat q = 1 → q = 1 ∨ q = -1 (the kernel of the double cover).
- **Constructs:** Quaternion (ℍ[ℝ]), Quaternion.normSq_def', Quaternion.re_mul/imI_mul/imJ_mul/imK_mul, Quaternion.ext, det_fin_three, homogeneous identities ((qmat q)ᵀ qmat q = normSq² • 1, det = normSq³), ring, nlinarith
- **Notes:** Reviewer re-probe: (b) closes by ext; fin_cases; simp [qmat, mul_apply, Fin.sum_univ_three]; ring in seconds, which is routine. The medium's weight is in (a), via the 'prove the unnormalized identity first' insight (H3 hint), and in (c), where grind fails and a² = 1 with imI = imJ = imK = 0 comes from nlinarith on diagonal entries. Traps: Quaternion.mul_re does not exist (it is re_mul), and ℍ[ℝ] needs `open Quaternion`.

#### M372 · The epipolar constraint and the essential matrix

`epipolar_constraint` · medium · 10-15 min

- **Spec:** The spec defines skew t := !![0, -t 2, t 1; t 2, 0, -t 0; -t 1, t 0, 0] and the essential matrix E := skew t * R for a general R : Matrix (Fin 3) (Fin 3) ℝ. Prove (a) skew t *ᵥ v = t ⨯₃ v; (b) the epipolar constraint: if X' = R *ᵥ X + t, X = z • x and X' = z' • x' with z ≠ 0 and z' ≠ 0 (x, x' are the image rays of one 3-D point seen from two camera poses), then x' ⬝ᵥ ((skew t * R) *ᵥ x) = 0; (c) (skew t * R).det = 0, i.e. E is singular.
- **Constructs:** crossProduct with ⨯₃ notation (open Matrix), cross_apply, cross_self, dot_cross_self, Matrix.mulVec_mulVec, mulVec_smul, smul_dotProduct/dotProduct_smul, det_mul, det_fin_three
- **Notes:** Reviewer re-probe: grind still fails on (b) after subst and a full simp unfold to coordinates. Route: R X = X' - t, then t ⨯₃ (X' - t) = t ⨯₃ X' (cross_self), X' ⬝ (t ⨯₃ X') = 0 (dot_cross_self), and cancel z z'. The GOAL explains why rotation is not needed for the constraint. Traps: the notation is ⨯₃ (U+2A2F), not ×₃, and it is scoped to Matrix.

#### M373 · Velocity kinematics and singularities of a planar 2R arm

`planar_2r_arm_jacobian` · medium · 15-20 min

- **Spec:** fk l1 l2 θ1 θ2 : ℝ × ℝ := (l1 cos θ1 + l2 cos(θ1+θ2), l1 sin θ1 + l2 sin(θ1+θ2)) is the end-effector position. jac l1 l2 θ1 θ2 := !![-l1 sin θ1 - l2 sin(θ1+θ2), -l2 sin(θ1+θ2); l1 cos θ1 + l2 cos(θ1+θ2), l2 cos(θ1+θ2)]. Prove (a) for joint trajectories θ1 θ2 : ℝ → ℝ with HasDerivAt θ1 ω1 t and HasDerivAt θ2 ω2 t, both HasDerivAt (fun s => (fk l1 l2 (θ1 s) (θ2 s)).1) (J 0 0 * ω1 + J 0 1 * ω2) t and HasDerivAt (fun s => (fk l1 l2 (θ1 s) (θ2 s)).2) (J 1 0 * ω1 + J 1 1 * ω2) t hold, with J := jac l1 l2 (θ1 t) (θ2 t); (b) (jac l1 l2 θ1 θ2).det = l1 * l2 * Real.sin θ2; (c) for 0 < l1 and 0 < l2, jac is singular (det = 0) iff Real.sin θ2 = 0 (arm fully stretched or folded).
- **Constructs:** HasDerivAt.cos/.sin/.const_mul/.add/.congr_deriv, Pi.add_apply, Matrix.det_fin_two_of, Real.sin_add/cos_add, linear_combination, mul_eq_zero
- **Notes:** The draft's '(fk …).k' is ill-typed, because fk returns ℝ × ℝ. The statement now gives the two coordinates separately with explicit Jacobian entries. The statement is about a continuous trajectory, so HasDerivAt is allowed. Trap: HasDerivAt.add yields `(θ1 + θ2) t` (Pi.add), and ring fails until Pi.add_apply is simp'd. fk is shared byte-identically with two_link_arm_inverse_kinematics.

#### M374 · Differential-drive arc odometry solves the unicycle model

`unicycle_arc_odometry` · medium · 15-20 min

- **Spec:** For a differential-drive robot with wheel radius r > 0 and track width b > 0, the body twist is v := r(ωR + ωL)/2 and ω := r(ωR - ωL)/b. For constant v and ω ≠ 0, the arc pose is x s := x0 + (v/ω)(sin(θ0+ωs) - sin θ0), y s := y0 - (v/ω)(cos(θ0+ωs) - cos θ0), θ s := θ0 + ω s. Prove (a) the unicycle ODE holds at every t: HasDerivAt x (v cos(θ t)) t, HasDerivAt y (v sin(θ t)) t and HasDerivAt θ ω t; (b) the robot stays on the circle about the instantaneous centre of curvature (x0 - (v/ω) sin θ0, y0 + (v/ω) cos θ0), with radius² (v/ω)²; (c) the wheel speeds are recovered from the twist: ωR = (v + ω b/2)/r and ωL = (v - ω b/2)/r.
- **Constructs:** HasDerivAt chain rule (sin, cos, const_mul, const_add, sub_const), HasDerivAt.congr_deriv, field_simp, nlinarith with sin_sq_add_cos_sq
- **Notes:** This is a genuine continuous-time statement (Lean only), but it only checks that a closed form satisfies the ODE: no existence or uniqueness. Draft probes: the x-derivative via congr_deriv (by field_simp), and the circle via nlinarith. Traps: `convert … using 1` creates instance-equality goals. ω = 0 (straight line) is excluded by hypothesis, and the GOAL says so. Rigid-body dynamics of the chassis belongs to lean 28.

#### M375 · A simulated LiDAR beam returns the first hit

`lidar_beam_ray_cast` · medium · 15-20 min

- **Spec:** One beam of a sensor_msgs/LaserScan, reduced to the named subset {origin p : ℂ, unit direction u : ℂ (‖u‖ = 1), range : Option ℝ}, is cast against a circular obstacle with centre c and radius r > 0, with the sensor outside (r < ‖p - c‖). Frozen: b := (conj u * (c - p)).re, D := b^2 - (‖p - c‖^2 - r^2), and castCircle p u c r := if 0 ≤ D ∧ 0 < b then some (b - Real.sqrt D) else none. Prove (a) soundness: castCircle p u c r = some d → 0 < d ∧ ‖p + d * u - c‖ = r ∧ ∀ s, 0 ≤ s → s < d → r < ‖p + s * u - c‖ (the return is a hit, and nothing on the beam before it touches the obstacle); (b) completeness: castCircle p u c r = none → ∀ s, 0 ≤ s → r < ‖p + s * u - c‖ (no return means the beam truly misses).
- **Constructs:** Option-valued spec function with if-then-else, Real.sqrt (Real.sq_sqrt, Real.sqrt_nonneg, Real.sqrt_lt_sqrt / sqrt_lt'), Complex.sq_norm and normSq_apply, the quadratic ‖p + s u - c‖² = s² - 2sb + ‖p - c‖², factorisation (s - d)(s - d'), nlinarith, pow_lt_pow_left₀ / abs_lt_abs to go from squares to norms
- **Notes:** Added by the reviewer for sensor simulation: this is the measurement model h(x) that a simulator renders and that a particle or Markov localizer inverts, so it belongs with geometry and estimation. Rigid-body and contact simulation stays in topic 28. Probed (review/r6.lean): the definitions and both statements elaborate; simp_all [castCircle] leaves both open; the key quadratic identity compiles via Complex.sq_norm, normSq_apply and linear_combination s^2 * hu2. Solution path: f(s) := s² - 2sb + q with q := ‖p-c‖² - r² > 0. f(d) = 0 by Real.sq_sqrt. 0 < d because √D < b. For s < d ≤ b + √D, f(s) = (s-d)(s-(b+√D)) > 0. When there is no return, f(s) = (s-b)² - D > 0, or f(s) ≥ q > 0 when b ≤ 0 and s ≥ 0. Traps bullet: `none` is the LaserScan '+inf / no return' convention, and the origin-inside case is excluded by hypothesis (GOAL says so).

#### M376 · The scalar Kalman gain minimises posterior variance

`scalar_kalman_gain` · medium · 15-20 min

- **Spec:** On a probability space, let E (prior error) and V (measurement noise) be independent and in L², with variance E = P > 0 and variance V = R > 0. The update with gain K has error (1-K)E + K V. Prove (a) ProbabilityTheory.variance (fun ω => (1-K) * E ω + K * V ω) μ = (1-K)^2 * P + K^2 * R; (b) with K* := P/(P+R), (1-K*)^2 P + K*^2 R ≤ (1-K)^2 P + K^2 R for every K; (c) the optimal posterior variance equals P*R/(P+R) and is ≤ P and ≤ R.
- **Constructs:** ProbabilityTheory.variance, IndepFun.comp, IndepFun.variance_add, MemLp.const_mul, variance_const_mul, completing the square (field_simp; ring), div_le_iff₀
- **Notes:** Reviewer re-checked the signatures of IndepFun.variance_add (needs MemLp X 2, MemLp Y 2, IndepFun X Y) and variance_const_mul. Draft probes: (a) via hi.comp (measurable_const_mul _) (measurable_const_mul _); (b) from postVar K = postVar K* + (P+R)(K-K*)^2, where nlinarith alone fails. This is an exact expectation fact with no sampling. Traps: ProbabilityTheory.variance_mul is deprecated. Boundary with 06: the probability API is used only for the fused-variance formula.

#### M377 · Joseph-form covariance: always PSD, and the short form at the optimal gain

`joseph_form_covariance` · medium · 15-20 min

- **Spec:** For P : Matrix (Fin n) (Fin n) ℝ, H : Matrix (Fin m) (Fin n) ℝ, R : Matrix (Fin m) (Fin m) ℝ and any gain K, the Joseph update is J K := (1 - K*H) * P * (1 - K*H)ᵀ + K * R * Kᵀ. Prove (a) P.PosSemidef ∧ R.PosSemidef → (J K).PosSemidef for every K (the update stays a valid covariance even with a wrong gain); (b) with P.PosDef and R.PosDef, S := H*P*Hᵀ + R is PosDef; (c) at the optimal gain K* := P * Hᵀ * S⁻¹, J K* = (1 - K* * H) * P.
- **Constructs:** Matrix.PosSemidef, PosSemidef.mul_mul_conjTranspose_same, PosSemidef.add, PosDef.add_posSemidef (+ add_comm), conjTranspose_eq_transpose_of_trivial, PosDef.isUnit, isUnit_iff_isUnit_det, nonsing_inv_mul, noncommutative matrix algebra (mul_sub, sub_mul, mul_assoc, transpose_mul, abel)
- **Notes:** Reviewer re-proved (b) and (c) in about 12 lines (review/r5.lean). Key steps are K* S = P Hᵀ, then K R Kᵀ = P Hᵀ Kᵀ - K (H P Hᵀ) Kᵀ, then expand and abel. P need not be symmetric. Traps: PosSemidef.add_posDef does not exist, so use hR.add_posSemidef and add_comm. A `simp only [K, mul_assoc, nonsing_inv_mul _ hS]` silently fails, because mul_assoc re-associates the S inside the goal, so use `show` and then rw. noncomm_ring leaves association mismatches. simp_all fails on (c). Shares the S/gainK definitions with kalman_information_form.

#### M378 · Log-odds occupancy updates commute and equal the batch posterior

`log_odds_occupancy_updates` · medium · 15-20 min

- **Spec:** logit p := Real.log (p / (1 - p)). For one cell with prior π ∈ (0,1) and n conditionally independent measurements with likelihoods a i = P(z_i|occ) > 0 and b i = P(z_i|free) > 0, Bayes gives post π a b := (π * ∏ i, a i) / (π * ∏ i, a i + (1 - π) * ∏ i, b i). Prove (a) logit (post π a b) = logit π + ∑ i, Real.log (a i / b i); (b) the sequential update upd l (α, β) := l + Real.log (α/β), folded from logit π over any list l with l.Perm (List.ofFn fun i => (a i, b i)), returns logit (post π a b); (c) clamping breaks order independence: with clampUpd l d := max (-2) (min 2 (l + d)), clampUpd (clampUpd 0 3) (-3) ≠ clampUpd (clampUpd 0 (-3)) 3.
- **Constructs:** Real.log_prod, Real.log_div, Real.log_mul, Finset.prod_pos, one_sub_div, field_simp, List.Perm.foldl_eq with a RightCommutative instance, List.foldl over List.ofFn, norm_num on max/min
- **Notes:** Reviewer re-probe: the (b) statement elaborates as written, and List.Perm.foldl_eq needs [RightCommutative f]. Draft probes: (a) and (c) compile, and simp [logit, post] fails on (a). (c) teaches a real caveat: clamped maps such as OctoMap are order-dependent. Trap: `π * ∏ i, a i / D` parses as π * ∏ i, (a i / D), so the spec parenthesizes the product.

#### M379 · One step of Markov localization is the exact Bayes posterior

`markov_localization_step` · medium · 10-15 min

- **Spec:** On a grid of n cells, a belief b : Fin n → ℝ has b ≥ 0 and ∑ b = 1. A motion model T : Fin n → Fin n → ℝ has T ≥ 0 with rows summing to 1, and a sensor likelihood L : Fin n → ℝ has L ≥ 0. predict T b j := ∑ i, b i * T i j and update L b j := L j * b j / ∑ k, L k * b k. Prove (a) predict T b is a probability vector; (b) if 0 < ∑ k, L k * predict T b k, then update L (predict T b) is a probability vector; (c) update L (predict T b) j = (∑ i, b i * T i j * L j) / (∑ i, ∑ k, b i * T i k * L k), which is the marginal posterior of x_t = j under the joint b(x_{t-1}) T(x_{t-1}, x_t) L(x_t).
- **Constructs:** Finset.sum_comm, Finset.mul_sum, Finset.sum_div, Finset.sum_nonneg, div_nonneg, div_self, explicit finite probability vectors (no Markov-chain library)
- **Notes:** Draft probe: the mass part of (a) closes by simp after sum_comm, so (b) and (c) carry the problem. The time was lowered to 10-15 min. A natural pairing is with lidar_beam_ray_cast, which supplies L in a real localizer; the cheatsheet mentions this but no problem connects them. The multi-step version is bayes_filter_forward_recursion. Planning over the same grid (BFS) is in lean 27.

#### M380 · One translation-only ICP step does not increase the error

`icp_translation_step` · medium · 15-20 min

- **Spec:** A planar scan p : Fin N → ℂ (0 < N), map points q : Fin M → ℂ, correspondences c : Fin N → Fin M and a translation t : ℂ give the error err c t := ∑ i, ‖p i + t - q (c i)‖^2. A nearest-neighbour re-match c' satisfies the frozen predicate ∀ i j, ‖p i + t - q (c' i)‖ ≤ ‖p i + t - q j‖, and the alignment step is align c' := (∑ i, (q (c' i) - p i)) / N. Prove err c' (align c') ≤ err c t: one ICP iteration (match, then align) never increases the squared error.
- **Constructs:** Finset.sum_le_sum, pow_le_pow_left₀, centering identity ∑‖d i - t‖² = ∑‖d i - m‖² + N‖m - t‖² via Complex.sq_norm, Complex.normSq_add, Complex.re_sum, Finset.sum_sub_distrib, (N : ℂ) ≠ 0
- **Notes:** There are two inequalities: err c' t ≤ err c t (match, via pow_le_pow_left₀ with norm_nonneg) and err c' (align c') ≤ err c' t (the centroid minimises). The draft probed the centering identity; the ∑ (d i - m) = 0 step needs (N : ℂ) ≠ 0 before field_simp. This is translation only. The rotation case is planar_point_set_registration, which reuses the centering lemma as its milestone 1. That reuse is acceptable, because the hard's new lesson is the rotation optimum.

#### M381 · Orthogonal maps scale cross products by their determinant

`orthogonal_maps_and_cross_products` · medium · 15-20 min

- **Spec:** Prove (a) for every R ∈ Matrix.orthogonalGroup (Fin 3) ℝ and a b : Fin 3 → ℝ, R *ᵥ (a ⨯₃ b) = R.det • ((R *ᵥ a) ⨯₃ (R *ᵥ b)); (b) for R ∈ specialOrthogonalGroup (Fin 3) ℝ, R *ᵥ (a ⨯₃ b) = (R *ᵥ a) ⨯₃ (R *ᵥ b), so rotating a frame commutes with v = ω ⨯₃ r and τ = r ⨯₃ F; (c) the reflection D := Matrix.diagonal ![1, 1, -1] is in orthogonalGroup, and D *ᵥ (![1,0,0] ⨯₃ ![0,1,0]) ≠ (D *ᵥ ![1,0,0]) ⨯₃ (D *ᵥ ![0,1,0]) (cross products are pseudovectors).
- **Constructs:** Matrix.adjugate, adjugate_fin_three, adjugate_mul, cross_apply, mulVec, Matrix.det_mul, det_transpose, orthogonality RRᵀ = RᵀR = 1, transpose_smul, smul_mulVec, crossProduct ⨯₃
- **Notes:** Solution path (one line, probed at the pin): (R *ᵥ a) ⨯₃ (R *ᵥ b) = (adjugate R)ᵀ *ᵥ (a ⨯₃ b) by ext i; fin_cases i <;> simp [cross_apply, adjugate_fin_three, mulVec, dotProduct, Fin.sum_univ_three] <;> ring; then adjugate R = R.det • Rᵀ (adjugate_mul with R * Rᵀ = 1) and R.det ^ 2 = 1 (det_mul, det_transpose), about 15-25 lines. Hints, not milestones: H2 names the adjugate identity, H3 gives adjugate R = R.det • Rᵀ. A reviewer grep confirmed that no lemma in CrossProduct.lean mentions mulVec or adjugate. grind and simp_all [mem_orthogonalGroup_iff] fail on (a). Part (c) closes with norm_num after simp [cross_apply, diagonal]. The physics use (angular velocity, torque) is cited, not proved, and rigid-body dynamics is in lean 28.

#### H218 · Workspace and closed-form inverse kinematics of a 2-link planar arm

`two_link_arm_inverse_kinematics` · hard · 1-1.5 h

- **Spec:** Use fk l1 l2 θ1 θ2 from planar_2r_arm_jacobian (frozen identically), with 0 < l1 and 0 < l2. Prove (a) workspace: for all θ1 θ2, (l1 - l2)^2 ≤ x^2 + y^2 ≤ (l1 + l2)^2, where (x, y) = fk l1 l2 θ1 θ2; (b) closed-form IK reproduces every reachable target. If (l1 - l2)^2 ≤ x^2 + y^2 ≤ (l1 + l2)^2, define θ2 := Real.arccos ((x^2 + y^2 - l1^2 - l2^2) / (2 * l1 * l2)), w := (l1 : ℂ) + l2 * Complex.exp (θ2 * Complex.I) and θ1 := Complex.arg (x + y * Complex.I) - Complex.arg w. Then fk l1 l2 θ1 θ2 = (x, y).
- **Constructs:** Real.cos_add/sin_add, linear_combination, Real.cos_arccos, Real.arccos range, complex form of fk via Complex.ext and exp_ofReal_mul_I_re/_im, Complex.norm_mul_exp_arg_mul_I, Complex.exp_add/exp_sub, norm of l1 + l2 e^{iθ2}
- **Milestones:**
  1. (fk l1 l2 θ1 θ2).1^2 + (fk l1 l2 θ1 θ2).2^2 = l1^2 + l2^2 + 2*l1*l2*Real.cos θ2
  2. complex form: ((fk l1 l2 θ1 θ2).1 : ℂ) + (fk l1 l2 θ1 θ2).2 * Complex.I = Complex.exp (θ1 * Complex.I) * (l1 + l2 * Complex.exp (θ2 * Complex.I))
  3. under the reach hypothesis, -1 ≤ D ≤ 1 for D the arccos argument, and ‖w‖ = ‖x + y·I‖
  4. for z w : ℂ with ‖w‖ = ‖z‖: Complex.exp (((Complex.arg z - Complex.arg w : ℝ) : ℂ) * Complex.I) * w = z (the z = 0 = w case included)
- **Notes:** Solution path (one line): milestone 1 by linear_combination, then (a) from cos ∈ [-1,1]; milestone 2 by Complex.ext/simp/ring; milestone 4 from norm_mul_exp_arg_mul_I on z and w plus exp_add; about 60-100 lines. The reviewer confirmed that the full statement with `let`s elaborates and simp leaves it open, and that norm_mul_exp_arg_mul_I and cos_arccos exist. Only the elbow branch θ2 ∈ [0, π] is built. Traps: Complex.abs_mul_exp_arg_mul_I does not exist; when l1 = l2 and z = 0, w = 0 and arg 0 = 0, which milestone 4 covers.

#### H219 · Closed-form 2-D rigid registration (Kabsch in the plane)

`planar_point_set_registration` · hard · 1-1.5 h

- **Spec:** For corresponding planar points p q : Fin N → ℂ with 0 < N, the alignment error of a rotation u (‖u‖ = 1) and a translation t is E u t := ∑ i, ‖u * p i + t - q i‖^2. Let p̄ and q̄ be the centroids, p' i := p i - p̄, q' i := q i - q̄, w := ∑ i, p' i * conj (q' i), u* := if w = 0 then 1 else conj w / ‖w‖ and t* := q̄ - u* * p̄. Prove (a) ‖u*‖ = 1; (b) ∀ u t, ‖u‖ = 1 → E u* t* ≤ E u t; (c) E u* t* = ∑ ‖p' i‖^2 + ∑ ‖q' i‖^2 - 2‖w‖. In particular, the closed-form alignment step of ICP never increases the error for fixed correspondences (E u* t* ≤ E 1 0).
- **Constructs:** centering identity in ℂ, Complex.normSq_sub, Complex.re_sum, Complex.re_le_norm, norm_mul, Complex.mul_conj, starRingEnd ℂ, Finset sums of complex numbers
- **Milestones:**
  1. centering: E u t = ∑ i, ‖u * p' i - q' i‖^2 + N * ‖u * p̄ + t - q̄‖^2
  2. expansion for ‖u‖ = 1: ∑ i, ‖u * p' i - q' i‖^2 = ∑ ‖p' i‖^2 + ∑ ‖q' i‖^2 - 2 * (u * w).re
  3. (u * w).re ≤ ‖w‖ for ‖u‖ = 1, with equality at u = u*
  4. E u* t* equals the stated minimum value
- **Notes:** Solution path (one line): chain the milestones. The Re(uw) ≤ ‖w‖ bound, the optimum (conj w/‖w‖ * w).re = ‖w‖ and the centering identity (modulo (N : ℂ) ≠ 0) were probed in the draft. Planar rotations are unit complex numbers, so there is no cos/sin or atan2. Milestone 1 generalizes the icp_translation_step lemma (apply it to d i = q i - u p i), and the new lesson is the rotation optimum.

#### H220 · How many RANSAC iterations are enough

`ransac_trial_count` · hard · 45-75 min

- **Spec:** There are N data points (Fin N), with inliers I : Finset (Fin N), m := I.card and 0 < m < N. A minimal sample is s : Fin n → Fin N (1 ≤ n, uniform with replacement), and a run of k iterations is r : Fin k → Fin n → Fin N (uniform). A run succeeds if ∃ i, ∀ j, r i j ∈ I, and successProb := ((univ.filter success).card : ℝ) / Fintype.card (Fin k → Fin n → Fin N). With w := (m : ℝ) / N and 0 < p < 1, prove Real.log (1 - p) / Real.log (1 - w^n) ≤ k → p ≤ successProb, which is the standard bound k ≥ log(1-p)/log(1-w^n).
- **Constructs:** Fintype.piFinset, Fintype.mem_piFinset, Fintype.card_piFinset_const, Finset.card_compl, Fintype.card_pi, Nat.cast_sub/Nat.cast_pow, Real.log_neg, div_le_iff_of_neg, Real.log_pow, Real.log_le_log_iff
- **Milestones:**
  1. card {s : Fin n → Fin N | ∀ j, s j ∈ I} = m ^ n
  2. card {r | ¬ ∃ i, ∀ j, r i j ∈ I} = (N ^ n - m ^ n) ^ k
  3. successProb = 1 - (1 - w ^ n) ^ k (needs m^n ≤ N^n and N ≠ 0 for the casts)
  4. for 0 < q < 1 and 0 < p < 1, log(1-p)/log(1-q) ≤ k → p ≤ 1 - (1-q)^k
- **Notes:** Solution path (one line): milestone 1 as filter = piFinset (fun _ => I) with card_piFinset_const; milestone 2 as piFinset of the complement in each coordinate (card_compl); milestone 3 by cast arithmetic; milestone 4 via div_le_iff_of_neg (log(1-q) < 0), log_pow and log_le_log_iff. The time was lowered to 45-75 min, because each milestone is a few lines once the piFinset trick is seen. The reviewer confirmed that the full statement elaborates and checked card_piFinset_const and div_le_iff_of_neg. This is an exact probability by counting: no asymptotics, and no probabilistic completeness.

#### H221 · The information form of the Kalman update equals the covariance form

`kalman_information_form` · hard · 1-1.5 h

- **Spec:** With P : Matrix (Fin n) (Fin n) ℝ and R : Matrix (Fin m) (Fin m) ℝ positive definite and H : Matrix (Fin m) (Fin n) ℝ, let S := H*P*Hᵀ + R, K := P*Hᵀ*S⁻¹ and P⁺ := (1 - K*H)*P (frozen definitions shared with joseph_form_covariance). Prove (a) (P⁻¹ + Hᵀ * R⁻¹ * H)⁻¹ = P⁺: adding the information Hᵀ R⁻¹ H to the prior information P⁻¹ gives the standard posterior covariance; (b) the gain identity K = P⁺ * Hᵀ * R⁻¹; (c) P⁺ is PosDef.
- **Constructs:** Matrix.PosDef (isUnit, add_posSemidef, inv), isUnit_iff_isUnit_det, Matrix.inv_eq_right_inv, nonsing_inv_mul, mul_nonsing_inv, noncommutative cancellation (Matrix.mul_assoc, mul_sub, sub_mul, abel)
- **Milestones:**
  1. S is PosDef, hence IsUnit S.det
  2. P⁻¹ * K = Hᵀ * S⁻¹
  3. bracket: R⁻¹ - S⁻¹ - R⁻¹ * (H*P*Hᵀ) * S⁻¹ = 0
  4. (P⁻¹ + Hᵀ * R⁻¹ * H) * ((1 - K*H) * P) = 1, then inv_eq_right_inv
- **Notes:** BANNED: Matrix.add_mul_mul_inv_eq_sub, add_mul_mul_inv_eq_sub', invOf_add_mul_mul, add_mul_mul_invOf_mul_eq_one, add_mul_mul_invOf_mul_eq_one'. These are the Woodbury identity; the reviewer re-checked its signature, and it makes (a) nearly a one-liner. Solution path (one line): the milestones in order, each a few rewrites, about 60-100 lines; (b) from (a) by multiplying out; (c) because the information matrix is PosDef (P⁻¹ PosDef by PosDef.inv plus a PSD term from mul_mul_conjTranspose_same applied to Hᵀ), so its inverse is PosDef. Traps: noncomm_ring leaves association mismatches; PosSemidef.add_posDef does not exist.

#### H222 · The recursive Bayes filter computes the exact trajectory posterior

`bayes_filter_forward_recursion` · hard · 1-1.5 h

- **Spec:** There are n states (Fin n), a prior π0, a transition kernel T and per-step likelihoods L : ℕ → Fin n → ℝ, all ≥ 0. joint t x := π0 (x 0) * L 0 (x 0) * ∏ k : Fin t, T (x k.castSucc) (x k.succ) * L ((k : ℕ) + 1) (x k.succ) is the unnormalized weight of a trajectory x : Fin (t+1) → Fin n. The filter is alpha 0 j := π0 j * L 0 j and alpha (t+1) j := L (t+1) j * ∑ i, alpha t i * T i j. Prove (a) alpha t j = ∑ x ∈ univ.filter (fun x => x (Fin.last t) = j), joint t x for all t and j; (b) if the evidence ∑ x, joint t x is positive, then alpha t j / ∑ k, alpha t k equals the posterior probability (∑ over x ending in j of joint t x) / (∑ x, joint t x).
- **Constructs:** induction on t, Fin.snocEquiv (splitting a trajectory into prefix and last state), Fintype.sum_equiv, Fin.prod_univ_castSucc, Fin.snoc_last/Fin.snoc_castSucc, Finset.sum_filter, Equiv.funUnique for the base case, Finset.sum_comm
- **Milestones:**
  1. base case: ∑ over x : Fin 1 → Fin n with x 0 = j of π0 (x 0) * L 0 (x 0) equals π0 j * L 0 j
  2. joint (t+1) (Fin.snoc x j) = joint t x * T (x (Fin.last t)) j * L (t+1) j
  3. re-indexing: a sum over Fin (t+2) → Fin n equals a double sum over (prefix, last) via Fin.snocEquiv
  4. (b) from (a) by summing over j
- **Notes:** Solution path (one line): milestones 2-3 make the induction step a Finset.sum_comm plus filter bookkeeping, about 60-90 lines. The reviewer confirmed that `L (k+1)` elaborates to L (↑k + 1), with no Fin wrap-around, and the spec writes the cast explicitly. The draft confirmed that `induction t <;> simp_all` fails. The technique resembles H097 (Ising transfer matrix), but the content is HMM filtering correctness; markov_localization_step does only one normalized step. MDP value iteration over the same kind of kernel belongs to lean 27.

**Features checked at the pin:**

| Feature | OK | Evidence |
|---|---|---|
| SO(3)/O(3) membership API (reviewer re-verified) | yes | review/r1.lean: #check Matrix.specialOrthogonalGroup : (n) → [DecidableEq n] → [Fintype n] → (R) → [CommRing R] → Submonoid (Matrix n n R); mem_specialOrthogonalGroup_iff : A ∈ SO ↔ A ∈ orthogonalGroup n R ∧ A.det = 1; mem_orthogonalGroup_iff' : A ∈ O ↔ Aᵀ * A = 1. Matrix.specialOrthogonalGroup.coe_inv does not exist (draft). |
| Yaw rotation in SO(3) (easy), tier (reviewer re-verified) | yes | review/r1.lean: `simp [Rz, mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff']` leaves `of … * !![…] = 1 ∧ det = 1`. `grind [Rz, mem_specialOrthogonalGroup_iff]` fails. refine (mem_specialOrthogonalGroup_iff).2 ⟨(mem_orthogonalGroup_iff' _ _).2 ?_, ?_⟩; ext i j; fin_cases i <;> fin_cases j <;> simp [Rz, mul_apply, Fin.sum_univ_three] <;> nlinarith [Real.sin_sq_add_cos_sq θ]; then simp [Rz, det_fin_three]; nlinarith compiled. |
| SO(2) is one simp call (why the warm-up is 3-D) | yes | Mathlib/LinearAlgebra/UnitaryGroup.lean: @[simp] of_mem_specialOrthogonalGroup_fin_two_iff : !![a,b;c,d] ∈ SO(2) ↔ a = d ∧ b = -c ∧ a^2+b^2 = 1 (draft). |
| SE3 over the SO(3) subtype: inverse and isometry (reviewer re-verified) | yes | review/r2.lean: `simp [act, inv, mulVec_add, mulVec_mulVec]` leaves (↑A.R⁻¹ * ↑A.R) *ᵥ x = x, and grind fails. With h : ↑(A.R⁻¹) * ↑A.R = 1 := by rw [← Submonoid.coe_mul, inv_mul_cancel]; rfl, simp [act, inv, mulVec_add, mulVec_mulVec, h] compiled. On the isometry, simp [act, ← mulVec_sub, dotProduct_mulVec, vecMul_mulVec] leaves a goal containing (↑A.R)ᵀ * ↑A.R, which then needs RᵀR = 1. |
| Cross product API and notation | yes | The notation is `⨯₃` (scoped[Matrix]), not `×₃`. Reviewer grep of Mathlib/LinearAlgebra/CrossProduct.lean: the theorems are cross_apply, cross_anticomm('), cross_self, dot_self_cross, dot_cross_self, triple_product_permutation, triple_product_eq_det, cross_dot_cross, leibniz_cross, cross_cross, jacobi_cross, crossProduct_ne_zero_iff_linearIndependent and cross_cross_eq_smul_sub_smul('). None involves mulVec or adjugate, so the orthogonal-map hard is not a library lookup. |
| Orthogonal cross-product route (medium) | yes | Draft: rows_mul_transpose by ext i j; fin_cases i <;> simp [mul_apply, mulVec, dotProduct, mul_comm] compiled. det_mul, det_transpose and dotProduct_self_eq_zero (root namespace) are OK. simp_all [mem_specialOrthogonalGroup_iff] fails on the SO(3) corollary. |
| Quaternion rotation matrix (reviewer re-verified composition and kernel tier) | yes | review/r2.lean: Quaternion.normSq_def' and Quaternion.re_mul : (a*b).re = a.re*b.re - … check OK. `simp [qmat, mul_apply, Fin.sum_univ_three]` alone leaves a 9-way conjunction of polynomial identities; `ext i j; fin_cases i <;> fin_cases j <;> simp [qmat, mul_apply, Fin.sum_univ_three] <;> ring` closes qmat (p*q) = qmat p * qmat q in a few seconds. `grind [qmat, normSq_def']` fails on the kernel statement normSq q = 1 → qmat q = 1 → q = 1 ∨ q = -1. Draft: the homogeneous identities det = normSq³ and qmatᵀ qmat = normSq² • 1 compiled. |
| Epipolar constraint (reviewer re-verified tier) | yes | review/r3.lean: after `subst hx hx'; simp [skew, mulVec, dotProduct, Fin.sum_univ_three, mul_apply] at *`, `grind` fails, because the fact is a polynomial identity modulo the hypothesis z'•x' = R*ᵥ z•x + t plus a cancellation of z z'. Draft: the route through skew_mulVec, cross_self, dot_cross_self, mulVec_smul, smul_dotProduct and dotProduct_smul compiled. |
| Pinhole round trip (easy) | yes | Draft: backproject K (project K P) (P 2) = P by `ext i; fin_cases i <;> simp [backproject, project] <;> field_simp` compiled. |
| Simulated LiDAR beam: ray cast against a circle (new medium) | yes | review/r6.lean: castCircle p u c r : Option ℝ := if 0 ≤ D ∧ 0 < b then some (b - Real.sqrt D) else none, with b := (starRingEnd ℂ u * (c - p)).re and D := b^2 - (‖p - c‖^2 - r^2). The soundness and completeness statements elaborate, and simp_all [castCircle] leaves both open. The key identity ‖p + s*u - c‖^2 = s^2 - 2*s*b + ‖p - c‖^2 for ‖u‖ = 1 compiled via Complex.sq_norm, normSq_apply, re/im simp lemmas, conj_re/conj_im and linear_combination s^2 * hu2. |
| Scalar Kalman gain and fused variance | yes | review/r1.lean #check: IndepFun.variance_add : MemLp X 2 μ → MemLp Y 2 μ → IndepFun X Y μ → variance (X + Y) μ = variance X μ + variance Y μ; variance_const_mul : variance (fun ω => c * X ω) μ = c^2 * variance X μ. Draft: completing-the-square identity by field_simp; ring compiled; nlinarith alone fails; ProbabilityTheory.variance_mul is deprecated. |
| Joseph form at the optimal gain, S positive definite (reviewer re-proved) | yes | review/r5.lean compiled. hSd via `hR.add_posSemidef (hP.posSemidef.mul_mul_conjTranspose_same H)` then simpa [add_comm, conjTranspose_eq_transpose_of_trivial]; hS := (isUnit_iff_isUnit_det _).1 hSd.isUnit; hKS by show … ; rw [Matrix.mul_assoc, nonsing_inv_mul _ hS, Matrix.mul_one]; then K R Kᵀ = P Hᵀ Kᵀ - K (H P Hᵀ) Kᵀ by rw [← hKS]; simp only [mul_add, add_mul]; abel, then rw [transpose_sub, transpose_one, transpose_mul]; simp only [sub_mul, mul_sub, one_mul, mul_one, mul_assoc]; abel. No symmetry of P is needed. Trap: `simp only [K, Matrix.mul_assoc, nonsing_inv_mul _ hS]` silently does not fire, because mul_assoc rewrites the S inside the goal. Matrix.PosSemidef.add_posDef is an unknown constant. review/r4.lean: simp_all fails on the main statement. |
| Woodbury identity exists (BANNED in the information-form hard; reviewer re-verified) | yes | review/r1.lean: Matrix.add_mul_mul_inv_eq_sub : IsUnit A → IsUnit C → IsUnit (C⁻¹ + V * A⁻¹ * U) → (A + U * C * V)⁻¹ = A⁻¹ - A⁻¹ * U * (C⁻¹ + V * A⁻¹ * U)⁻¹ * V * A⁻¹; Matrix.PosDef.inv : M.PosDef → M⁻¹.PosDef. review/r3.lean: info_form statement (P⁻¹ + Hᵀ * R⁻¹ * H)⁻¹ = (1 - gainK P H R * H) * P elaborates with sorry. |
| Log-odds batch posterior and order invariance | yes | review/r1.lean: List.Perm.foldl_eq : [RightCommutative f] → l₁.Perm l₂ → ∀ b, foldl f b l₁ = foldl f b l₂. review/r3.lean: fold_ok statement (l.Perm (List.ofFn fun i => (a i, b i)) → l.foldl upd (logit π) = logit (post π a b)) elaborates. Draft: logodds_batch compiled via one_sub_div, field_simp, Real.log_mul/log_div/log_prod; simp [logit, post] fails; the clamped counterexample closes by unfold; norm_num. |
| Markov localization predict preserves mass | yes | Draft: ∑ j, predict T b j = ∑ i, b i by rw [Finset.sum_comm]; simp [← Finset.mul_sum, hT] compiled. |
| Bayes-filter path weight: index elaboration (reviewer re-verified) | yes | review/r4.lean: #print joint shows `L (↑k + 1) (x k.succ)` for k : Fin t with L : ℕ → Fin n → ℝ, so there is no Fin wrap-around. The spec should still write (k : ℕ) + 1 explicitly. Fin.snocEquiv : α (Fin.last n) × ((i : Fin n) → α i.castSucc) ≃ ((i : Fin (n+1)) → α i) checked. Draft: `induction t <;> simp_all [alpha, joint]` fails. |
| RANSAC counting and log bound (reviewer re-verified) | yes | review/r1.lean: Fintype.card_piFinset_const : (Fintype.piFinset fun _ => s).card = s.card ^ n; div_le_iff_of_neg : c < 0 → (b / c ≤ a ↔ a * c ≤ b). review/r3.lean: the full statement with (Finset.univ.filter (fun r : Fin k → Fin n → Fin N => ∃ i, ∀ j, r i j ∈ I)).card / Fintype.card (Fin k → Fin n → Fin N) elaborates. |
| Complex-plane registration identities | yes | review/r1.lean: Complex.sq_norm : ‖z‖^2 = normSq z; pow_le_pow_left₀ : 0 ≤ a → a ≤ b → ∀ n, a^n ≤ b^n. Draft: (u*w).re ≤ ‖w‖ for ‖u‖ = 1 via re_le_norm and norm_mul; the optimum (conj w/‖w‖ * w).re = ‖w‖ and the centering identity compiled (the ∑ (d i - m) = 0 step needs (N : ℂ) ≠ 0). |
| SAT soundness without max/min; completeness via Hahn–Banach (reviewer re-proved soundness) | yes | review/r3.lean compiled: rw [Set.disjoint_left]; intro x hx hxB; for each b, convexHull_min (fun a ha => h a ha b hb) (convex_halfSpace_lt (innerₛₗ ℝ v).isLinear _) puts hull A below ⟪v,b⟫; then convexHull_min … (convex_halfSpace_gt (innerₛₗ ℝ v).isLinear _) puts hull B above ⟪v,x⟫; lt_irrefl. `constructor <;> aesop` fails on both directions. #check geometric_hahn_banach_compact_closed (Convex s → IsCompact s → Convex t → IsClosed t → Disjoint s t → ∃ f u v, …), Set.Finite.isCompact_convexHull, InnerProductSpace.toDual_symm_apply : inner 𝕜 ((toDual 𝕜 E).symm y) x = y x OK. |
| Unicycle arc odometry derivative and ICC circle | yes | Draft: HasDerivAt for x via (((h1.sin.sub_const _).const_mul (v/ω)).const_add x0).congr_deriv (by field_simp) compiled; circle by nlinarith [Real.sin_sq_add_cos_sq (θ0+ω s)] compiled. `convert … using 1` yields instance goals. |
| 2R arm: Jacobian, \|fk\|², complex form, IK names (reviewer re-verified names and IK statement) | yes | review/r1.lean: Complex.norm_mul_exp_arg_mul_I : ↑‖x‖ * cexp (↑x.arg * I) = x; Real.cos_arccos : -1 ≤ x → x ≤ 1 → cos (arccos x) = x. review/r3.lean: the IK statement with let θ2 := Real.arccos …, w : ℂ := l1 + l2 * cexp (θ2 * I), θ1 := arg (x + y*I) - arg w, fk l1 l2 θ1 θ2 = (x, y) elaborates, and simp leaves it open. Draft: \|fk\|² identity by linear_combination, the complex form by Complex.ext <;> simp [...] <;> ring, and HasDerivAt.add producing `(θ1 + θ2) t` (Pi.add trap). |
| Names that do not exist at the pin | **no** | Unknown (draft plus reviewer): Matrix.PosSemidef.add_posDef (reviewer, r4.lean), Matrix.specialOrthogonalGroup.coe_inv, Matrix.mul_mem_specialOrthogonalGroup, Quaternion.mul_re, Quaternion.star_re, Complex.abs_mul_exp_arg_mul_I, isLinearMap_inner, Matrix.PosSemidef.posDef_add, Real.pow_le_pow_left₀. Deprecated: ProbabilityTheory.variance_mul. |

**Open questions for the topic pilot:**

- Simulation boundary (settled): topic 28 owns rigid-body and contact simulation and topic 27 owns planning/RL. This topic adds only the sensor-simulation piece (lidar_beam_ray_cast). If 28 also plans simulated sensors, move that medium there.
- A seventh hard was dropped by the draft: the steady-state scalar Kalman Riccati recursion P ↦ (P+Q)R/(P+Q+R) converging to its positive fixed point. It overlaps the contraction lessons of M107/H071 (and any fixed-point problem in 28). Add it back only if the topic needs a 'filter over time' hard beyond bayes_filter_forward_recursion.
- SAT completeness restricted to edge normals (what collision libraries implement) stays out. It is likely well over 2 h.
- The full DESIGN §11 tier-honesty sweep (all 13 tactics including exact? and try?) has still only run on subsets: simp, simp_all, aesop, grind, nlinarith. Run it on the final stubs, especially lidar_beam_ray_cast (new), unit_quaternion_rotation_matrix part (b) (ext/simp/ring closes it) and joseph_form_covariance part (a) (two library calls).

<details><summary>Reviewer's changes to the draft</summary>

- Scope: the boundary now names topics 27 (planning/RL) and 28 (physics simulation) instead of 'a separate topic, if the build adds one'.
- Added the medium lidar_beam_ray_cast: a single LaserScan beam reduced to a named subset, cast against a circle, with first-hit soundness and no-return completeness. It is the sensor-simulation and measurement-model piece that fits geometry and estimation. The statement and key identity were probed in review/r6.lean. A modeling rule for the LaserScan subset was added.
- planar_2r_arm_jacobian: fixed an ill-typed statement. '(fk …).k' does not typecheck because fk returns ℝ × ℝ, so part (a) now states two HasDerivAt facts with explicit Jacobian entries.
- separating_axis_convex_polygons: corrected the solution notes. Soundness needs no max/min or empty-set handling: convexHull_min twice with convex_halfSpace_lt/gt, re-proved in 6 lines. Constructs were updated, the time lowered to 10-15 min, and the boundary with lean 27's edge/half-plane test noted.
- joseph_form_covariance: re-proved (b) and (c). Matrix.PosSemidef.add_posDef does not exist, so S PosDef comes from hR.add_posSemidef plus add_comm. Added the simp-only/mul_assoc trap, and recorded that P need not be symmetric.
- kalman_information_form: noted that PosSemidef.add_posDef is absent, and spelled out the (c) route via PosDef.inv plus the PSD term.
- bayes_filter_forward_recursion: the spec now writes L ((k : ℕ) + 1) explicitly. The reviewer verified that the draft's `L (k+1)` elaborates to L (↑k + 1), so there is no Fin wrap-around, but the cast is now visible. Part (b) now states the posterior explicitly as a ratio of filtered sums.
- ransac_trial_count: the time was lowered from 1-1.5 h to 45-75 min, still within the hard band.
- markov_localization_step: the time was lowered to 10-15 min, because the mass part closes by simp.
- unit_quaternion_rotation_matrix: recorded that part (b) is routine (ext/fin_cases/simp/ring) and that grind fails on the kernel part (c). The medium's weight is in (a) and (c).
- features_checked: added reviewer re-verifications (yaw SO(3) tier, SE3 inverse/isometry tier, quaternion composition and kernel tier, epipolar grind failure, the Woodbury and PosDef.inv signatures, the Joseph proof, SAT soundness, the IK/RANSAC/log-odds statement elaboration, the Bayes index elaboration, the LiDAR identity). Added PosSemidef.add_posDef to the missing-names list.
- Open questions: the 'simulation?' question is replaced by a concrete boundary confirmation against lean 27/28. The centering-reuse and H097-overlap questions are resolved as acceptable and recorded in the entries' notes.

</details>
