# Lean 28 · Simulation: contact, constraints and dynamics

Catalog section for `lean/medium|hard/28_simulation_contact_and_dynamics/` (warm-ups in `lean/easy/`). Part of `plan/BUILD_SPEC.md`; index and change log in [`../lean.md`](../lean.md). Source: catalog run, reviewed.

## Topic conventions

**Topic conventions** (fixed by the pilot: E190–E193, M395)

- **Layout.** Each problem has four files: `problem.lean`, `solution.lean`, `guide.lean`, `cheatsheet.md`. Use `import Mathlib` and header tag `mathlib`. E193 is core-only (no import, no tag, `Nat` not `ℕ`), but M415, M416, H234 and H235 follow their own catalog entry. Add `open scoped InnerProductSpace` when `⟪·,·⟫_ℝ` appears (E192). Namespaces are `M###`/`H###`, and `M###Guide` for the guide. The solution differs from the problem only by proofs, `-- WHY:` comments and the learner's own lemmas.
- **Frozen spec.** Definitions go in one `-- BEGIN SPEC`/`-- END SPEC` region. Each theorem has its own region ending in `:=`, with `sorry` below `-- END SPEC` and the SKELETON comment above the region. No problem ID appears in spec text.
- **Shared definitions.** Copy these byte for byte, only where the catalog entry uses them:
  - `noncomputable def collide (m1 m2 e v1 v2 : ℝ) : ℝ × ℝ :=`, next line `let j := (1 + e) * (m1 * m2 / (m1 + m2)) * (v1 - v2)`, next line `(v1 - j / m1, v2 + j / m2)` (E190, M395; next M396).
  - `noncomputable def KE (m1 m2 : ℝ) (p : ℝ × ℝ) : ℝ :=`, next line `m1 * p.1 ^ 2 / 2 + m2 * p.2 ^ 2 / 2` (M395, two bodies only). M397 has its own `KE` on `Twist`; M401 uses `KEw`.
  - `def Comp (z w : ℝ) : Prop := 0 ≤ z ∧ 0 ≤ w ∧ z * w = 0` (E191; next H231): impulse first, separating velocity second.
  - `abbrev V2 : Type := EuclideanSpace ℝ (Fin 2)` (E192; next M400, M402, M403). Normal part: `⟪n, v⟫_ℝ • n`, with `n` in the left slot.
  - `def run {S I : Type} (step : S → I → S) (s : S) (xs : List I) : S := xs.foldl step s` (E193), for input-driven simulations. The catalog's `run` in M402, M403, H230 (indexed by k), M416 (fuel) and H242 (topple log) are different functions: give each a docstring saying what it returns.
- **State and signs.** State is a plain pair or a function argument, and a step returns the new state. Body 1 loses `j` and body 2 gains it; relative velocity is body 2 minus body 1; contact normals point away from the surface; `a < 0` means moving in.
- **Hypotheses.** Put `0 < m1`, `0 < m2`, `0 ≤ e`, `e ≤ 1`, `‖n‖ = 1` on the theorem, never inside a definition, and only where needed: `restitution_law` and `collide_momentum` hold for every `e`, and `collide_energy_eq_iff` needs only `0 ≤ e`.
- **Environment.** There is no channel, crash or leakage model. Nondeterminism is an explicit input list or function, quantified universally. A snapshot is `run step s (xs.take k)`; the inputs still to replay are `xs.drop k`.
- **Model limits.** State on the card what the model does not check. Example: `collide` has no contact or approach test, so it applies an impulse even to separating bodies.
- **Naming.** Functions are short lowercase names (`collide`, `tangential`); predicates and energies are capitalized (`Comp`, `KE`). Theorems are snake_case and say the fact (`restitution_law`, `contact_iff_projection`, `collide_energy_le`, `collide_energy_eq_iff`). Hypotheses: `h1 h2` masses, `he0 he1` restitution, `hn` unit normal.
- **GOAL text.** Describe the physical event, define each domain word and symbol at first use, then list the claims in words.
- **SKELETON.** Header `SKELETON · theorem_name`, then numbered steps in words with entry numbers right-aligned (`R2 → R3`). After a hard step, print the resulting goal or hypothesis as a checkpoint (E190–E193 do this). For an `↔`, give each direction its own step, with one line per case.
- **Discovery.** If a proof needs an identity, tell the learner to state it as their own lemma above the theorem. Give its shape and enough values to find the missing factor, not the factor itself (M395: quadratic in `e`, 1/2 at 0, zero at 1 and -1). The exact identity appears from H2 on.
- **Hints.** H1 is the idea, H2 the lemma or route by entry number, H3 near-code.
- **Guide.** Part R has one `example` per tactic or lemma, with `P (…)` as the rest of the goal and `h` to finish. When a step changes a hypothesis, the goal is a bare `G` or `Q`. Part W works on other objects. Rename a placeholder that clashes with a letter of the exercise.
- **Placeholder objects** (never the exercise's own): `share` (weights, or a load on two springs) for `collide`; the `gap` between two means for the energy loss; `Between x y` for `Comp`; `max 0 x - max 0 (-x)` for contact `max` terms; vectors `a b c : E` in any real inner product space for `V2`; `balance b xs` (a bank account) for `run`.
- **Do not hand over the proof in Part W.** The learner found M395's W3 "nearly a template" for the third theorem. In later mediums, let W examples show single techniques or shorter chains, and leave at least one real choice (a case split, invariant or identity) to the exercise.
- **Card.** Order: Assumed/New here, model table if needed (E193), How to read an entry, Reading the goals, one Part per theorem, Traps, Cheatsheet table. Every `⊢` cell must be a state reached in `guide.lean` (`tools/guide_sync.py` checks). Say once that the final `sorry` is replaced by `by` plus tactics: the learner noted that M395 never does.
- **Fractions.** `simp only [defs]; field_simp; ring` closes `restitution_law`, `collide_momentum` and the energy-loss identity. `field_simp` gets `m1 + m2 ≠ 0` from `0 < m1` and `0 < m2`. `ring` before `field_simp` fails. `unfold collide` leaves `have j := …` in the goal; `simp only [collide]` removes it.
- **Energy inequalities.** `nlinarith` fails on the unfolded M395 inequality. Prove `before - after = product` first, then use `positivity` and `linarith`. `positivity` cannot sign a subtraction, so first add `have : 0 ≤ 1 - e ^ 2 := by nlinarith`.
- **Equality cases.** Use `rw [mul_eq_zero, mul_eq_zero] at h`, then `rcases h with (he | hm) | hv`. Choose `left`/`right` before arithmetic: `nlinarith` fails on `e = 1 ∨ v1 = v2`. It proves `e = 1` only with `0 ≤ e` in context, since `e = -1` also solves `1 - e ^ 2 = 0`.
- **Contact and `max`.** `linarith` treats `max` as an unknown and does not split products. Split with `mul_eq_zero.mp` or `le_total a 0`, then `rw [max_eq_left (by linarith)]` or `max_eq_right`. The E191 card records that `unfold Comp; grind` closes that theorem, so probe any new contact statement against `grind`.
- **Vectors and folds.** For a normal component, rewrite with the definition, `inner_sub_right`, `inner_smul_right`, `real_inner_self_eq_norm_sq`, `hn`, then `ring` (`ring` does not read `hn`). For runs, unfold before `List.foldl_append`; `unfold run` opens every occurrence, `rw [run]` only the first and its copies. Merge a run of a run with `rw [← run_append]`.
- **Running Lean.** Use `./check`, and do not guess `ELAN_HOME` for direct `lake` calls: the M395 learner did, and elan downloaded a 2.8 GB toolchain into `.toolchain/elan`.


**Scope:** Topic 28 covers the core of a physics engine and of simulation loops. It includes impulse-based collisions (restitution, momentum, energy, the effective mass of a spinning body, Newton's cradle), swept (continuous) collision detection versus tunnelling, contact as complementarity (a 1-D LCP, an n-contact LCP with uniqueness and its QP, projected Gauss-Seidel), Coulomb friction as projection onto the friction disk, velocity constraints (Gauss's least constraint, drift, Baumgarte stabilization), position-based dynamics, the inertia tensor (parallel axis), two continuous rigid-body/constraint ODE facts (an index-reduced pendulum, torque-free Euler equations), and simulation-loop correctness (the fixed-timestep accumulator, discrete-event vs fixed-tick equivalence, rollback netcode). Boundaries: topic 07 owns integrator accuracy and stability (Euler global error H072, M122 symplectic Euler energy, M118 and M123 stability, H075 heat scheme, the planned symplectic-area and leapfrog-reversibility additions, H071 Jacobi, H074 least squares). Topic 10 owns oscillator energy (M185, M192, H111). Topic 06 owns Monte Carlo variance and the LLN (M091, M092, H050), so no Monte Carlo problem appears here. Topic 20 owns feedback control. No problem here is about integrator order or convergence rates.

**Libraries and features:** Mathlib only (`import Mathlib`), no physlib, so the header tag is `mathlib`. physlib has a continuum `RigidBody` with the parallel-axis theorem already proved (Physlib/ClassicalMechanics/RigidBody/Basic.lean:159, `inertiaTensorAbout_eq_centerOfMass_add_pointMass`). Its `euler_equations` (line 314) is only an `informal_lemma`, and physlib has no collision, contact or friction modules. So the point-mass and ODE problems here duplicate no physlib problem. APIs used:
- Real algebra: `field_simp`, `ring`, `linear_combination` (with the unit-normal hypothesis), `nlinarith` with hints, `max`/`min`, `abs_max_sub_max_le_abs`, `abs_of_nonneg`/`abs_of_nonpos`, `div_le_iff₀`, `div_mul_cancel₀`.
- Vectors: `EuclideanSpace ℝ (Fin 2)` and `(Fin 3)` with `open scoped InnerProductSpace`: `⟪·,·⟫_ℝ`, `inner_sub_right`, `inner_smul_right`, `inner_add_right`, `real_inner_self_eq_norm_sq`, `norm_add_sq_real`, `norm_smul`, `norm_sub_norm_le`, `match_scalars`, `module`.
- Matrices: `Matrix (Fin n) (Fin n) ℝ` with `*ᵥ`, `⬝ᵥ`, `Matrix.mulVec_sub`, `dotProduct_sub`, `sub_dotProduct`, `Matrix.dotProduct_mulVec`, `Matrix.vecMulVec`, `Matrix.vecMulVec_apply`, `Matrix.one_apply`, `fin_cases`.
- Finset sums: `Finset.sum_nonneg`, `Finset.sum_pos'`, `Finset.mul_sum`, `Finset.sum_sub_distrib`, `Finset.sum_range_succ`.
- Limits and fixed points: `tendsto_pow_atTop_nhds_zero_of_abs_lt_one`, `ContractingWith`, `ContractingWith.fixedPoint`, `ContractingWith.tendsto_iterate_fixedPoint`, `LipschitzWith.of_dist_le_mul`, `Real.toNNReal`, `Real.toNNReal_lt_one`, `Tendsto.prodMk_nhds`.
- Derivatives: `HasDerivAt.{mul,add,pow,const_mul,congr_deriv,differentiableAt,deriv}`, `is_const_of_deriv_eq_zero`.
- Lists and iteration: `Function.update`, `Pi.single`, `Function.iterate_add_apply`, `Function.iterate_succ_apply'`, `List.foldl_append`, `List.take_append_drop`, `List.Pairwise`, `List.filter_append`, `List.getLast?_append`.
- Recursion: well-founded recursion with `termination_by`/`decreasing_by omega`, `Nat.strong_induction_on`, `Nat.div_eq_sub_div`, `Nat.mod_eq_sub_mod`, `Nat.add_mul_div_left`, `Nat.ceil`.

**Modeling rules** (every problem in this topic states these):

- Time is discrete: a step index k : ℕ with a fixed step h > 0. The exceptions are the two continuous-ODE hards (index-reduced pendulum, torque-free Euler equations) and the swept-collision medium, which quantifies over the continuous time s ∈ [0, h] inside one step of linear motion. In the ODE hards a trajectory is given as functions ℝ → ℝ that satisfy HasDerivAt hypotheses for every t. The problem never claims that a solution exists or is unique.
- Physical quantities are in ℝ. Timing quantities are in ℕ ticks (accumulator, discrete-event simulation, netcode frames). There are no floats and no trigonometry: orientation appears only through the angular velocity ω, and rotation matrices are never needed.
- Geometry is 2-D first. Contact normals, tangent velocities, the pendulum and the Baumgarte line live in V2 := EuclideanSpace ℝ (Fin 2). The swept-collision test is 1-D (a slab [a, b]). The PBD particles and the inertia tensor use Fin 3, the inertia tensor because it is inherently 3x3. The planar rigid body is written in scalar coordinates (vx, vy, ω), with the 2-D cross product cross2 r n := rx*ny - ry*nx. A unit normal is stated as ‖n‖ = 1 or as nx^2 + ny^2 = 1.
- Collisions are impulse-based: velocities jump instantaneously by an impulse j along the contact normal. Masses and inertias are > 0, and the restitution e satisfies 0 ≤ e ≤ 1 wherever an energy claim is made. Newton's restitution law: the post-impact normal separation velocity is -e times the approach velocity. The 1-D two-body map collide m1 m2 e v1 v2 := (v1 - j/m1, v2 + j/m2) with j := (1+e)*(m1*m2/(m1+m2))*(v1-v2) is frozen byte-identically in every file that uses it.
- Contact is complementarity. Comp z w := 0 ≤ z ∧ 0 ≤ w ∧ z * w = 0 (the impulse z is complementary to the separating velocity w). The n-contact LCP is LCP M q z := 0 ≤ z ∧ 0 ≤ M *ᵥ z + q ∧ z ⬝ᵥ (M *ᵥ z + q) = 0, where M is the Delassus (contact-space inverse inertia) matrix. Positive definiteness is stated as ∀ x ≠ 0, 0 < x ⬝ᵥ (M *ᵥ x), not as Matrix.PosDef. Two-contact problems write M = [[a, b], [b, d]] in scalars, with 0 < a and 0 < a*d - b^2.
- Coulomb friction is isotropic. The tangential impulse must lie in the disk of radius c := μ · (normal impulse) ≥ 0. c is a given parameter; μ and the normal solve are not modeled.
- Constraints: a velocity constraint is one row J (J ⬝ u = 0) under a diagonal mass matrix, and its projection is the mass-weighted orthogonal projection. A position constraint C(x) is projected PBD-style with inverse masses w ≥ 0 (w = 0 means pinned). Baumgarte adds (β/h)·C to the velocity-level constraint.
- Collision detection: a discrete (endpoint) test samples positions only at step boundaries. A swept test asks whether the straight-line motion during the step meets the obstacle at some s ∈ [0, h]. Tunnelling is a discrete-test miss that the swept test catches.
- A simulation is a pure function: step : S → I → S, and run := List.foldl step. Lockstep and rollback reason only about this function and the recorded inputs. The rollback model has two players. Local inputs loc : ℕ → A are known immediately, remote inputs rem : ℕ → A arrive in frame order, and the prediction repeats the last received remote input.
- Discrete-event model: event times are absolute ℕ ticks. A handler returns follow-up events with relative delay ≥ 1 (a frozen hypothesis), and events at equal times are processed FIFO (stable insertion). The fixed-tick model processes bucket t at tick t. A sorted queue is List.Pairwise (fun a b => a.1 ≤ b.1), because List.Sorted does not exist at the pin.
- Liveness, which Lean allows, appears only as ∃ K, ∀ k ≥ K, … over an explicitly defined run (the ball comes to rest) or as ∃ k over a step-iterated execution (discrete-event simulation).

| ID | Title | Tier | Time | Was |
|---|---|---|---|---|
| E190 | Newton's restitution law for a 1-D impulse collision | easy | 2-3 min |  |
| E191 | A single contact is a complementarity problem solved by a projection | easy | 2-3 min |  |
| E192 | The tangential part of a contact velocity | easy | 2 min |  |
| E193 | Simulation as a pure function: restoring a snapshot and replaying | easy | 2 min |  |
| M395 | Impulse collisions conserve momentum and never create energy | medium | 10-15 min |  |
| M396 | Newton's cradle: equal-mass elastic collisions pass the impulse along | medium | 10-15 min |  |
| M397 | Contact impulse on a spinning planar body: effective mass | medium | 15-20 min |  |
| M398 | Swept collision detection: continuous-time overlap and tunnelling | medium | 15-20 min |  |
| M399 | Multi-contact LCP: uniqueness and the contact QP | medium | 15-20 min |  |
| M400 | Coulomb friction as projection onto the friction disk | medium | 15-20 min |  |
| M401 | Velocity projection is Gauss's principle of least constraint | medium | 15-20 min |  |
| M402 | Velocity-level constraints drift: the pendulum rod keeps growing | medium | 15 min |  |
| M403 | Baumgarte stabilization shrinks the constraint error geometrically | medium | 15-20 min |  |
| M404 | Position-based dynamics: projecting a distance constraint | medium | 10-15 min |  |
| M405 | The parallel axis theorem for the inertia tensor of point masses | medium | 20 min |  |
| M406 | Fix your timestep: the accumulator loop is frame-rate independent | medium | 15-20 min |  |
| M407 | Separating axis test for convex polygons | medium | 10-15 min |  |
| M415 | Sweep-and-prune finds exactly the overlapping pairs | medium | 15-20 min |  |
| M416 | Causal handlers keep the simulation clock monotone | medium | 15-20 min |  |
| H230 | A speculative-contact ball never penetrates, never gains energy, and comes to rest | hard | 1-1.5 h |  |
| H231 | Projected Gauss–Seidel solves a two-contact LCP | hard | 1-1.5 h |  |
| H232 | An index-reduced pendulum keeps its length, and the rod does no work | hard | 40-60 min |  |
| H233 | Torque-free rigid body: two conserved quantities and minor-axis stability | hard | 45-75 min |  |
| H234 | Next-event time advance agrees with fixed-tick simulation | hard | 1.5-2 h |  |
| H235 | Rollback netcode converges to the authoritative simulation | hard | 1-1.5 h |  |
| H242 | The Abelian sandpile: every stabilization topples the same sites equally often | hard | 45-75 min |  |

#### E190 · Newton's restitution law for a 1-D impulse collision

`restitution_law_of_an_impulse_collision` · easy · 2-3 min

- **Spec:** The spec defines collide (m1 m2 e v1 v2 : ℝ) : ℝ × ℝ := let j := (1+e)*(m1*m2/(m1+m2))*(v1-v2); (v1 - j/m1, v2 + j/m2): the post-impact velocities of two bodies on a line after an impulse j along the contact normal. For 0 < m1 and 0 < m2, prove (collide m1 m2 e v1 v2).2 - (collide m1 m2 e v1 v2).1 = -e * (v2 - v1): the separation velocity is -e times the approach velocity.
- **Constructs:** noncomputable def with let, Prod projections, simp only unfolding, field_simp, ring
- **Notes:** Introduces collide. The two-body and cradle mediums copy it verbatim. `simp only [collide]; field_simp; ring` closes it (probed), and so does `simp [collide]; grind`, which is fine for an easy. The card defines e (0 = perfectly inelastic, 1 = elastic) and the reduced mass m1*m2/(m1+m2).

#### E191 · A single contact is a complementarity problem solved by a projection

`single_contact_lcp` · easy · 2-3 min

- **Spec:** The spec defines Comp (z w : ℝ) : Prop := 0 ≤ z ∧ 0 ≤ w ∧ z * w = 0 (the contact impulse z is complementary to the separating velocity w). For a unit-mass body whose normal velocity before the impulse is a, the velocity after it is a + z. Prove ∀ a z, Comp z (a + z) ↔ z = max 0 (-a): the 1-D contact LCP has exactly one solution, the projection of -a onto [0, ∞).
- **Constructs:** Prop-valued def, iff, max, case split on the sign of a
- **Notes:** `unfold Comp; grind` closes it (re-probed), which is fine for an easy. Introduces Comp, which the n-contact LCP medium and the PGS hard reuse. The card explains z ⊥ w: either there is no impulse or there is no separation.

#### E192 · The tangential part of a contact velocity

`tangential_part_of_a_contact_velocity` · easy · 2 min

- **Spec:** In V2 := EuclideanSpace ℝ (Fin 2), for a contact normal n with ‖n‖ = 1 and any velocity v, prove ⟪n, v - ⟪n, v⟫_ℝ • n⟫_ℝ = 0: removing the normal component leaves the purely tangential velocity, which is what friction acts on.
- **Constructs:** EuclideanSpace ℝ (Fin 2), ⟪·,·⟫_ℝ with open scoped InnerProductSpace, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq
- **Notes:** Inner-product warm-up for the friction, drift and Baumgarte mediums. The rw chain plus ring closes it, and simp with the same lemmas does too (draft probe). The card must show the `open scoped InnerProductSpace` line and the _ℝ subscript. Renamed from removing_the_normal_velocity so the title names the contact meaning.

#### E193 · Simulation as a pure function: restoring a snapshot and replaying

`replay_from_a_snapshot` · easy · 2 min

- **Spec:** For any step : S → I → S, define run step s xs := xs.foldl step s. Prove (a) run step s (xs ++ ys) = run step (run step s xs) ys and (b) ∀ k, run step (run step s (xs.take k)) (xs.drop k) = run step s xs: saving the state at frame k and replaying the remaining inputs reproduces the full run (deterministic lockstep).
- **Constructs:** List.foldl, List.foldl_append, List.take_append_drop, simp
- **Notes:** (a) closes by `simp [run]`, and (b) closes by `simp [run, ← List.foldl_append]` (re-probed). Introduces run and the snapshot vocabulary for the rollback hard. The card explains why determinism (a pure step) is the basis of lockstep netcode.

#### M395 · Impulse collisions conserve momentum and never create energy

`impulse_collision_conserves_momentum_and_dissipates_energy` · medium · 10-15 min

- **Spec:** With collide copied verbatim from the restitution warm-up and KE m1 m2 (p : ℝ × ℝ) := m1*p.1^2/2 + m2*p.2^2/2, assume 0 < m1, 0 < m2, 0 ≤ e ≤ 1 and let p' := collide m1 m2 e v1 v2. Prove (a) m1*p'.1 + m2*p'.2 = m1*v1 + m2*v2, (b) KE m1 m2 p' ≤ KE m1 m2 (v1, v2), and (c) KE m1 m2 p' = KE m1 m2 (v1, v2) ↔ e = 1 ∨ v1 = v2.
- **Constructs:** discovering and proving the loss identity by field_simp; ring, nonnegativity of a product, mul_eq_zero for the equality case
- **Notes:** `nlinarith` and `grind` FAIL on (b) after unfolding (draft probe). The lesson is the identity KE - KE' = (1-e^2)/2 * (m1*m2/(m1+m2)) * (v1-v2)^2, which closes by `simp only [KE, collide]; field_simp; ring`. Trap in (c): from 1 - e^2 = 0 you need 0 ≤ e to conclude e = 1.

#### M396 · Newton's cradle: equal-mass elastic collisions pass the impulse along

`newtons_cradle_passes_the_impulse_along` · medium · 10-15 min

- **Spec:** The velocities of a row of balls are u : ℕ → ℝ, all with mass m > 0. hit m i u replaces u i and u (i+1) by the two components of collide m m 1 (u i) (u (i+1)) (two Function.update calls). The cascade is sweep m 0 u = u and sweep m (k+1) u = hit m k (sweep m k u). Prove (a) ∀ a b, collide m m 1 a b = (b, a) and (b) ∀ n v, sweep m n (Pi.single 0 v) = Pi.single n v: if the first ball moves, after the cascade only ball n moves, at the same speed.
- **Constructs:** Function.update, Pi.single, induction on the cascade length, funext with case analysis on the index
- **Notes:** The manual proof compiles (draft: simp only [sweep, hit, ih, sw]; ext j; by_cases j = k+1 and j = k), and `induction n <;> grind [...]` FAILS. Part (a) is the physics: equal masses with e = 1 swap velocities. Part (b) is the multi-body bookkeeping. It differs from the two-body medium in having no energy argument, a multi-body state and an induction. Modeling caveat on the card: idealized sequential pairwise collisions, the standard engine treatment, not simultaneous impact.

#### M397 · Contact impulse on a spinning planar body: effective mass

`contact_impulse_on_a_spinning_body` · medium · 15-20 min

- **Spec:** A planar rigid body has mass m > 0, inertia I > 0 and twist t = (vx, vy, ω) (a structure Twist). It hits a fixed surface at offset (rx, ry) from its center of mass, with unit normal (nx, ny), nx^2 + ny^2 = 1. The spec defines the normal contact velocity vn t := (vx - ω*ry)*nx + (vy + ω*rx)*ny, the inverse effective mass k := 1/m + (rx*ny - ry*nx)^2/I, the impulse j := -(1+e)*vn t/k, and the update t' := (vx + j/m*nx, vy + j/m*ny, ω + j/I*(rx*ny - ry*nx)). Prove (a) vn t' = -e * vn t; (b) 0 ≤ e ≤ 1 → KE t' ≤ KE t, with KE t := m*(vx^2+vy^2)/2 + I*ω^2/2; (c) the angular momentum about the contact point is unchanged: I*ω' - m*(rx*vy' - ry*vx') = I*ω - m*(rx*vy - ry*vx); (d) 0 ≤ e → vn t ≤ 0 → 0 ≤ j.
- **Constructs:** structure for the twist, 2-D cross product, effective mass, field_simp plus linear_combination with the unit-normal hypothesis, sign of a quotient
- **Notes:** Reviewer re-probe: nlinarith FAILS on (b) both before and after field_simp. A full proof compiles. KE' - KE = j*vn + j^2*k/2 by `field_simp; linear_combination (j^2 * I) * hn`, then j*vn + j^2*k/2 = -(1-e^2)*vn^2/(2k) by `field_simp; ring`, then nonnegativity. (a) needs a linear_combination multiplier of hn too, so finding it is part of the lesson. (c) closes by `field_simp; ring`, and (d) is a sign lemma, so both are short. It differs from the two-body medium in the rotational part of the effective mass and the conservation about the contact point. No trigonometry.

#### M398 · Swept collision detection: continuous-time overlap and tunnelling

`swept_collision_test_prevents_tunnelling` · medium · 15-20 min

- **Spec:** During one step a particle moves linearly from x to x + h*v (h ≥ 0). A wall occupies the slab [a, b] with a ≤ b. The spec defines Swept x v h a b := ∃ s, 0 ≤ s ∧ s ≤ h ∧ a ≤ x + s*v ∧ x + s*v ≤ b (the particle meets the wall at some instant of the step) and InSlab a b p := a ≤ p ∧ p ≤ b. Prove (a) the swept (CCD) test is exact: Swept x v h a b ↔ (min x (x + h*v) ≤ b ∧ a ≤ max x (x + h*v)); (b) the discrete endpoint test cannot tunnel when the step is short: h * |v| ≤ b - a → Swept x v h a b → InSlab a b x ∨ InSlab a b (x + h*v); (c) without that bound it can: ∃ x v, Swept x v 1 0 1 ∧ ¬ InSlab 0 1 x ∧ ¬ InSlab 0 1 (x + v).
- **Constructs:** existential witness by an explicit time of impact s := (a-x)/v or (b-x)/v, min/max case analysis, div_le_iff₀ / div_le_iff_of_neg, abs case split, a concrete counterexample by norm_num
- **Notes:** NEW entry: tunnelling and continuous collision detection are core simulation content that no other entry covers. Reviewer probes: `grind` FAILS on (a), `aesop` hits its rule limit on the ← direction, and `grind` FAILS on (b). Manual proofs of (a) (about 30 lines, splitting on the sign of v and on x ∈ slab) and of (b) (about 10 lines) compile. (c) is a witness such as x = -1, v = 3. The 1-D slab is the reduced model of a swept-sphere test; 2-D or 3-D swept tests are out of scope.

#### M399 · Multi-contact LCP: uniqueness and the contact QP

`contact_lcp_uniqueness_and_least_action` · medium · 15-20 min

- **Spec:** For M : Matrix (Fin n) (Fin n) ℝ (the Delassus matrix) and q : Fin n → ℝ, define LCP M q z := 0 ≤ z ∧ 0 ≤ M *ᵥ z + q ∧ z ⬝ᵥ (M *ᵥ z + q) = 0. Prove (a) if ∀ x ≠ 0, 0 < x ⬝ᵥ (M *ᵥ x), then LCP M q z → LCP M q y → z = y; (b) if Mᵀ = M and ∀ x, 0 ≤ x ⬝ᵥ (M *ᵥ x), then every LCP solution minimizes f x := x ⬝ᵥ (M *ᵥ x) / 2 + q ⬝ᵥ x over x ≥ 0: LCP M q z → ∀ x, 0 ≤ x → f z ≤ f x.
- **Constructs:** dotProduct and mulVec algebra (Matrix.mulVec_sub, dotProduct_sub, Matrix.dotProduct_mulVec for the symmetric cross term), nonnegativity of a dot product of nonnegative vectors (Finset.sum_nonneg), by_contra
- **Notes:** (a) compiles in about 12 lines via (z-y)·M(z-y) = -(z·w_y) - (y·w_z) ≤ 0, and `grind [LCP]` FAILS (draft). Path for (b): f x - f z = (x-z)·(Mz+q) + (x-z)·M(x-z)/2, and (x-z)·w_z = x·w_z ≥ 0; Mᵀ = M is needed for the cross term. Boundary: H074 is unconstrained least squares. Here the content is the complementarity/KKT link for a sign-constrained QP. Existence (Lemke) is out of scope; the PGS hard gives existence for n = 2.

#### M400 · Coulomb friction as projection onto the friction disk

`coulomb_friction_by_projection_onto_the_disk` · medium · 15-20 min

- **Spec:** The tangential velocity is v : V2 := EuclideanSpace ℝ (Fin 2), the mass is m > 0 and the friction bound is c ≥ 0 (c = μ · normal impulse). fric m c v := if m*‖v‖ ≤ c then -(m • v) else -((c/‖v‖) • v), and post m c v := v + (1/m) • fric m c v. Prove (a) ‖fric m c v‖ ≤ c (the impulse lies in the friction disk); (b) post m c v = 0 ↔ m*‖v‖ ≤ c (the contact sticks iff the impulse needed to stop lies in the disk); (c) maximal dissipation: ∀ g, ‖g‖ ≤ c → ‖post m c v‖ ≤ ‖v + (1/m) • g‖, so in particular (g = 0) ‖post m c v‖ ≤ ‖v‖ and sliding friction never adds kinetic energy.
- **Constructs:** split_ifs, norm_smul, norm_neg, positivity side conditions (‖v‖ > 0 in the sliding branch), reverse triangle inequality norm_sub_norm_le, scalar multiples of a vector
- **Notes:** Reviewer re-probe: `unfold post fric; split_ifs <;> simp_all` leaves both goals of (b) open, and the draft reports `grind [post, fric]` FAILS on (b) and (c). (a) compiles by split_ifs, norm_smul, abs_of_pos and field_simp. Path for (c): in the sliding branch post = (1 - c/(m‖v‖)) • v, so ‖post‖ = ‖v‖ - c/m ≤ ‖v‖ - ‖g‖/m ≤ ‖v + g/m‖. Trap: the learner must derive ‖v‖ > 0 from ¬ m‖v‖ ≤ c and c ≥ 0 before dividing. The draft's part (c) (the sliding impulse is -(c/‖post‖) • post) was dropped to fit the budget. The card mentions it as the textbook form of the sliding law.

#### M401 · Velocity projection is Gauss's principle of least constraint

`velocity_projection_is_gauss_least_constraint` · medium · 15-20 min

- **Spec:** Generalized velocities are v : Fin n → ℝ, the masses m : Fin n → ℝ satisfy ∀ i, 0 < m i, and there is one constraint row J ≠ 0 (admissible u satisfy ∑ i, J i * u i = 0). vproj m J v i := v i - (∑ k, J k * v k)/(∑ k, J k^2/m k) * (J i/m i) and KEw m u := ∑ i, m i * u i^2/2. Prove (a) ∑ i, J i * vproj m J v i = 0; (b) ∀ u, ∑ i, J i * u i = 0 → KEw m (vproj m J v - v) ≤ KEw m (u - v) (among admissible velocities, the projected one is closest to v in the kinetic metric); (c) KEw m (vproj m J v) ≤ KEw m v (enforcing the constraint never adds energy).
- **Constructs:** Finset sum algebra (Finset.mul_sum, Finset.sum_sub_distrib), positivity of a sum with one positive term (Finset.sum_pos'), mass-weighted orthogonality (Pythagoras in the kinetic metric)
- **Notes:** (a) compiles, and `grind [vproj]` FAILS (draft). Key fact for (b) and (c): δ := vproj - v = -α M⁻¹J, and ∑ m_i δ_i w_i = -α ∑ J_i w_i for every w, which is 0 when w is admissible. (b): take w := u - vproj, so KEw(u-v) = KEw(δ) + KEw(u - vproj). (c): take w := vproj, so KEw(v) = KEw(vproj) + KEw(δ). Corrected the draft's garbled note for (c). This is the velocity-level, linear counterpart of the PBD medium.

#### M402 · Velocity-level constraints drift: the pendulum rod keeps growing

`velocity_constraints_drift` · medium · 15 min

- **Spec:** A pendulum bob x : V2 hangs from a pivot at the origin under gravity g : V2. proj x u := u - (⟪x,u⟫_ℝ/‖x‖^2) • x removes the radial velocity, and step (x, v) := let u := proj x (v + h • g); (x + h • u, u), with run 0 = (x0, v0) and run (k+1) = step (run k). Prove (a) x ≠ 0 → ‖x + h • proj x u‖^2 = ‖x‖^2 + h^2 * ‖proj x u‖^2; (b) x0 ≠ 0 → ∀ k, ‖(run k).1‖^2 = ‖x0‖^2 + h^2 * ∑ j ∈ Finset.range k, ‖(run (j+1)).2‖^2. So the rod length never decreases and grows whenever the bob moves.
- **Constructs:** orthogonality from the projection, norm_add_sq_real, inner_smul_right, induction with a carried invariant (x_k ≠ 0), Finset.sum_range_succ
- **Notes:** (a) compiles (orthogonality lemma, then norm_add_sq_real, norm_smul, mul_pow, sq_abs), and `grind` FAILS (draft). In (b): reusing the frozen (a) means carrying x_k ≠ 0 (from ‖x_k‖^2 ≥ ‖x0‖^2 > 0). The identity also holds at x = 0 (proj 0 u = u), so a helper proved without the hypothesis avoids the invariant. Motivates the Baumgarte medium. This is a constraint fact, not an integrator-accuracy fact, so it does not duplicate topic 07.

#### M403 · Baumgarte stabilization shrinks the constraint error geometrically

`baumgarte_stabilization_of_a_line_constraint` · medium · 15-20 min

- **Spec:** A particle (x, v) ∈ V2 × V2 must stay on the line C(x) := ⟪n, x⟫_ℝ - d = 0 with ‖n‖ = 1 (a prismatic joint). For h ≠ 0, bstep (x, v) := let v1 := v + h • g; let v2 := v1 - (⟪n,v1⟫_ℝ + β/h * C x) • n; (x + h • v2, v2), and run iterates bstep from (x0, v0). Prove (a) C (bstep s).1 = (1-β) * C s.1 and ⟪n, (bstep s).2⟫_ℝ = -(β/h) * C s.1; (b) C (run k).1 = (1-β)^k * C x0; (c) 0 < β → β < 2 → Tendsto (fun k => C (run k).1) atTop (𝓝 0); (d) β = 1 → ∀ k ≥ 1, C (run k).1 = 0, and β = 0 → ∀ k, C (run k).1 = C x0 (pure velocity projection never repairs drift).
- **Constructs:** inner-product linearity, closed form by induction, tendsto_pow_atTop_nhds_zero_of_abs_lt_one with Tendsto.mul_const, abs_lt
- **Notes:** Reviewer re-probe: the first half of (a) closes by `simp [bstep, inner_add_right, inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq, hn]; field_simp; ring`, a 2-line part. The medium's weight is in (b)-(d), and the whole spec is not closed by grind (draft). Boundary with M118: (c) reuses M118's geometric-limit lemma, but the content here is the constraint-error recurrence that the velocity correction produces, plus the deadbeat (β = 1) and no-repair (β = 0) cases. If the pilot judges (c) a duplicate, replace it with the overshoot fact 1 < β < 2 → C_k * C_{k+1} ≤ 0.

#### M404 · Position-based dynamics: projecting a distance constraint

`pbd_distance_constraint_projection` · medium · 10-15 min

- **Spec:** Two particles p1 p2 : EuclideanSpace ℝ (Fin 3) with p1 ≠ p2 have inverse masses w1 w2 ≥ 0 with 0 < w1 + w2, and the rest length is L ≥ 0. pbd moves them along the normalized gradient: d := p1 - p2, C := ‖d‖ - L, u := (1/‖d‖) • d, p1' := p1 - (w1/(w1+w2)*C) • u, p2' := p2 + (w2/(w1+w2)*C) • u. Prove (a) ‖p1' - p2'‖ = L (one projection satisfies the constraint exactly); (b) w2 • p1' + w1 • p2' = w2 • p1 + w1 • p2 (the mass-weighted center is preserved; with m_i = 1/w_i this is m1 p1 + m2 p2); (c) w1 = 0 → p1' = p1 (a pinned particle does not move).
- **Constructs:** EuclideanSpace ℝ (Fin 3), norm_smul, norm_pos_iff, match_scalars/module for vector identities, field_simp
- **Notes:** (a) compiles by writing p1' - p2' = (L/‖d‖) • d via `match_scalars <;> field_simp <;> ring`, then norm_smul and abs_of_nonneg. (b) compiles by `simp only [pbd]; match_scalars <;> ring`. `grind [pbd]` FAILS on (a) (draft). Stating (b) with swapped inverse-mass weights avoids dividing by zero for pinned particles. The card explains why.

#### M405 · The parallel axis theorem for the inertia tensor of point masses

`parallel_axis_theorem_for_the_inertia_tensor` · medium · 20 min

- **Spec:** Point masses m : ι → ℝ ([Fintype ι]) sit at positions r : ι → Fin 3 → ℝ, with 0 < ∑ i, m i. The inertia tensor about c is inertia m r c := ∑ i, m i • (((r i - c) ⬝ᵥ (r i - c)) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - Matrix.vecMulVec (r i - c) (r i - c)), and the center of mass is com m r := (∑ i, m i)⁻¹ • ∑ i, m i • r i. Prove that for every point a, with d := com m r - a, inertia m r a = inertia m r (com m r) + (∑ i, m i) • ((d ⬝ᵥ d) • 1 - Matrix.vecMulVec d d).
- **Constructs:** Matrix ext with Matrix.sum_apply/smul_apply/one_apply/vecMulVec_apply, Finset.sum_smul, the weighted-deviation identity ∑ m_i (r_i - com) = 0, fin_cases on entries, ring
- **Notes:** Reviewer re-probe: the statement elaborates and `simp [inertia, com]; grind` FAILS. A ~25-line proof compiles (draft): deviation sum zero via Finset.sum_smul and mul_inv_cancel₀, then ext p q, the linear cross term vanishes, and `fin_cases p <;> fin_cases q <;> simp <;> ring`. Time raised to 20 min, the top of the band, because the matrix-entry bookkeeping is new to the learner. physlib proves the continuum version, but this problem imports Mathlib only and works with finite point masses, which is how engines compose compound bodies. Not a duplicate.

#### M406 · Fix your timestep: the accumulator loop is frame-rate independent

`fixed_timestep_accumulator_loop` · medium · 15-20 min

- **Spec:** Time is counted in integer ticks, with physics step h : ℕ, 0 < h. drain h acc runs the inner while-loop by well-founded recursion: if 0 < h ∧ h ≤ acc it returns (steps + 1, rest), where (steps, rest) := drain h (acc - h), and otherwise it returns (0, acc). frame h f (s, acc) dt := let r := drain h (acc + dt); (f^[r.1] s, r.2), and runFrames h f st dts := dts.foldl (frame h f) st. Prove (a) drain h acc = (acc / h, acc % h), so the loop runs ⌊acc/h⌋ steps and leaves a remainder < h; (b) runFrames h f (s0, 0) dts = (f^[dts.sum / h] s0, dts.sum % h); (c) frame-rate independence: dts.sum = dts'.sum → runFrames h f (s0, 0) dts = runFrames h f (s0, 0) dts'.
- **Constructs:** well-founded recursion (termination_by/decreasing_by omega) and its unfolding (rw [drain]), Nat.strong_induction_on, Nat.div_eq_sub_div/Nat.mod_eq_sub_mod, list induction generalizing the accumulator, Function.iterate_add_apply, Nat.add_mul_div_left
- **Notes:** drain with termination_by compiles, (a) is proved by strong induction, and `grind [drain]` FAILS (draft). Trap in (b): the induction must generalize over s and over an initial acc < h, stating the result as ((acc + sum)/h, (acc + sum) % h). (c) is a corollary of (b). The card shows how to unfold a well-founded def. Models the accumulator loop from Glenn Fiedler's article 'Fix Your Timestep!', without the spiral-of-death clamp or render interpolation.

#### M407 · Separating axis test for convex polygons

`separating_axis_convex_polygons` · medium · 10-15 min, moved here from topic 26

- **Spec:** Polygons are given by vertex sets A B : Finset (EuclideanSpace ℝ (Fin 2)), and the solid polygon is convexHull ℝ ↑A. Prove (∃ v, ∀ a ∈ A, ∀ b ∈ B, ⟪v, a⟫_ℝ < ⟪v, b⟫_ℝ) ↔ Disjoint (convexHull ℝ ↑A) (convexHull ℝ ↑B). The → direction is soundness (a separating axis certifies no collision of the solid polygons, not just of the vertices). The ← direction is completeness (disjoint convex polygons always have a separating axis).
- **Constructs:** convexHull_min, convex_halfSpace_lt/gt with (innerₛₗ ℝ v).isLinear, Set.disjoint_left, geometric_hahn_banach_compact_closed, Set.Finite.isCompact_convexHull, InnerProductSpace.toDual (symm, toDual_symm_apply)
- **Notes:** Reviewer re-probe: soundness takes 6 lines with no max/min and no empty-set case split. Apply convexHull_min with the open half-plane {y | ⟪v,y⟫ < ⟪v,b⟫} for each b, then again with {y | ⟪v,x⟫ < ⟪v,y⟫} for hull B. Completeness takes about 8 lines (draft): Hahn–Banach on the compact hull A and the closed hull B, then toDual.symm f as the axis. `constructor <;> aesop` fails on both directions. Edge-normal sufficiency is out of scope (GOAL). Boundary: lean 27's segment-versus-half-plane edge check was removed as a near-duplicate of this problem (lean.md integration changes); its one point, that a segment-versus-polygon test also needs the segment's own normal as an axis (one polygon's face normals are not enough), goes in this card's GOAL as a remark. Traps: isLinearMap_inner does not exist.

#### M415 · Sweep-and-prune finds exactly the overlapping pairs

`sweep_and_prune_exact` · medium · 15-20 min

- **Spec:** Frozen: `structure Box` with `minx maxx miny maxy : ℤ`; `WF b := b.minx ≤ b.maxx ∧ b.miny ≤ b.maxy`; `OverlapY a b := a.miny ≤ b.maxy ∧ b.miny ≤ a.maxy`; `Overlap a b := a.minx ≤ b.maxx ∧ b.minx ≤ a.maxx ∧ OverlapY a b` (closed boxes, so touching counts). The sweep runs on boxes labelled with their index. `scan a [] := []` and `scan a (b :: ps) := if a.1.maxx < b.1.minx then [] else if OverlapY a.1 b.1 then (a.2, b.2) :: scan a ps else scan a ps` (one row: it stops at the first box that starts right of a, and never tests the other x comparison). `sweep [] := []`, `sweep (a :: ps) := scan a ps ++ sweep ps`, and `sap bs := sweep bs.zipIdx : List (ℕ × ℕ)`. The brute-force answer `allPairs bs : Finset (ℕ × ℕ)` filters `range bs.length ×ˢ range bs.length` by i < j and `overlapAt bs i j` (the two boxes exist and overlap). Given with proofs in the spec, list bookkeeping only: `labels_sorted` (if bs is sorted by minx, `bs.zipIdx` is pairwise sorted by minx and strictly increasing in the label), `mem_allPairs` (`(x, y) ∈ allPairs bs ↔ x < y ∧ ∃ a b, (a, x) ∈ bs.zipIdx ∧ (b, y) ∈ bs.zipIdx ∧ Overlap a b`), and `scan_nodup` / `sweep_nodup` (strictly increasing labels give a list of pairs without duplicates). Prove (1) `sap_exact`: if `bs.Pairwise (fun a b => a.minx ≤ b.minx)` and every box is `WF`, then `(sap bs).Nodup ∧ (sap bs).toFinset = allPairs bs`; and (2) `unsorted_misses : ∃ bs, (∀ b ∈ bs, WF b) ∧ (sap bs).toFinset ≠ allPairs bs`. Holes: the two proofs; the learner also states the membership lemmas for `scan` and `sweep`.
- **Constructs:** `List.pairwise_cons`, `List.Pairwise.imp`, induction on a list under a sortedness hypothesis, an early stop justified by sortedness, `split`, `List.mem_toFinset`, `Finset` extensionality, a `decide` witness
- **Notes:** Header tag `mathlib`. `OverlapY` and `Overlap` are `abbrev`s, so that `if` and `decide` find their `Decidable` instances. Coordinates are ℤ, not ℝ as elsewhere in this topic, so that `sap` computes and the witness closes by `decide`; no arithmetic beyond order is used. Shared with Dafny M286 and Verus H153 (which adds a probe-count bound). Lemmas for the learner to state: `(x, y) ∈ scan (a, i) ps ↔ x = i ∧ ∃ b, (b, y) ∈ ps ∧ Overlap a b` for sorted, well-formed ps whose boxes all start at or after a; and `(x, y) ∈ sweep ps ↔ x < y ∧ ∃ a b, (a, x) ∈ ps ∧ (b, y) ∈ ps ∧ Overlap a b` for ps sorted by minx and by label. Probed: with the givens the learner part compiles in about 30 lines, using `grind` only for membership bookkeeping inside an induction. Without the givens the complete version is about 85 lines, far outside the medium band. With the givens in scope, the whole DESIGN §11 list (`simp`, `simp_all`, `grind` and `aesop` also given the definitions and the four lemmas) fails on `sap_exact` and on its set equality alone, and so does `grind [sweep, scan, WF]` after `ext`, `List.mem_toFinset` and `mem_allPairs`. The witness `[⟨0,1,0,1⟩, ⟨5,6,0,1⟩, ⟨0,1,0,1⟩]` closes by `simp [WF]` and `decide`. Trap: in the stopping case every later box also starts right of a, by `List.pairwise_cons` and transitivity; that is the only place where sortedness matters for completeness, while `WF` and sortedness together supply the x comparison that the sweep never tests. Broad phase only: M407 is the narrow phase, and M398 is the 1-D swept test.

#### M416 · Causal handlers keep the simulation clock monotone

`causal_event_loop_monotone` · medium · 15-20 min

- **Spec:** An event is a pair `ℕ × Ev` (absolute time, payload), and the queue is a `List (ℕ × Ev)` with `Sorted q := q.Pairwise fun a b => a.1 ≤ b.1`. Frozen: stable insertion `ins x [] := [x]`, `ins x (y :: q) := if y.1 ≤ x.1 then y :: ins x q else x :: y :: q` (on a sorted queue: behind every entry with time ≤ x.1, so ties are FIFO); `insAll q xs := xs.foldl (fun q x => ins x q) q`; a handler `h : ℕ × Ev → List (ℕ × Ev)` that returns follow-ups with absolute times; `Causal h := ∀ e, ∀ x ∈ h e, e.1 ≤ x.1`; and the event loop `run h fuel q : List ℕ × List (ℕ × Ev)`, which returns the popped times and the remaining queue: `run h 0 q := ([], q)`, `run h (n+1) [] := ([], [])`, and `run h (n+1) (e :: q)` puts `e.1` in front of the times of `run h n (insAll q (h e))`. Given with proofs in the spec: `mem_ins : y ∈ ins x q ↔ y = x ∨ y ∈ q` and `ins_sorted : Sorted q → Sorted (ins x q)`. Prove (1) `clock_monotone : Causal h → Sorted q → ∀ n, (run h n q).1.Pairwise (· ≤ ·) ∧ Sorted (run h n q).2`, and (2) `acausal_breaks`: with `Ev := ℕ`, `∃ q h, Sorted q ∧ ¬ (run h 2 q).1.Pairwise (· ≤ ·)` (by (1), such an h cannot be causal). Holes: the two proofs; the learner also states the lemma for `insAll`.
- **Constructs:** generalizing a statement by a lower bound t, induction on fuel, induction on the inserted list generalizing the queue, `List.pairwise_cons`, `List.mem_cons`, a `decide` witness with a constant handler
- **Notes:** Header tag `mathlib`, as in the rest of this topic (the proof itself uses nothing beyond core). Shared with Dafny M275 and Verus H160. The absolute-time handler is the stated exception to this topic's relative-delay rule: with delays in ℕ an acausal handler could not be written down. The strengthening to find: for every t with `∀ y ∈ q, t ≤ y.1`, all popped times are ≥ t, the popped times are sorted, and the queue is sorted. Probed under `import Mathlib`: the full proof compiles; the learner part is about 33 lines (the `insAll` lemma 9, the fuel induction 21, the witness 3). The whole DESIGN §11 list fails on (1), with `simp`, `simp_all`, `grind` and `aesop` also given the definitions and both given lemmas, and so does `fun_induction run h n q <;> grind`. The witness `q = [(1, 0)]`, `h = fun _ => [(0, 0)]` closes by `decide`. Trap: the bound passed to the induction hypothesis is the popped time e.1, not t; `Causal` bounds the follow-ups by e.1 only. `ins` is H234's insertion with ties FIFO: use the same text in both, so this problem is the warm-up for that hard. Giving `ins_sorted` here also gives half of H234's milestone 1 (the filter half remains there). FIFO order among ties and conservation of events are not claimed (Verus only).

#### H230 · A speculative-contact ball never penetrates, never gains energy, and comes to rest

`speculative_contact_ball_comes_to_rest` · hard · 1-1.5 h

- **Spec:** A ball at height y with velocity v falls under gravity g > 0 with step h > 0. step (y, v) := let v1 := v - g*h; let v2 := max v1 (-(y/h)); (y + h*v2, v2) is semi-implicit Euler plus a speculative ground contact that applies the smallest velocity change keeping y ≥ 0 (restitution 0). E (y, v) := v^2/2 + g*y, run s0 0 = s0 and run s0 (k+1) = step (run s0 k). For 0 ≤ s0.1 prove (a) ∀ k, 0 ≤ (run s0 k).1; (b) ∀ k, E (run s0 (k+1)) ≤ E (run s0 k); (c) ∃ K ≤ ⌈2 * E s0 / (g*h)^2⌉₊ + 2, ∀ k ≥ K, run s0 k = (0, 0).
- **Constructs:** max case analysis, nlinarith with case-split hints, an energy variant for liveness (strong induction or contradiction with E ≥ 0), Nat.ceil bounds, fixed point of the step
- **Milestones:**
  1. one step preserves 0 ≤ y
  2. a flight step (v - g*h ≥ -(y/h)) lowers E by exactly (g*h)^2/2
  3. a contact step (v - g*h < -(y/h)) satisfies E' ≤ E and lands with y' = 0 and v' ≤ 0
  4. from y = 0 and v ≤ 0 one step reaches (0, 0), and (0, 0) is a fixed point
  5. if the first n steps are all flight steps then n ≤ 2 E0/(g h)^2, since E ≥ 0 and each flight step costs (g*h)^2/2
- **Notes:** Solution path: milestones 1-4 are algebra, and milestone 5 is the energy-variant count, so the first contact, or a flight landing exactly at y = 0, happens within ⌈2E0/(gh)^2⌉₊ + 1 steps, and one more step gives (0, 0). The reviewer re-ran `simp only [E, bstep]; grind` on (b): FAILS. The reviewer also checked (b) by hand: in the contact case E' = s^2/2 with s = y/h, and E ≥ s^2/2 both when s ≤ 2gh and when s > 2gh. The draft probe of the contact-energy lemma compiles (nlinarith [sq_nonneg (v + s - g*h)]), and an exact-rational check of 3000 cases found no violation of (c). Boundary: M122 compares integrator energies on an oscillator. Here the content is the contact nonlinearity, non-penetration and a liveness bound.

#### H231 · Projected Gauss–Seidel solves a two-contact LCP

`projected_gauss_seidel_solves_two_contacts` · hard · 1-1.5 h

- **Spec:** Two contacts have Delassus matrix [[a, b], [b, d]] with 0 < a and 0 < a*d - b^2, and offsets q1 q2. With Comp from the single-contact warm-up, LCP2 z := Comp z.1 (a*z.1 + b*z.2 + q1) ∧ Comp z.2 (b*z.1 + d*z.2 + q2) for z : ℝ × ℝ. One PGS sweep is pgs z := let z1 := max 0 (-(q1 + b*z.2)/a); (z1, max 0 (-(q2 + b*z1)/d)). Prove ∃ z, LCP2 z ∧ ∀ z0, Tendsto (fun k => pgs^[k] z0) atTop (𝓝 z): PGS converges from every start to an LCP solution, which by the LCP medium is the unique one.
- **Constructs:** 1-D complementarity as a (scaled) projection, Lipschitz bound of max 0 (abs_max_sub_max_le_abs with max_comm), ContractingWith and the Banach fixed point (ContractingWith.fixedPoint, tendsto_iterate_fixedPoint), Real.toNNReal, iterate shifting, Tendsto.prodMk_nhds, continuity of the first-component map
- **Milestones:**
  1. for 0 < a: Comp z (a*z + w) ↔ z = max 0 (-w/a)
  2. 0 < d (from the hypotheses), and z is a fixed point of pgs ↔ LCP2 z
  3. with P1 y := max 0 (-(q1 + b*y)/a) and G y := max 0 (-(q2 + b*P1 y)/d): pgs z = (P1 z.2, G z.2), |G y - G y'| ≤ (b^2/(a*d)) * |y - y'| and b^2/(a*d) < 1
  4. (pgs^[k] z0).2 = G^[k] z0.2 and (pgs^[k+1] z0).1 = P1 (G^[k] z0.2), so with P1 continuous both components converge
- **Notes:** Solution path: build ContractingWith (Real.toNNReal ρ) G from milestone 3 (this construction was re-probed and compiles), take y* := fixedPoint and z* := (P1 y*, y*), use milestone 2 for LCP2, and combine the limits with Tendsto.prodMk_nhds and a shift of the first component. Corrected milestone 4: the draft's (pgs^[k+1] z0).2 = G^[k] (pgs z0).2 is true, but the cleaner form is (pgs^[k] z0).2 = G^[k] z0.2. The contraction factor uses positive definiteness, not diagonal dominance. `grind` FAILS on the spec (draft). Boundary: H071 (Jacobi, linear, sup norm) and E107 (ContractingWith intro). The new content is the projection nonlinearity and the complementarity fixed point.

#### H232 · An index-reduced pendulum keeps its length, and the rod does no work

`index_reduced_pendulum_keeps_its_length` · hard · 40-60 min

- **Spec:** Functions x y vx vy : ℝ → ℝ, with g : ℝ and 0 < L, satisfy, for all t, HasDerivAt x (vx t) t, HasDerivAt y (vy t) t, HasDerivAt vx (lam t * x t) t and HasDerivAt vy (-g + lam t * y t) t. The constraint-force multiplier comes from index reduction, lam t := (g * y t - (vx t^2 + vy t^2)) / (x t^2 + y t^2), and the trajectory avoids the pivot: ∀ t, x t^2 + y t^2 ≠ 0. Assume consistent initial data x 0^2 + y 0^2 = L^2 and x 0 * vx 0 + y 0 * vy 0 = 0. Prove (a) ∀ t, x t^2 + y t^2 = L^2; (b) ∀ t, x t * vx t + y t * vy t = 0; (c) ∀ t, (vx t^2 + vy t^2)/2 + g * y t = (vx 0^2 + vy 0^2)/2 + g * y 0.
- **Constructs:** HasDerivAt product and sum rules, HasDerivAt.congr_deriv with field_simp, is_const_of_deriv_eq_zero, a two-level argument (C'' = 0 ⇒ C' constant ⇒ C constant)
- **Milestones:**
  1. HasDerivAt (fun t => x t * vx t + y t * vy t) 0 t (the constraint's second derivative vanishes)
  2. ∀ t, x t * vx t + y t * vy t = 0
  3. HasDerivAt (fun t => x t^2 + y t^2) (2 * (x t * vx t + y t * vy t)) t, hence the length is constant
  4. dE/dt = lam t * (x t * vx t + y t * vy t), which is 0 by milestone 2: the constraint force is perpendicular to the velocity
- **Notes:** Solution path: milestone 1 (product rule, congr_deriv, field_simp using hpos t, ring; compiled in the draft), then is_const_of_deriv_eq_zero twice, then the energy derivative. The reviewer checked by hand that C1' = vx^2+vy^2 + lam(x^2+y^2) - g y = 0 and E' = lam·C1. Trap: `convert ... using 1` on HasDerivAt produces instance goals, so use congr_deriv. The hypothesis hpos is a frozen modeling assumption, accepted: it is implied by the conclusion (a) with L > 0, so it does not weaken the content, and dropping it would need an ODE-uniqueness argument (out of scope). Time lowered to 40-60 min, because each milestone is one derivative chain. It shares the 'derivative zero ⇒ constant' step with the Euler hard and H111, but the content (index reduction, a constraint force doing no work) is distinct.

#### H233 · Torque-free rigid body: two conserved quantities and minor-axis stability

`torque_free_rigid_body` · hard · 45-75 min

- **Spec:** The principal moments satisfy 0 < I1 < I2 ≤ I3, and the body angular velocities w1 w2 w3 : ℝ → ℝ satisfy Euler's equations, frozen as structure EulerSol : Prop with ∀ t, HasDerivAt w1 ((I2 - I3)/I1 * w2 t * w3 t) t, HasDerivAt w2 ((I3 - I1)/I2 * w3 t * w1 t) t and HasDerivAt w3 ((I1 - I2)/I3 * w1 t * w2 t) t. Prove (a) 2T := I1*w1^2 + I2*w2^2 + I3*w3^2 is constant in t; (b) |L|^2 := (I1*w1)^2 + (I2*w2)^2 + (I3*w3)^2 is constant; (c) rotation about the minor axis (the axis of the smallest moment) is stable: ∀ t, w2 t^2 + w3 t^2 ≤ (I3*(I3 - I1))/(I2*(I2 - I1)) * (w2 0^2 + w3 0^2).
- **Constructs:** HasDerivAt.pow/const_mul/add chains, congr_deriv with field_simp, is_const_of_deriv_eq_zero, a derived conserved quadratic form (|L|^2 - 2 I1 T), coefficient comparison, div_le_iff₀
- **Milestones:**
  1. HasDerivAt (fun t => I1*w1 t^2 + I2*w2 t^2 + I3*w3 t^2) 0 t
  2. HasDerivAt (fun t => (I1*w1 t)^2 + (I2*w2 t)^2 + (I3*w3 t)^2) 0 t
  3. Q t := I2*(I2 - I1)*w2 t^2 + I3*(I3 - I1)*w3 t^2 equals |L|^2 - I1 * 2T, so it is constant
  4. I2*(I2 - I1) ≤ I3*(I3 - I1), hence I2*(I2-I1)*(w2 t^2 + w3 t^2) ≤ Q t = Q 0 ≤ I3*(I3-I1)*(w2 0^2 + w3 0^2)
- **Notes:** Re-probed: milestone 1 compiles with the `.pow 2 |>.const_mul` chain, `.congr_deriv (by field_simp; ring)` and is_const_of_deriv_eq_zero, and plain `grind` FAILS on (a). Milestones 2 and 3 follow the same pattern (the identity for Q was checked by hand), and milestone 4 is nlinarith plus div_le_iff₀ with I2 - I1 > 0. The intermediate-axis (tennis-racket) instability is out of scope because it needs linearization or exponential growth. physlib has euler_equations only as an informal_lemma, so nothing is duplicated.

#### H234 · Next-event time advance agrees with fixed-tick simulation

`discrete_event_simulation_matches_fixed_ticks` · hard · 1.5-2 h

- **Spec:** Events e : Ev act on states s : S through handle : Ev → S → S × List (ℕ × Ev), which returns follow-ups as (delay, event) with every delay ≥ 1 (hypothesis hdelay). The DES keeps a queue q : List (ℕ × Ev) of absolute times, sorted by List.Pairwise (·.1 ≤ ·.1). ins (t, e) inserts after all entries with time ≤ t (FIFO ties). desStep pops the head (t, e), handles it and inserts each follow-up at t + delay; on an empty queue it is the identity. desN k := (desStep handle)^[k]. The fixed-tick simulator keeps buckets B : ℕ → List Ev: tick t processes the list B t in order (procBucket), appending each follow-up to bucket t + delay, and tickN T runs ticks 0..T-1 starting from bucketsOf q0 t := (q0.filter (·.1 = t)).map Prod.snd. For a sorted q0 prove ∀ T, ∃ k, (desN handle k (s0, q0)).1 = (tickN handle T (s0, bucketsOf q0)).1 ∧ ∀ te ∈ (desN handle k (s0, q0)).2, T ≤ te.1.
- **Constructs:** list insertion invariants (List.Pairwise preserved by ins), filter characterization of insertion (List.filter_append), a simulation relation between a priority queue and a calendar of buckets, induction on the bucket list generalizing state and queue, Function.iterate_add_apply, induction on T
- **Milestones:**
  1. sorted q → ins (t, e) q is sorted, and its filter at time t' is q's filter at t' followed by (t, e) exactly when t' = t
  2. the relation R now (s, q) (s, B) := q sorted ∧ (∀ te ∈ q, now ≤ te.1) ∧ ∀ t' ≥ now, bucketsOf q t' = B t'
  3. if R t holds, then (B t).length DES steps equal procBucket over B t, and afterwards R (t + 1) holds (delays ≥ 1 keep follow-ups out of bucket t)
  4. R 0 holds initially, and induction on T assembles the existential k
- **Notes:** Solution path: list lemmas (~30 min), the per-bucket lemma by induction on the remaining bucket generalizing s, q and B (~40 min), and the assembly (~20 min). This is at the 2 h upper bound. Fallback if the pilot's own solution runs over: freeze distinct event times (no FIFO ties). The draft's definitions elaborate, and a Python random test of 2000 dynamic-scheduling cases agreed in every case. Made the empty-queue behaviour of desStep explicit in the statement, because the existential k may overshoot the last event.

#### H235 · Rollback netcode converges to the authoritative simulation

`rollback_netcode_converges` · hard · 1-1.5 h

- **Spec:** A deterministic game has step : S → A → A → S (state, local input, remote input). The authoritative run is auth s0 0 = s0 and auth s0 (k+1) = step (auth s0 k) (loc k) (rem k). A client state NC has conf (remote inputs are known for frames < conf), base (the snapshot at frame conf), hist : List (A × S) (for each unconfirmed frame, the remote input used and the resulting state) and lastRem (the prediction). cur := the last state of hist, or base if hist = [], and now := conf + hist.length. advance appends (lastRem, step cur (loc now) lastRem). receive a, the true remote input for frame conf, is a no-op when hist = []. Otherwise, if the prediction matched it confirms the head (conf+1, base := the head state, drop the head); else it rolls back to base, re-simulates frame conf with a, and replays the rest predicting a (replay). In both cases lastRem := a. Reach is the inductive closure of init ⟨0, s0, [], a0⟩ under advance and receive (rem c.conf). Prove (a) Reach c → c.hist = [] → c.cur = auth s0 c.conf and (b) Reach c → (∀ j < c.hist.length, (c.hist[j]).1 = rem (c.conf + j)) → c.cur = auth s0 c.now.
- **Constructs:** inductive reachability (rule induction), a chain invariant over a List (A × S), List.getLast?/append lemmas, structure updates, match/if unfolding, a replay lemma by induction
- **Milestones:**
  1. Inv c := c.base = auth s0 c.conf ∧ Chain c.base c.conf c.hist, where Chain says each listed state is step of its predecessor at its frame index (declared outside the spec with a hole, per BUILD_SPEC 3.7)
  2. Inv is preserved by advance (chain append; the last state sits at frame now - 1)
  3. Inv is preserved by receive, in both the matching branch (the dropped head state is auth (conf+1)) and the mispredicted branch (replay builds a chain)
  4. Inv plus correct predictions makes every chained state equal auth at its frame, so (a) and (b) follow
- **Notes:** Solution path: rule induction with Inv, two list lemmas (chain_append, chain_replay), then a corollary. Per BUILD_SPEC 3.7 only the model (NC, cur, now, auth, replay, advance, receive, Reach) and the safety statements are frozen; the SKELETON names Inv's roles, not its formula. Made receive on hist = [] an explicit no-op in the statement, since the draft left it undefined. The draft's definitions elaborate. Modeling caveats on the card: two players, in-order remote delivery, no input-delay frames, no checksum. Lockstep determinism appears only in the snapshot warm-up.

#### H242 · The Abelian sandpile: every stabilization topples the same sites equally often

`abelian_sandpile_least_action` · hard · 45-75 min

- **Spec:** A path of n sites with a sink beyond each end and threshold 2; a configuration is `h : Fin n → ℕ` (grains per site). Frozen: `topple h v := fun u => if u = v then h u - 2 else if u.val + 1 = v.val ∨ v.val + 1 = u.val then h u + 1 else h u` (a grain sent beyond an end is lost to the sink); `run h A := A.foldl topple h` for a log `A : List (Fin n)`; `Legal h [] := True`, `Legal h (v :: A) := 2 ≤ h v ∧ Legal (topple h v) A` (every site held at least 2 grains when it toppled); `Stable h := ∀ v, h v < 2`. Prove (1) `least_action : Legal h A → Legal h B → Stable (run h B) → ∀ v, A.count v ≤ B.count v` (no legal log, finished or not, topples a site more often than a stabilizing one); and (2) `abelian : Legal h A → Stable (run h A) → Legal h B → Stable (run h B) → run h A = run h B ∧ A.Perm B` (same final configuration, and each site topples the same number of times). Holes: the two proofs and the milestones.
- **Constructs:** `funext` with `split_ifs`, induction on a log generalizing the configuration, `List.erase` with `List.erase_cons_head` / `List.erase_cons_tail`, `List.perm_cons_erase`, `List.Perm.cons`, `List.count_cons`, proof by contradiction
- **Milestones:**
  1. `topple_comm`: if 2 ≤ h u and 2 ≤ h v, then `topple (topple h u) v = topple (topple h v) u`
  2. `mem_of_unstable`: if 2 ≤ h v and `Stable (run h B)`, then v ∈ B (a site that never topples never loses grains)
  3. `move_to_front`: if 2 ≤ h v, `Legal h B` and v ∈ B, then `Legal (topple h v) (B.erase v) ∧ run (topple h v) (B.erase v) = run h B`
- **Notes:** Header tag `mathlib`. Grain counts are in ℕ: a stated exception to this topic's rule that physical quantities are in ℝ. Solution path (exchange argument): induct on A, generalizing h and B. The first site v of A is unstable in h, so it occurs in B (milestone 2); move it to the front of B (milestone 3); then both logs continue from `topple h v`. If A is empty, h is already stable, so B is empty too. Probed: the full solution compiles, about 55 lines including milestones, with standard axioms. The whole DESIGN §11 list fails on both theorems, with `simp`, `simp_all`, `grind` and `aesop` also given the definitions (`try?` on (1) takes about 6 minutes to give up); `induction A generalizing h B <;> grind` fails on (2) and times out on (1). Checked on instances: from [1, 3, 1], the orders 1, 0, 2, 1 and 1, 2, 0, 1 both end in [1, 1, 1] (`decide`), and both logs are legal (`simp [Legal]; decide`). Traps: legality is needed, because ℕ subtraction truncates (from [1, 2] the logs 0, 1 and 1, 0 end in different configurations, checked by `decide`), so `topple_comm` needs both hypotheses; in milestone 3 the first site u of B stays legal after v topples first only because u ≠ v can only gain a grain. Shared with Dafny H160 (which goes through a closed form of the replay instead) and Verus 23/abelian_sandpile_least_action (n × n grid, threshold 4). That some legal log does reach a stable configuration is a separate theorem (Dafny M281) and is not claimed here, and neither is grain conservation. It shares the move-an-element idea with M248 (swapping non-conflicting operations), but here two steps commute only when both are legal, and the log to rearrange is not given as a chain of swaps.

**Features checked at the pin:**

| Feature | OK | Evidence |
|---|---|---|
| Library names used by the topic (re-verified) | yes | r1.lean (reviewer): #check succeeded for abs_max_sub_max_le_abs (shape \|max a c - max b c\| ≤ \|a - b\|), ContractingWith.fixedPoint, ContractingWith.tendsto_iterate_fixedPoint, Tendsto.prodMk_nhds, is_const_of_deriv_eq_zero (Differentiable 𝕜 f → (∀ x, deriv f x = 0) → ∀ x y, f x = f y), HasDerivAt.congr_deriv, tendsto_pow_atTop_nhds_zero_of_abs_lt_one, Matrix.vecMulVec_apply, Matrix.dotProduct_mulVec, Function.iterate_add_apply, Nat.div_eq_sub_div, Nat.mod_eq_sub_mod, List.SortedLE, List.foldl_append, List.take_append_drop, real_inner_self_eq_norm_sq, norm_sub_norm_le, Finset.sum_pos', LipschitzWith.of_dist_le_mul, Real.toNNReal_lt_one. |
| List.Sorted (re-verified) | **no** | r2.lean (reviewer): `#check @List.Sorted` gives `Unknown constant List.Sorted`. List.SortedLE exists, but it needs a Preorder on the elements, so sorted-by-time queues use List.Pairwise (fun a b => a.1 ≤ b.1). |
| 1-D restitution law and two-body momentum/KE-loss identity | yes | Draft p1.lean: `simp only [collide]; field_simp; ring` proves the restitution law and momentum. The loss identity KE - KE' = (1-e^2)/2*(m1*m2/(m1+m2))*(v1-v2)^2 holds by `simp only [KE, collide]; field_simp; ring`. `simp [KE, collide]; nlinarith` and `grind [KE, collide]` FAIL on KE' ≤ KE (draft probe, not re-run). |
| Planar rigid-body contact: KE' ≤ KE and conservation about the contact point (re-verified, full proof) | yes | r2.lean/r3.lean (reviewer): with structure Twist (vx vy ω), vn, kinv := 1/m + (rx*ny - ry*nx)^2/I, jimp := -(1+e)*vn/kinv and upd, the tactics `simp only [KE, upd, jimp, vn, kinv]; nlinarith [sq_nonneg t.ω, hn]` FAIL, and so does the same after field_simp. A complete proof compiles. h1 : KE' - KE = j*u + j^2*k/2 by `field_simp; linear_combination (j^2 * I) * hn`. h2 : j*u + j^2*k/2 = -(1-e^2)*u^2/(2k) by `field_simp; ring`. Then nonnegativity and linarith, which needs an explicit `-(A)/B = -(A/B)` rewrite. Part (c), angular momentum about the contact point, closes by `simp only [upd]; field_simp; ring`. |
| Swept collision test iff continuous-time overlap; no tunnelling under h\|v\| ≤ thickness (new entry) | yes | r2.lean/r3.lean/r5.lean (reviewer): `grind` FAILS on the iff (∃ s ∈ [0,h], a ≤ x + s*v ≤ b) ↔ (min x (x+h*v) ≤ b ∧ a ≤ max x (x+h*v)), and `aesop` hits its rule limit on the ← direction. A manual proof compiles. → is le_total on v with nlinarith. ← splits on whether x is in the slab and on the sign of v, takes s := (b-x)/v or (a-x)/v, and uses div_le_iff₀ / div_le_iff_of_neg and div_mul_cancel₀. The no-tunnelling part (h*\|v\| ≤ b - a → Swept → x ∈ slab ∨ x + h*v ∈ slab) FAILS with grind and compiles in about 10 lines (abs_of_nonneg/abs_of_nonpos, by_cases, nlinarith). |
| 1-D contact LCP iff projection (easy, re-verified) | yes | r1.lean (reviewer): `example (a z : ℝ) : Comp z (a + z) ↔ z = max 0 (-a) := by unfold Comp; grind` compiles. |
| Snapshot replay (easy, re-verified) | yes | r1.lean (reviewer): `run step (run step s (xs.take k)) (xs.drop k) = run step s xs := by simp [run, ← List.foldl_append]` compiles. Part (a) closes by `simp [run]` (draft). |
| n-contact LCP uniqueness under positive definiteness | yes | Draft p3.lean: the full proof compiles. It uses by_contra, hM (z - y), `simp only [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_add]`, `Finset.sum_nonneg (fun i _ => mul_nonneg (hz0 i) (hv0 i))` and linarith. `grind [LCP]` FAILS (not re-run). |
| Coulomb friction disk projection (re-verified tier on the stick iff) | yes | r4.lean (reviewer): `unfold post fric; split_ifs <;> simp_all` leaves the goals `v + -(m⁻¹ • m • v) = 0` and `v + -(m⁻¹ • (c / ‖v‖) • v) = 0 ↔ m * ‖v‖ ≤ c` open, so simp_all does not close (b). Draft p5.lean: ‖fric‖ ≤ c by split_ifs, norm_neg, norm_smul, abs_of_pos, field_simp; `grind [post, fric]` FAILS on (b) and (d). |
| EuclideanSpace inner-product API (easy) | yes | Draft: ⟪n, v - ⟪n,v⟫_ℝ • n⟫_ℝ = 0 closes by `rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hn]; ring`. ⟪·,·⟫_ℝ needs `open scoped InnerProductSpace` (used successfully in r4.lean). |
| Baumgarte one-step constraint error (re-verified) | yes | r4.lean (reviewer): for bst n g d β h (x, v) with v2 := v1 - (⟪n,v1⟫_ℝ + β/h*(⟪n,x⟫_ℝ - d)) • n, the goal ⟪n,(bst ..).1⟫_ℝ - d = (1-β)*(⟪n,x⟫_ℝ - d) closes by `simp [bst, inner_add_right, inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq, hn]; field_simp; ring`. That is a 2-line part. The medium's weight is in (b)-(d). Draft p9.lean: the limit via `(tendsto_pow_atTop_nhds_zero_of_abs_lt_one this).mul_const C0`. |
| Constraint drift identity | yes | Draft p5.lean: ‖x + h • proj x u‖^2 = ‖x‖^2 + h^2*‖proj x u‖^2 via ⟪x, proj x u⟫ = 0, then norm_add_sq_real, norm_smul, mul_pow, sq_abs. grind FAILS (not re-run). |
| PBD distance projection | yes | Draft p4.lean: ‖p1' - p2'‖ = L via `match_scalars <;> field_simp <;> ring` and then norm_smul and abs_of_nonneg. Weighted center by `simp only [pbd]; match_scalars <;> ring`. `grind [pbd]` FAILS on the length (not re-run). |
| Parallel axis theorem statement and tier (re-verified) | yes | r4.lean (reviewer): inertia (∑ i, m i • ((r i - c) ⬝ᵥ (r i - c)) • 1 - Matrix.vecMulVec ..) and com ((∑ m)⁻¹ • ∑ m i • r i) elaborate over Matrix (Fin 3) (Fin 3) ℝ, and the theorem statement elaborates. `simp [inertia, com, d]; grind` FAILS. Draft p6.lean: a ~25-line proof compiles (deviation sum zero, ext p q, fin_cases). |
| Fixed-timestep drain loop by well-founded recursion | yes | Draft p5.lean: drain with `termination_by acc` and `decreasing_by omega` compiles. drain_eq (= (acc / h, acc % h)) by Nat.strong_induction_on, Nat.div_eq_sub_div, Nat.mod_eq_sub_mod. `grind [drain]` FAILS. The reviewer re-checked the shapes of Nat.div_eq_sub_div (0 < b → b ≤ a → a / b = (a - b) / b + 1) and Nat.mod_eq_sub_mod. |
| Newton's cradle sweep | yes | Draft p5.lean: collide m m 1 a b = (b, a) by field_simp; ring. sweep m n (Pi.single 0 v) = Pi.single n v by induction and by_cases on the index. `induction n <;> grind [...]` FAILS (not re-run). |
| Speculative-contact ball energy (re-verified tier and math) | yes | r2.lean (reviewer): `simp only [E, bstep]; grind` FAILS on E (step s) ≤ E s for y ≥ 0. Reviewer hand check: a flight step lowers E by exactly (gh)^2/2. A contact step gives E' = s^2/2 with s = y/h, and E ≥ s^2/2 in both sub-cases s ≤ 2gh and s > 2gh (then v < gh - s < 0, so v^2 > (s-gh)^2). The step from (0, v ≤ 0) gives (0, 0), a fixed point. Draft p8.lean: the contact-energy lemma compiles with nlinarith [sq_nonneg (v + s - g*h)]. |
| Banach fixed point on ℝ for PGS (re-verified) | yes | r1.lean (reviewer): `⟨by simpa [Real.toNNReal_lt_one] using h1, LipschitzWith.of_dist_le_mul fun x y => by rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ h0]; exact hf x y⟩ : ContractingWith (Real.toNNReal ρ) f` compiles. tendsto_iterate_fixedPoint has the form Tendsto (fun n => f^[n] x) atTop (𝓝 (fixedPoint f hf)) and needs [CompleteSpace ℝ] (an instance). |
| Euler equations: energy derivative is zero, constancy (re-verified) | yes | r4.lean (reviewer): with `structure EulerSol ... : Prop` (fields d1 d2 d3), `((((hs.d1 t).pow 2).const_mul I1).add (((hs.d2 t).pow 2).const_mul I2)).add (((hs.d3 t).pow 2).const_mul I3) \|>.congr_deriv (by field_simp; ring)` gives HasDerivAt _ 0 t. Then `is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t 0` compiles. Plain `grind` FAILS on the conservation statement. The reviewer checked by hand that \|L\|^2 - 2 I1 T = I2(I2-I1)w2^2 + I3(I3-I1)w3^2. |
| Index-reduced pendulum: d/dt (x vx + y vy) = 0 | yes | Draft p7.lean: with lam := (g*y - (vx^2+vy^2))/(x^2+y^2), `((hx t).mul (hvx t)).add ((hy t).mul (hvy t))` followed by `.congr_deriv` and field_simp (using hpos t) and ring compiles. Reviewer hand check: C1' = vx^2+vy^2 + lam(x^2+y^2) - g y = 0, and E' = lam·C1. |
| Discrete-event vs fixed-tick and rollback model definitions | yes | Draft p8.lean: ins, insAll, desStep, desN, procBucket, tick, tickN, bucketsOf and des_eq_tick elaborate. A Python random test of 2000 cases agreed in every case. The rollback NC structure, cur, now, auth, replay, advance, receive, Reach and the statements elaborate with [DecidableEq A] (not re-run). |
| physlib duplication check (re-verified) | yes | Reviewer grep: physlib/Physlib/ClassicalMechanics/RigidBody/Basic.lean:159 has `theorem inertiaTensorAbout_eq_centerOfMass_add_pointMass` (continuum), and line 314 has `informal_lemma euler_equations`. No physlib .lean file mentions restitution or friction. |

**Open questions for the topic pilot:**

- The discrete-event hard is at the 2 h upper bound. If the pilot's own solution runs over, freeze distinct event times (no FIFO ties), or limit each event to at most one follow-up.
- Baumgarte part (c) reuses the geometric-limit lemma from M118. The reviewer kept it because the topic outline asks for the 0 < β < 2 decay. The pilot may swap it for the overshoot fact (1 < β < 2 → C_k * C_{k+1} ≤ 0) if it reads as a duplicate.
- Three entries in this topic, plus H111 in topic 10, use 'derivative zero ⇒ constant' (pendulum, Euler; a third, the ball, is discrete). The reviewer kept both continuous hards because their content differs (a constraint force doing no work vs free rigid rotation with a stability bound). If topic balance matters more, the pendulum could be reshaped as a discrete n-ball momentum-conservation problem.
- The full DESIGN §11 tier-honesty sweep (simp, simp_all, aesop, grind, norm_num, decide, omega, linarith, nlinarith, positivity, fun_prop, exact?, try?) must still run on the final stubs. This review re-ran grind/nlinarith/simp_all/aesop on the planar contact, swept collision, friction (b), parallel axis, ball energy and Euler specs (all FAIL), but did not run exact?/try? on every entry.

<details><summary>Reviewer's changes to the draft</summary>

- Added medium swept_collision_test_prevents_tunnelling: continuous collision detection over one step (an exact swept test), no tunnelling when h|v| ≤ wall thickness, and a tunnelling counterexample otherwise. This is core simulation content the draft lacked. Probed: grind FAILS on (a) and (b), aesop hits its limit, and manual proofs of (a) and (b) compile (r3.lean, r5.lean).
- Contact on a spinning body: re-verified (b) with a complete compiled proof. The KE-difference identity needs `linear_combination (j^2 * I) * hn` after field_simp. nlinarith FAILS before and after field_simp. Recorded that (c) closes by field_simp; ring, so it is a short part.
- Coulomb friction: cut from four parts to three to fit the 20-min budget. Dropped the old (c) (sliding impulse = -(c/‖post‖) • post), which the card now mentions, and kept admissibility, stick iff, and maximal dissipation with the g = 0 energy corollary. The draft's open question about this was self-contradictory and is resolved. Re-probed that simp_all does not close the stick iff.
- Gauss least constraint: fixed the garbled solution path for (c). The orthogonality ∑ m_i δ_i w_i = 0 for admissible w gives (b) with w := u - vproj and (c) with w := vproj.
- PGS hard: corrected milestone 3 and 4 shapes to pgs z = (P1 z.2, G z.2) and (pgs^[k] z0).2 = G^[k] z0.2, and made 0 < d part of milestone 2. Re-probed the ContractingWith (Real.toNNReal ρ) construction and the tendsto_iterate_fixedPoint signature.
- Index-reduced pendulum: lowered the time from 45-75 to 40-60 min (each milestone is one derivative chain). Accepted the hpos hypothesis with a stated reason, since it is implied by (a) when L > 0. The open question is resolved.
- Parallel axis: raised the time to 20 min because the matrix-entry bookkeeping is new. Re-probed that the statement elaborates and that simp+grind FAIL. Confirmed by grep that physlib's theorem is the continuum version (Basic.lean:159), so this is not a duplicate. The open question is resolved.
- Discrete-event hard: made desStep on an empty queue the identity in the statement, because the existential k may overshoot the last event.
- Rollback hard: made receive on hist = [] an explicit no-op, since the draft left that case undefined.
- Renamed the easy removing_the_normal_velocity to tangential_part_of_a_contact_velocity so it reads as contact content. Kept 4 easies: targets are not caps, and the inner-product API is needed by three mediums. The open question is resolved.
- Speculative-contact ball: re-ran grind on (b) (FAILS) and checked the contact-energy inequality and the rest bound by hand. Reworded milestone 5 as the flight-step counting lemma.
- Re-verified features: List.Sorted is still an unknown constant. The 1-D LCP easy closes by grind and the replay easy by simp [run, ← List.foldl_append]. The Euler energy-derivative chain compiles. The Baumgarte one-step identity compiles (a 2-line part). The physlib rigid-body coverage was confirmed by grep.
- Removed the resolved open questions: the 4-easy count, the friction parts, hpos, physlib parallel axis, and Monte Carlo (stays dropped because topic 06 has M091, M092 and H050). Kept the DES time, Baumgarte vs M118, the derivative-zero pattern, and the full tier sweep.

</details>
