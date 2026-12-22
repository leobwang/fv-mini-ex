# Lean 20 · Control and real-time

Catalog section for `lean/medium|hard/20_control_and_real_time/` (warm-ups in `lean/easy/`). Part of `plan/BUILD_SPEC.md`; index and change log in [`../lean.md`](../lean.md). Source: catalog run, reviewed.

## Topic conventions

**Topic conventions** (fixed by the pilot: E161–E165, M302)

- **Layout.** Each problem has four files: `problem.lean`, `solution.lean`, `guide.lean`, `cheatsheet.md`. The only import is `import Mathlib`. Add `open Matrix` when `*ᵥ`/`⬝ᵥ` appear (E162, E163, M302), and `Filter Topology` only for limits. Namespaces are `M###`/`H###`, and `M###Guide` for the guide. The solution differs from the problem only in the proofs and `-- WHY:` comments below `-- END SPEC`.
- **Frozen spec.** Definitions go in one `-- BEGIN SPEC`/`-- END SPEC` region with short docstrings. Each theorem statement has its own region ending in `:=`, with `sorry` below `END SPEC` and the SKELETON comment above the region.
- **Naming.** Functions are camelCase or a single letter. Matrices and Lyapunov functions are capitals (`A`, `P`, `V`). Theorems are snake_case and say what happens (`energy_can_grow`, `V_halves`, `traj_add`). Only `A` in M302 is `noncomputable def`, because of the real division `1/2`; `sat`, `traj`, `V` and integer matrices over ℝ are plain `def`.
- **Shared definitions.** Copy the first three verbatim from the easy SPEC regions, same names and argument order:
  - `def sat (lo hi u : ℝ) : ℝ := max lo (min hi u)` (E161). `lo ≤ hi` is a theorem hypothesis, never part of `sat`.
  - `def traj {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x0 : Fin n → ℝ) : ℕ → Fin n → ℝ`, with `| 0 => x0` and `| k + 1 => A *ᵥ traj A x0 k` (E163). For 2x2 plants use it at `n = 2`; do not write a second version.
  - `def service {ι : Type} [DecidableEq ι] (sched : ℕ → Option ι) (i : ι) (t : ℕ) : ℕ := ((Finset.range t).filter (fun s => sched s = some i)).card` (E165).
  - `utilization {n : ℕ} (C T : Fin n → ℕ) : ℚ := ∑ i, (C i : ℚ) / T i` (E164). Cast before dividing. If a statement writes the sum inline, keep this form.
  - `V (x : Fin 2 → ℝ) : ℝ := x ⬝ᵥ (P *ᵥ x)`, with `P` a named matrix (E162, M302). Plain energy is `x ⬝ᵥ x`.
- **Time and state.** Time is `k : ℕ` for plants, and slot `s`/`t : ℕ` for schedules, where slot `s` is `[s, s+1)`. A run is a structural recursion with cases `0` and `k + 1`. Service in `[0, t)` counts `s < t`; slot `t` is outside.
- **Environment.** There is no channel, crash or leakage model here. The environment is a trace: `sched : ℕ → Option ι` (`none` = idle), an error signal `ℕ → ℝ`, or kicks `ℕ → Bool`. Quantify it universally unless the problem fixes one. The pilot has no trace-driven run or policy predicate, so take those from the Modeling rules (`IsEDF`, `IsFP`, `rem`).
- **GOAL text.** Say what the plant, actuator or processor does, define each domain word at first use, then list the claims in words. State unchecked model assumptions there or on the card (`0 < T i`, `lo ≤ hi`, critical instant).
- **SKELETON.** Header `SKELETON · theorem_name`, then numbered steps in words, with entry numbers right-aligned (`R2 → R3 → R4`). After a hard step, print the checkpoint state as Lean shows it. Name helper facts with their statements (`hV : V x = …`, `h1 : x 1 ≠ 0`). Mark conditional steps "Only if …". Do not print the witness, gain, square, measure or horizon the learner must find; say how to look for it on paper.
- **`simp` lists.** Name exactly the definitions needed in each theorem. "The three definitions" in one M302 skeleton gives harmless "This simp argument is unused" warnings when the list is reused elsewhere. If a list is offered for reuse, mention that warning on the card.
- **Hints.** H1 is the idea, H2 the route by entry number, H3 near-code. The exact answer appears in H3 only.
- **Guide.** Part R has one `example` per tactic or lemma, with typed placeholders and `h` to finish. Part W has worked combinations on other objects.
- **Placeholder letters.** The pilot is not uniform: the rest of the goal is `P (…)` in E161, E163–E165, `C (…)` in E162, `G (…)` in M302. From now on use `G (…)` whenever the exercise has a matrix `P`, and avoid any letter the exercise uses. In scheduling problems that rules out `C` and `T`, so do not copy M302's `T : Prop`.
- **Placeholder objects** (never the exercise's own): `capped cap x` (a price limit) for `sat`; `tank u v k` (a water level) for recursion on time; matrices `K`, `N`, `D`, `B` for `A`, `P`; `score w x` for utilization; `threesBelow n`, `duty`, `daysOff` for service counts.
- **Card.** Order: Assumed/New here, How to read an entry, Reading the goals, one Part per theorem, Traps, Cheatsheet table. Every `⊢` cell must be a state reached in `guide.lean` (`tools/guide_sync.py` checks).
- **Matrices to numbers.** Use one call: `simp [defs, Matrix.mulVec, dotProduct, Fin.sum_univ_two]`, then `ring` for equations. With only the definitions, `simp` stops at `vecHead x`/`vecHead (vecTail x)`, which `ring` cannot match; `simp [Matrix.vecHead, Matrix.vecTail]` repairs it. `simp only [Matrix.mulVec]` needs an index, so `dotProduct` goes first.
- **Quadratic inequalities.** Bare `nlinarith` fails on `V_halves`; it needs the right square, or a multiple of it. After `simp` the goal has `2⁻¹` and unexpanded products, so tell the learner to find the square on paper from the definitions, as right side minus left side.
- **Concrete witnesses.** After `simp`, the goal may be closed, a true numeric inequality (`norm_num` closes it) or a false one (`norm_num` stops at `False`: change the witness). If `simp` already closed it, a reflexive `norm_num` gives "No goals"; M302's Traps omit this, so later cards should name it.
- **`x ≠ 0` for vectors.** `positivity` uses `x 0 ≠ 0`, not `x ≠ 0`, and only for `a ^ 2`, not `a * a`. Route: rewrite with `^ 2`, `by_cases h0 : x 0 = 0`, then `intro h1; apply hx; ext i; fin_cases i`. Indices then print as `(fun i => i) ⟨0, ⋯⟩`; `exact h0` still works.
- **Trajectories.** `rw [traj]` unfolds one application and needs a literal `0` or `… + 1`. Fix the time first with `Nat.add_zero` or `← Nat.add_assoc`. Use `pow_succ'` (new factor on the left) before matching `mulVec_mulVec`; `pow_succ` leaves `A ^ k * A`, and `rw` gets stuck.
- **Saturation.** `unfold sat` before any `min`/`max` rewrite, and remove the inner `min` first. `simp [sat]` alone finishes neither E161 theorem; the catalog probe says `simp [sat]; grind` closes both. It does not close H180's saturated-regime step.
- **Schedules and utilization.** `decide` closes fixed service counts, conjunctions included. It fails with a free `t`; `rfl` fails on `∧`, and `simp [service, …]` leaves the filters uncounted. Show `#eval (List.range 12).map sched` for looking first. `native_decide` is forbidden. For ℚ sums over `Fin 3`: `Fin.sum_univ_three`, `simp only [Matrix.cons_val]` (a simproc, not for `rw`), `norm_num`. `norm_num` without the `cons_val` step misses index 2, and `rfl`/`decide` fail on ℚ.
- **One-shot automation.** `induction k <;> simp_all [traj, …]` closes both E163 theorems, which is accepted for easy and stated in its Traps. For each medium/hard theorem, run the tier check on the final stub, not only the catalog's probe.
- **Learner result.** M302 passed on the first `./check` with no hints and nothing misleading (4 verifier runs in all; time estimated at 10–15 min). Keep its granularity: one Part per theorem, and a worked combination for each step that needs an idea.


**Scope:** Topic 20 covers verification of discrete-time feedback control and uniprocessor real-time scheduling. The control half covers state-space trajectories, quadratic Lyapunov certificates, deadbeat gains, observability, steady-state offset and integral action, saturation and anti-windup recovery, Schur stability through the Jury test, and hysteresis. The scheduling half covers utilization, EDF through the processor-demand condition, the U ≤ 1 necessity, fixed-priority response-time analysis (the iteration and its soundness), the rate-monotonic Liu-Layland bound for n = 2, round robin and watchdog timers. Everything is a spec-level state machine over integer time steps. Safety is an invariant (∀ k) and liveness is "∃ k" over an explicitly defined run. Boundaries: topic 07 owns iteration convergence and stability regions as numerics, so the geometric stability region |1+hλ| < 1 is M118/M123 and is not repeated here. Topic 02 owns generic greedy and exchange arguments (H017), and topic 03/05 own abstract Kleene and Knaster-Tarski fixed points (H025, H039). Here fixed points appear only as response-time analysis. Multiprocessor scheduling, continuous time and stochastic control are out of scope.

**Libraries and features:** Mathlib only: `import Mathlib`, `open Matrix Filter Topology`, no physlib. The topic uses these API groups.
- Matrices: `Matrix (Fin 2) (Fin 2) ℝ`/`ℂ`, `!![..]`/`![..]`, `*ᵥ` (`Matrix.mulVec`), `⬝ᵥ` (`dotProduct`), `Matrix.mulVec_mulVec`, `pow_succ'`, `Matrix.det_fin_two_of`, `ᵀ`, `Matrix.transpose_mul`, `Matrix.dotProduct_mulVec`, `Matrix.vecMul_transpose`, `Matrix.mulVec_smul`, `Matrix.IsSymm.ext_iff`, `Fin.sum_univ_two`/`Fin.sum_univ_three`, `fin_cases`.
- Limits: `Tendsto … atTop (𝓝 _)`, `tendsto_pow_atTop_nhds_zero_iff`, `tendsto_pow_atTop_nhds_zero_of_lt_one`, `tendsto_nhds_unique`, `tendsto_pi_nhds`, `squeeze_zero`, `Filter.Tendsto.sqrt`, `Real.sqrt_sq_eq_abs`, `tendsto_zero_iff_abs_tendsto_zero`, `Filter.tendsto_add_atTop_iff_nat`, `exists_nat_gt`, `Nat.ceil_le`/`Nat.le_ceil`.
- Order: `max`/`min` lemmas, `Set.mem_Icc`, `abs_le`, `abs_lt`.
- Counting: `Finset.range`/`Ico`/`filter`/`card`, `Finset.range_add_one`, `Finset.sum_range_succ`, `Finset.Ico_union_Ico_eq_Ico`, `Finset.card_union_of_disjoint`, `Finset.card_biUnion`, `Nat.card_Ico`, `Finset.card_eq_sum_card_fiberwise`, `Finset.sum_card_fiberwise_eq_card_filter`, `Finset.card_le_card`, `Finset.sum_le_sum`, `Finset.add_sum_erase`, `Finset.dvd_prod_of_mem`, `Nat.cast_div`, `Nat.cast_sum`, `Nat.succ_div`, `Nat.add_div_right`, `Nat.div_le_div_right`, `Nat.add_mod`, `Monotone`.
- Reals and complex numbers: `Real.sq_sqrt`, `div_le_iff₀`, `Complex.normSq_apply`, `Complex.sq_norm`.
- Tactics: `nlinarith` with square hints, `linear_combination`, `decide` on small finite schedules (never `native_decide`), `omega`, `split_ifs`.

**Modeling rules** (every problem in this topic states these):

- Time is discrete. A step, slot or cycle index t : ℕ stands for the interval [t, t+1). There are no floats and no continuous time. Plant and controller values are in ℝ (or ℂ for eigenvalues). Counters, work, periods and the thermostat temperature are in ℕ or ℤ.
- Linear plants are x_{k+1} = A x_k (+ B u_k), with A : Matrix (Fin n) (Fin n) ℝ and vectors Fin n → ℝ. The trajectory is defined by structural recursion on k inside the spec. Fixed small instances come first (n = 2, the double integrator A = !![1,1;0,1], B = ![0,1]). General n appears only where a problem says so.
- The squared size of a state is x ⬝ᵥ x, and a quadratic Lyapunov function is V x = x ⬝ᵥ (P *ᵥ x). Positivity of a symmetric 2x2 matrix is stated by its Sylvester entries (Pᵀ = P, 0 < P 0 0, 0 < P.det), not by Matrix.PosDef. Convergence is Tendsto (fun k => state k) atTop (𝓝 0) in the product topology on Fin n → ℝ.
- Saturation is sat lo hi u := max lo (min hi u), used with lo ≤ hi. It is the only actuator nonlinearity. Measurements are exact (no noise, no quantization). A disturbance is a constant w : ℝ added to the plant update, unless a problem says otherwise.
- Environments are traces. An exogenous input (an error signal, watchdog kicks) is an arbitrary function ℕ → ℝ or ℕ → Bool, quantified universally, unless the problem fixes a concrete trace such as eN N k := if k < N then 1 else -1. Safety is ∀ k, Inv (run k). Liveness is ∃ k, Goal (run k) over the explicitly defined run. No temporal-logic library is used.
- Uniprocessor model: one processor and unit slots, with preemption only at slot boundaries and zero-cost context switches. A schedule is sched : ℕ → Option ι, where none means idle. The service of i in [0, t) is ((Finset.range t).filter (fun s => sched s = some i)).card.
- Periodic tasks are (C i, T i : ℕ) with 0 < T i, implicit deadlines and synchronous release at 0. Job p of task i is released at p * T i and due at (p+1) * T i. Utilization is ∑ i, (C i : ℚ) / T i over ℚ, or over ℝ when √2 appears.
- Job model for general EDF: a finite job type J with [Fintype J] [DecidableEq J], and release r, absolute deadline d and work c : J → ℕ. Remaining work is rem 0 j = c j and rem (t+1) j = rem t j - (if sched t = some j then 1 else 0). Job j is pending at t iff r j ≤ t ∧ 0 < rem t j. Job j meets its deadline iff rem (d j) j = 0.
- When tie-breaking does not matter, a policy is a predicate on schedules. IsEDF says every chosen job is pending and has a minimal deadline among pending jobs, and the processor idles only when nothing is pending. IsFP is fixed priority, where a lower index means higher priority and a periodic task i is pending at s iff service i s < (s / T i + 1) * C i. Every theorem covers all schedules obeying the policy. Deterministic schedulers with a frozen tie-break appear only in the decide-based problem.
- Periodic state-machine semantics, used only by the concrete EDF problem: at a release (t+1) % T i = 0, leftover work of task i counts as a miss, and the state resets to C i (the late job is dropped).
- Rate-monotonic with two tasks (0 < T1 ≤ T2, synchronous release): task 1 owns slot s iff s % T1 < C1. Task 2 meets its first deadline iff C2 ≤ #{s < T2 | ¬ s % T1 < C1}. That the first job is the worst case (the critical-instant theorem) is a frozen modeling assumption. It is stated on the card and not proved. RTA soundness likewise covers only the first job under synchronous release.

| ID | Title | Tier | Time | Was |
|---|---|---|---|---|
| E161 | Saturation keeps a command in range | easy | 2-3 min |  |
| E162 | A quadratic Lyapunov candidate | easy | 2-3 min |  |
| E163 | Trajectory of a linear state-space system | easy | 3 min |  |
| E164 | Utilization of a periodic task set | easy | 2 min |  |
| E165 | Service received under a schedule | easy | 1-2 min |  |
| M302 | A non-normal system needs a weighted Lyapunov function | medium | 10-15 min |  |
| M303 | Deadbeat control of the double integrator | medium | 15-20 min |  |
| M304 | Position measurements are enough; velocity measurements are not | medium | 10-15 min |  |
| M305 | Proportional control leaves an offset; integral action removes it | medium | 15-20 min |  |
| M306 | Anti-windup: clamped integrators recover, naive ones wind up | medium | 15-20 min |  |
| M307 | A hysteresis thermostat: safety band and eventual entry | medium | 15-20 min |  |
| M308 | A watchdog timer fires exactly after W missed kicks | medium | 15-20 min |  |
| M309 | Round robin: waiting is bounded by (n-1)·q | medium | 15-20 min |  |
| M310 | EDF on a full-utilization task set, forever, via the hyperperiod | medium | 15-20 min |  |
| M311 | Periodic tasks with U ≤ 1 pass the processor-demand test | medium | 15-20 min |  |
| M312 | Response-time analysis: the iteration terminates at the least fixed point | medium | 15-20 min |  |
| H178 | Discrete Lyapunov theorem for 2x2 systems | hard | 1-1.5 h |  |
| H179 | Jury test for second-order loops | hard | 45-75 min |  |
| H180 | A saturated controller globally stabilizes the integrator | hard | 45-75 min |  |
| H181 | No schedule beats utilization 1 | hard | 45-75 min |  |
| H182 | EDF meets every deadline under the processor-demand condition | hard | 1.5-2 h |  |
| H183 | Response-time analysis is sound for fixed-priority scheduling | hard | 1-1.5 h |  |
| H184 | The Liu-Layland bound for two tasks under rate-monotonic | hard | 1.5-2 h |  |

#### E161 · Saturation keeps a command in range

`saturation_stays_in_range` · easy · 2-3 min

- **Spec:** The spec defines sat (lo hi u : ℝ) : ℝ := max lo (min hi u). Prove (a) lo ≤ hi → sat lo hi u ∈ Set.Icc lo hi and (b) u ∈ Set.Icc lo hi → sat lo hi u = u. Together they say saturation lands in the actuator range and is the identity inside it.
- **Constructs:** Set.mem_Icc, le_max_left, max_le, min_le_left, max_eq_right/min_eq_right, anonymous constructor
- **Notes:** `simp [sat]; grind` closes it, which was probed and is acceptable for easy. It introduces `sat`, which the anti-windup medium and the saturated-integrator hard reuse.

#### E162 · A quadratic Lyapunov candidate

`quadratic_lyapunov_candidate` · easy · 2-3 min

- **Spec:** Let P = !![2, 1; 1, 3] : Matrix (Fin 2) (Fin 2) ℝ and V x := x ⬝ᵥ (P *ᵥ x). Prove ∀ x, V x = 2 * x 0 ^ 2 + 2 * x 0 * x 1 + 3 * x 1 ^ 2.
- **Constructs:** Matrix.mulVec, dotProduct, Fin.sum_univ_two, simp unfolding, ring
- **Notes:** It introduces x ⬝ᵥ (P *ᵥ x) for xᵀPx, used in the non-normal medium and the Lyapunov hard. E074 teaches *ᵥ but not ⬝ᵥ, so this does not duplicate it. The pattern simp [dotProduct, mulVec, Fin.sum_univ_two]; ring was probed.

#### E163 · Trajectory of a linear state-space system

`state_space_trajectory` · easy · 3 min

- **Spec:** For A : Matrix (Fin n) (Fin n) ℝ and x0 : Fin n → ℝ, the spec defines traj A x0 : ℕ → Fin n → ℝ with traj 0 = x0 and traj (k+1) = A *ᵥ traj k. Prove the closed form traj A x0 k = (A ^ k) *ᵥ x0 and time invariance traj A x0 (j + k) = traj A (traj A x0 j) k.
- **Constructs:** structural recursion on time, induction, Matrix.mulVec_mulVec, pow_succ'
- **Notes:** This was moved from medium. The probe showed `induction k <;> simp_all [traj, pow_succ', mulVec_mulVec]` closes the closed form and `induction k <;> simp_all [traj]` closes time invariance. The card must still teach the pow_succ' versus pow_succ trap, because the factor order decides whether mulVec_mulVec applies. traj is reused by the observability medium and the Lyapunov hard.

#### E164 · Utilization of a periodic task set

`utilization_of_a_task_set` · easy · 2 min

- **Spec:** Define utilization {n} (C T : Fin n → ℕ) : ℚ := ∑ i, (C i : ℚ) / T i, where C i is the work and T i the period of task i. With C = ![1, 2, 1] and T = ![4, 6, 12], prove utilization C T = 2 / 3.
- **Constructs:** Fin.sum_univ_three, Nat cast to ℚ, Matrix.cons_val, norm_num
- **Notes:** It introduces the periodic task model and ℚ-valued utilization, which the necessity hard, the demand medium and Liu-Layland use. The card says ↑ casts each ℕ to ℚ.

#### E165 · Service received under a schedule

`service_received_by_a_task` · easy · 1-2 min

- **Spec:** A schedule is sched : ℕ → Option (Fin 3), where none means idle. The spec defines service sched i t := ((Finset.range t).filter (fun s => sched s = some i)).card. For sched s := if s % 4 = 0 then some 0 else if s % 2 = 1 then some 1 else none, prove service sched 0 12 = 3 ∧ service sched 1 12 = 6 ∧ service sched 2 12 = 0.
- **Constructs:** Option-valued schedules, Finset.filter, Finset.card, decide
- **Notes:** It introduces the schedule type and the service count used by RR, the demand medium, RTA soundness, the necessity hard and Liu-Layland. `decide` closes it. native_decide is forbidden.

#### M302 · A non-normal system needs a weighted Lyapunov function

`nonnormal_system_needs_a_weighted_lyapunov_function` · medium · 10-15 min

- **Spec:** Let A = !![1/2, 1; 0, 1/2] (both eigenvalues 1/2), P = !![1, 0; 0, 8] and V x := x ⬝ᵥ (P *ᵥ x). Prove three facts. (a) Euclidean energy is not a Lyapunov function: ∃ x, x ⬝ᵥ x < (A *ᵥ x) ⬝ᵥ (A *ᵥ x). (b) ∀ x, V (A *ᵥ x) ≤ (1/2) * V x. (c) ∀ x, x ≠ 0 → 0 < V x.
- **Constructs:** witness vectors ![..], mulVec/dotProduct unfolding, nlinarith with a square hint, funext/fin_cases for x ≠ 0, noncomputable def
- **Notes:** Probed: in (b), bare nlinarith fails after unfolding, and nlinarith [sq_nonneg (x 0 / 2 - x 1)] succeeds. That hint is the lesson: V(Ax) - V x / 2 = (x0/2 - x1)^2. (a) uses witness ![0,1] and closes by simp. (c) needs x ≠ 0 → x 0 ≠ 0 ∨ x 1 ≠ 0. A must be a `noncomputable def`. The point is that eigenvalues inside the unit disk do not make ‖x‖ decrease step by step.

#### M303 · Deadbeat control of the double integrator

`deadbeat_control_of_the_double_integrator` · medium · 15-20 min

- **Spec:** Let A = !![1, 1; 0, 1], B = ![0, 1] and cl K x := A *ᵥ x - (K ⬝ᵥ x) • B (state feedback u = -K x). The learner writes K : Fin 2 → ℝ as a def hole. Prove (a) ∀ x, cl K (cl K x) = 0. Prove (b) uniqueness: ∀ K', (∀ x, cl K' (cl K' x) = 0) → K' = K. Prove (c) no gain is deadbeat in one step: ∀ K', ∃ x, cl K' x ≠ 0.
- **Constructs:** def hole pinned by theorems, ext + fin_cases, evaluation at basis vectors ![1,0]/![0,1], linarith on entries, smul on vectors
- **Notes:** The unique answer is K = ![1, 2], which makes A - BK nilpotent. (a) was re-probed with fin_cases + simp + ring. (b) rules out guessing: entries (0,0) and (0,1) of (A-BK')^2 are 1 - K'0 and 2 - K'1, read off at e0. (c) uses x = ![0,1], whose first coordinate stays 1. The Jury hard later shows this gain places both eigenvalues at 0.

#### M304 · Position measurements are enough; velocity measurements are not

`observability_of_the_double_integrator` · medium · 10-15 min

- **Spec:** Take the double integrator A = !![1, 1; 0, 1] and traj from the trajectory warm-up, fixed to Fin 2. The learner writes recon : ℝ → ℝ → (Fin 2 → ℝ) as a def hole and proves ∀ x, recon (x 0) ((A *ᵥ x) 0) = x, so two position readings determine the state. Then prove the velocity sensor is unobservable: ∃ x x', x ≠ x' ∧ ∀ k, traj A x k 1 = traj A x' k 1.
- **Constructs:** def hole, ext/fin_cases, induction over an output trace, inequality of functions via congrFun
- **Notes:** The spec pins recon to y0 y1 ↦ ![y0, y1 - y0], because (x0, x0 + x1) ranges over all pairs. The unobservability witnesses are ![0,0] and ![1,0]. ∀ k needs an induction showing that coordinate 1 of traj is constant. The trap is proving x ≠ x' for function literals; use congrFun at 0.

#### M305 · Proportional control leaves an offset; integral action removes it

`proportional_control_offset_and_integral_action` · medium · 15-20 min

- **Spec:** Plant x_{k+1} = x_k + u_k + w, with a constant disturbance w : ℝ, under P control u_k = Kp * (r - x_k), defined by recursion as x Kp r w x0 : ℕ → ℝ. For 0 < Kp < 2, prove (a) Tendsto (x Kp r w x0) atTop (𝓝 (r + w / Kp)) and (b) w ≠ 0 → ¬ Tendsto (x Kp r w x0) atTop (𝓝 r). Under PI control the state is (x, z) and piStep (x, z) := (x + (Kp * (r - x) + z) + w, z + Ki * (r - x)). Prove (c) Ki ≠ 0 → piStep s = s → s.1 = r ∧ s.2 = -w: every equilibrium tracks r exactly.
- **Constructs:** affine recursion and its equilibrium x* = r + w/Kp, closed form x_k - x* = (1-Kp)^k (x0 - x*), tendsto_pow_atTop_nhds_zero_iff/abs_lt, Tendsto.const_add/mul_const, tendsto_nhds_unique, Prod.ext_iff
- **Notes:** This was reshaped from the draft 'gain range' iff, which repeats M118: Euler's stability region is the same (1+hλ)^k → 0 iff argument. The new lesson is the steady-state offset, w/Kp, and the internal-model reason integral action removes it. (b) is tendsto_nhds_unique plus w/Kp ≠ 0. (c) closes by simp + grind (probed). It is a cheap part kept for its domain point, while (a) and (b) carry the tier. Run the tier check on (a).

#### M306 · Anti-windup: clamped integrators recover, naive ones wind up

`anti_windup_recovers_from_saturation` · medium · 15-20 min

- **Spec:** Safety part: for any error trace e : ℕ → ℝ, with 0 ≤ M and umin ≤ umax, the clamped integrator I (k+1) = sat (-M) M (I k + ki * e k), I 0 = 0, with output u k = sat umin umax (kp * e k + I k), satisfies ∀ k, |I k| ≤ M ∧ u k ∈ Set.Icc umin umax. Recovery part: fix kp = 0, limits ±1 and ki > 0, and the trace eN N k := if k < N then 1 else -1, so the error flips sign at N. Prove (a) the clamped loop leaves saturation one step after the flip: ∀ N, sat (-1) 1 (Icl ki (eN N) (N + 1)) < 1. Prove (b) the naive integrator J (k+1) = J k + ki * e k stays saturated arbitrarily long after the flip: ∀ R, ∃ N, sat (-1) 1 (J ki (eN N) (N + R)) = 1.
- **Constructs:** invariant over an arbitrary input trace, sat lemmas from the warm-up, closed form J (N + j) = (N - j) * ki by induction, exists_nat_gt, case split on k < N
- **Notes:** The draft's 'output stays bounded plus J unbounded' was one line from sat_mem plus a closed form, so it was reshaped. The real anti-windup property is the recovery delay: bounded for the clamped integrator, unbounded for the naive one. Probed: simp/grind do not close (a). (a): I N ≤ 1 so I N - ki < 1. (b): choose N > R + 1/ki. This is the brief's 'saturated PID output stays within bounds' (the safety part). No derivative term is used.

#### M307 · A hysteresis thermostat: safety band and eventual entry

`hysteresis_thermostat` · medium · 15-20 min

- **Spec:** The state is (on : Bool, T : ℤ), with integers lo ≤ hi, 0 < h (heating per step) and 0 < c (cooling per step). The step sets on' := if on then T < hi else T ≤ lo, then T' := if on' then T + h else T - c, and run s0 k iterates it. Prove safety: lo - c ≤ s0.2 ≤ hi + h → ∀ k, (run s0 k).2 ∈ Set.Icc (lo - c) (hi + h). Prove liveness: ∀ s0, ∃ k, (run s0 k).2 ∈ Set.Icc (lo - c) (hi + h).
- **Constructs:** hybrid state machine (discrete mode plus integer plant), decide in the step, split_ifs, omega, liveness by induction on a ℕ measure (Int.toNat of the distance to the band), generalizing s0
- **Notes:** The one-step invariant was probed by the draft. grind and aesop fail on liveness (re-probed). From below the band, the heater is or turns on and T rises by h, and the first state ≥ lo - c is ≤ lo - c + h - 1 ≤ hi + h. From above, the heater is or turns off and T falls by c, landing ≥ hi + h - c + 1 > lo - c. The learner picks the measure and generalizes s0.

#### M308 · A watchdog timer fires exactly after W missed kicks

`watchdog_timer` · medium · 15-20 min

- **Spec:** Kicks are an arbitrary trace kick : ℕ → Bool. The counter is cnt 0 = 0, cnt (t+1) = if kick t then 0 else cnt t + 1, and alarm t := W ≤ cnt t for W ≥ 1. Prove the window characterization alarm t ↔ (W ≤ t ∧ ∀ s, t - W ≤ s → s < t → kick s = false).
- **Constructs:** counter implementation versus window specification, induction on t, ℕ subtraction, omega, case split on kick t
- **Notes:** grind [cnt] fails (probed). The ℕ-subtraction trap is why W ≤ t appears in the spec. The useful helpers are cnt t ≤ t; no kick in [t - cnt t, t); and a kick at t - cnt t - 1 when cnt t < t. Each direction is its own induction.

#### M309 · Round robin: waiting is bounded by (n-1)·q

`round_robin_bounded_wait` · medium · 15-20 min

- **Spec:** Turn k of round robin belongs to process k % n and lasts len k ≤ q slots. A length of 0 means a blocked process skips its turn. Turn k starts at S len k := ∑ j ∈ range k, len j. If process i < n is waiting at time t inside turn k0 (S len k0 ≤ t < S len (k0+1) and i ≠ k0 % n), prove ∃ k1, k0 < k1 ∧ k1 % n = i ∧ S len k1 ≤ t + (n - 1) * q.
- **Constructs:** turn-based scheduler abstraction, Finset.sum_range_succ, sum bound by induction, ℕ mod arithmetic (Nat.add_mod), choosing k1 = k0 + d with d = (i + n - k0 % n) % n
- **Notes:** The sum bound S (k+m) ≤ S k + m*q was probed by the draft. Key facts: 1 ≤ d ≤ n - 1, S (k0+1) ≤ t + q, and the d - 1 turns in between add at most (d-1)*q. For n = 1 the hypothesis i ≠ k0 % n cannot hold. The mod arithmetic is the main cost; the card should show Nat.add_mod and Nat.mod_lt.

#### M310 · EDF on a full-utilization task set, forever, via the hyperperiod

`edf_on_a_concrete_task_set_forever` · medium · 15-20 min

- **Spec:** Fix C = ![1,1,1], T = ![2,3,6] (U = 1) and dl t i = (t / T i + 1) * T i. The spec gives a deterministic EDF pick: earliest dl among tasks with remaining work, lowest index on ties, as a foldl over List.finRange 3. It also gives the periodic state machine stateAt : ℕ → (Fin 3 → ℕ) with the frozen miss/reset semantics, and miss r t. Prove ∀ t, ¬ miss (stateAt t) t.
- **Constructs:** decide over one hyperperiod, periodicity of a deterministic transition system (stateAt (t + 6) = stateAt t), shift lemmas dl (t+6) i = dl t i + 6 and pick (t+6) = pick t, strong induction or t = 6*(t/6) + t%6
- **Notes:** Re-probed with an independent implementation. stateAt 6 = stateAt 0 and ∀ t < 6, ¬ miss by decide both work and need a Decidable instance for miss. pick_shift closes by simp only [pick, dl_shift, List.finRange_succ, List.finRange_zero, List.foldl, add_lt_add_iff_right]. Trap: decide cannot handle the strong-induction goal; case on t < 6 before reverting. native_decide is forbidden. The general theorem is the EDF demand hard.

#### M311 · Periodic tasks with U ≤ 1 pass the processor-demand test

`periodic_tasks_pass_the_demand_test` · medium · 15-20 min

- **Spec:** Periodic tasks C T : Fin n → ℕ with 0 < T i and ∑ i, (C i : ℚ) / T i ≤ 1, with jobs p < P per task. Define jobsIn i a b := ((Finset.range P).filter (fun p => a ≤ p * T i ∧ (p + 1) * T i ≤ b)).card, the jobs of task i whose window lies inside [a, b). Prove (a) jobsIn i a b * T i ≤ b - a, and (b) a ≤ b → ∑ i, jobsIn i a b * C i ≤ b - a.
- **Constructs:** disjoint windows (Finset.card_biUnion with PairwiseDisjoint, Nat.card_Ico, Finset.biUnion_subset), card_le_card, casting to ℚ (Nat.cast_sum, push_cast), Finset.sum_le_sum, multiplying out U ≤ 1
- **Notes:** New. It is the bridge from the brief's 'EDF schedules any periodic set with U ≤ 1' to the EDF demand hard: periodic jobs indexed by Fin n × Fin P satisfy DemandOK, after regrouping the sum by task (Finset.sum_product / sum_fiberwise), which the card mentions as a corollary. (a) is the domain fact that disjoint period windows fit in [a, b). (b) is jobsIn*C = (C/T)(jobsIn*T) ≤ (C/T)(b-a), summed over i in ℚ. The specs type-check. Run the tier check on (b).

#### M312 · Response-time analysis: the iteration terminates at the least fixed point

`response_time_iteration` · medium · 15-20 min

- **Spec:** Higher-priority tasks have Ch Th : Fin m → ℕ with 0 < Th j, and the task under analysis has work C. With ceilDiv a b := (a + b - 1) / b, the spec defines rbf R := C + ∑ j, ceilDiv R (Th j) * Ch j and the iteration R 0 = C, R (k+1) = rbf (R k). Prove (a) Monotone rbf. Prove (b) ∀ F, rbf F ≤ F → ∀ k, R k ≤ F, so the iteration stays below every pre-fixed point. Prove (c) ∀ F, rbf F ≤ F → ∃ k ≤ F, R (k+1) = R k, so the iteration terminates within F steps.
- **Constructs:** Monotone, Nat.div_le_div_right, Finset.sum_le_sum, induction, a monotone ℕ sequence that is bounded must stabilize (by contradiction: strict increase for F+1 steps exceeds F)
- **Notes:** This is Joseph-Pandya RTA. The draft's (d) 'least fixed point' is a one-line corollary of (b), so it was replaced with termination (c), the property RTA tools actually rely on. The card states the corollary. Soundness against a schedule is the RTA-soundness hard. No overlap with H025 or H039: this is a concrete ℕ iteration with a step bound, not lattice theory.

#### H178 · Discrete Lyapunov theorem for 2x2 systems

`discrete_lyapunov_theorem_2x2` · hard · 1-1.5 h

- **Spec:** Let A P : Matrix (Fin 2) (Fin 2) ℝ with Pᵀ = P, 0 < P 0 0 and 0 < P.det, and let Q := P - Aᵀ * P * A satisfy 0 < Q 0 0 and 0 < Q.det. These are the Sylvester conditions for P ≻ 0 and AᵀPA - P ≺ 0. Prove ∀ x0, Tendsto (fun k : ℕ => (A ^ k) *ᵥ x0) atTop (𝓝 0).
- **Constructs:** Sylvester coercivity bounds by sums of squares, the transpose/dotProduct identity (Ax)⬝(P(Ax)) = x⬝((AᵀPA)x), geometric decay by induction, squeeze_zero, tendsto_pi_nhds, Tendsto.sqrt
- **Milestones:**
  1. For a symmetric M = !![a,b;b,d] with 0 < a and 0 < det: (det/(a+d)) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (M *ᵥ x) ≤ (a + d) * (x ⬝ᵥ x)
  2. Qᵀ = Q, and V (A *ᵥ x) = V x - x ⬝ᵥ (Q *ᵥ x), where V x = x ⬝ᵥ (P *ᵥ x)
  3. ∃ ρ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ x, V (A *ᵥ x) ≤ ρ * V x
  4. ∀ k, V ((A ^ k) *ᵥ x0) ≤ ρ ^ k * V x0, hence (A^k x0) ⬝ᵥ (A^k x0) → 0
  5. x_k ⬝ᵥ x_k → 0 implies Tendsto x_k atTop (𝓝 0) coordinatewise
- **Notes:** Solution path, with the coercivity SOS re-probed: coercivity by nlinarith [sq_nonneg (a*x+b*y), sq_nonneg (b*x+d*y)] after first deriving 0 < d; the identity by simp [mul_apply, dotProduct, Fin.sum_univ_two] + ring, or transpose_mul + dotProduct_mulVec + vecMul_transpose; ρ = 1 - cQ/CP; induction; squeeze_zero; tendsto_pi_nhds + Tendsto.sqrt + Real.sqrt_sq_eq_abs. Traps: Q's symmetry must be derived; ρ ≥ 0 needs cQ ≤ CP, from testing at e0 or by using max ρ 0. simp_all/aesop/grind fail on the statement. Matrix.PosDef is avoided because getting its constants needs the spectral theorem.

#### H179 · Jury test for second-order loops

`jury_test_for_second_order_loops` · hard · 45-75 min

- **Spec:** Prove the Jury test. For a1 a0 : ℝ with |a0| < 1 and |a1| < 1 + a0, every z : ℂ with z^2 + a1 * z + a0 = 0 has ‖z‖ < 1. For the double integrator under u = -k1 x0 - k2 x1, take M k1 k2 = !![1, 1; -(k1:ℂ), 1 - (k2:ℂ)]. Prove every eigenpair M *ᵥ v = λ • v with v ≠ 0 satisfies λ^2 + (k2 - 2) λ + (1 - k2 + k1) = 0. Conclude that |1 - k2 + k1| < 1 ∧ |k2 - 2| < 2 - k2 + k1 implies ‖λ‖ < 1 for every eigenvalue λ.
- **Constructs:** real and imaginary parts of a complex equation (congrArg Complex.re/im), Complex.normSq_apply, Complex.sq_norm, the real-root case by nlinarith, eliminating the eigenvector (v 0 ≠ 0), entrywise matrix-vector equations
- **Milestones:**
  1. z.im ≠ 0 → Complex.normSq z = a0 (a conjugate pair: |z|^2 is the product of the roots)
  2. for real x, x^2 + a1 x + a0 = 0 → |x| < 1 under the Jury conditions
  3. M k1 k2 *ᵥ v = λ • v → v ≠ 0 → v 0 ≠ 0 ∧ v 1 = (λ - 1) * v 0
  4. the characteristic equation for λ, then combine with the Jury test
- **Notes:** The complex case was re-probed: linear_combination (-1)*hre + z.re*hx after splitting z.im*(2 z.re + a1) = 0 with mul_eq_zero. The real case is by_contra + nlinarith, from draft probes. The converse is left out because it needs root existence. The link to the deadbeat medium: k1 = 1, k2 = 2 gives a1 = a0 = 0. The problem teaches eigenvalue (Schur) stability, the counterpart of the Lyapunov trajectory view.

#### H180 · A saturated controller globally stabilizes the integrator

`saturated_integrator_global_convergence` · hard · 45-75 min

- **Spec:** The closed loop is x 0 = x0 and x (k+1) = x k + sat (-1) 1 (-K * x k), with 0 < K ≤ 1 and any x0 : ℝ: an integrator plant under saturated proportional feedback. Prove finite-time entry into the linear region, ∃ N ≤ ⌈|x0|⌉₊, |x N| ≤ 1 / K. Prove global convergence, Tendsto x atTop (𝓝 0).
- **Constructs:** case analysis on the saturation regime, liveness by induction on a ℕ bound, absorbing invariant, closed form after entry, Filter.tendsto_add_atTop_iff_nat, tendsto_pow_atTop_nhds_zero_of_lt_one, Nat.le_ceil
- **Milestones:**
  1. 1 / K < |y| → |y + sat (-1) 1 (-K * y)| = |y| - 1 (the saturated regime)
  2. |y| ≤ 1 / K → y + sat (-1) 1 (-K * y) = (1 - K) * y, and the result stays in the region
  3. ∀ m : ℕ, ∀ y, |y| ≤ m → ∃ N ≤ m, |traj y N| ≤ 1 / K (induction on m, generalizing y)
  4. |x N| ≤ 1/K → ∀ j, x (N + j) = (1 - K) ^ j * x N
- **Notes:** Re-probed: simp [sat]; grind does not close milestone 1, so the regime lemmas need abs case splits (abs_of_pos/abs_of_neg) and linarith using 1/K ≥ 1. The tail uses tendsto_add_atTop_iff_nat and 0 ≤ 1 - K < 1. K ≤ 1 rules out overshoot. The time was retiered from 1-1.5 h, because each milestone is 10-15 min. The lesson is that linear analysis is only local; saturation needs a two-phase argument, liveness followed by convergence.

#### H181 · No schedule beats utilization 1

`utilization_bound_is_necessary` · hard · 45-75 min

- **Spec:** Take periodic tasks C T : Fin n → ℕ with 0 < T i and any schedule sched : ℕ → Option (Fin n). If every job gets its work inside its own period window, ∀ i p, C i ≤ #{s ∈ Ico (p * T i) ((p+1) * T i) | sched s = some i}, then ∑ i, (C i : ℚ) / T i ≤ 1.
- **Constructs:** hyperperiod H = ∏ T i (Finset.dvd_prod_of_mem), splitting range into period windows (Finset.Ico_union_Ico_eq_Ico, card_union_of_disjoint), fiberwise counting (Finset.card_eq_sum_card_fiberwise / sum_card_fiberwise_eq_card_filter), casting ℕ sums to ℚ (Nat.cast_sum, Nat.cast_div)
- **Milestones:**
  1. ∑ p ∈ range k, #{s ∈ Ico (p*T) ((p+1)*T) | P s} = #{s ∈ range (k*T) | P s}
  2. ∑ i, #{s ∈ range H | sched s = some i} ≤ H
  3. ∑ i, (H / T i) * C i ≤ H for H = ∏ i, T i
  4. divide by H in ℚ: (↑(H / T i) : ℚ) = H / T i because T i ∣ H
- **Notes:** This is the brief's necessity direction: U > 1 forces a miss in every schedule. The spec type-checked in the draft. Solution path: induction on k for window splitting; fibers, then card_le_card into range H; then Nat.cast_div with dvd_prod_of_mem. It shares the window idea with the demand medium but goes the other way, using pigeonhole over a hyperperiod.

#### H182 · EDF meets every deadline under the processor-demand condition

`edf_meets_deadlines_under_the_demand_condition` · hard · 1.5-2 h

- **Spec:** Use the job model over a finite job type J ([Fintype J] [DecidableEq J]): r d c : J → ℕ (release, deadline, work), sched : ℕ → Option J, rem by recursion, and pending t j := r j ≤ t ∧ 0 < rem t j. IsEDF sched says each chosen job is pending with a minimal deadline among pending jobs, and the processor idles only when nothing is pending. DemandOK says ∀ a b, a ≤ b → ∑ j ∈ univ.filter (fun j => a ≤ r j ∧ d j ≤ b), c j ≤ b - a. Prove IsEDF sched → DemandOK → ∀ j, rem (d j) j = 0.
- **Constructs:** an invariant over a schedule trace, Finset sums over filters, Finset.sum_le_sum, Finset.add_sum_erase, ℕ truncated subtraction, case analysis on the EDF choice
- **Milestones:**
  1. rem t j ≤ c j, and t ≤ r j → rem t j = c j (unreleased jobs are untouched)
  2. Inv 0, where Inv t := ∀ D, t ≤ D → (∑ j ∈ univ.filter (d · ≤ D), rem t j) + t ≤ D
  3. Inv t → Inv (t+1): if the job run has deadline ≤ D the sum drops by 1; otherwise no pending job has deadline ≤ D, so the remaining sum covers only jobs with r ≥ t+1, and DemandOK with a = t+1 bounds it
  4. Inv (d j) → rem (d j) j = 0
- **Notes:** The reviewer re-derived the invariant argument. Work conservation is needed in the idle case. The job type was generalized from Fin m to any Fintype J so that periodic jobs Fin n × Fin P (the demand medium) plug in directly, making the brief's 'EDF schedules any periodic set with U ≤ 1' a corollary. DemandOK forces c j = 0 for malformed jobs with d j ≤ r j (take a = b = r j), so no well-formedness hypothesis is needed. The spec type-checked over Fintype J.

#### H183 · Response-time analysis is sound for fixed-priority scheduling

`response_time_analysis_is_sound` · hard · 1-1.5 h

- **Spec:** Take periodic tasks C T : Fin n → ℕ with 0 < T i, synchronous release, and priority by index (a lower index runs first). pending i s := service sched i s < (s / T i + 1) * C i. IsFP sched says: if sched s = some i then i is pending at s and no j < i is pending at s; and if sched s = none then no task is pending. For task k and R ≤ T k with C k + ∑ j ∈ univ.filter (· < k), ceilDiv R (T j) * C j ≤ R, prove C k ≤ service sched k R: the first job of k finishes by R.
- **Constructs:** policy predicate over schedules, service bound by induction (served at s implies pending at s), ceilDiv (s+1) T = s/T + 1 (Nat.add_div_right), fiberwise counting of slots (Finset.card_eq_sum_card_fiberwise), proof by contradiction
- **Milestones:**
  1. IsFP → ∀ j t, service sched j t ≤ ceilDiv t (T j) * C j (higher-priority interference is at most the work released)
  2. service sched k R < C k → R ≤ T k → ∀ s < R, ∃ i, i ≤ k ∧ sched s = some i (task k stays pending, so the processor never idles and never runs a lower task)
  3. (∀ s < R, ∃ i ∈ S, sched s = some i) → R ≤ ∑ i ∈ S, service sched i R
  4. combine: R ≤ ∑_{j<k} ceilDiv R (T j) * C j + service k R < R
- **Notes:** New. It is the soundness half that response_time_iteration leaves out, so together they give verified RTA. The premise is a pre-fixed point of the medium's rbf, and the medium's iteration finds the least one. Solution path, reviewer-derived: milestone 1 by induction on t using ceilDiv (s+1) T = s/T + 1 (probed); milestone 2 from monotonicity of service and IsFP; milestone 3 by card_eq_sum_card_fiberwise into univ.filter (· ≤ k); then omega. The specs type-check, and simp_all/grind fail. It covers only the first job under synchronous release, a modeling rule.

#### H184 · The Liu-Layland bound for two tasks under rate-monotonic

`liu_layland_bound_for_two_tasks` · hard · 1.5-2 h

- **Spec:** Rate-monotonic with two tasks: 0 < T1 ≤ T2, C1 ≤ T1, synchronous release. Task 1 owns slot s iff s % T1 < C1. Task 2's first job (the critical instant) meets its deadline iff C2 ≤ rmFree C1 T1 T2 := #{s ∈ range T2 | ¬ s % T1 < C1}. Prove (C1 : ℝ) / T1 + (C2 : ℝ) / T2 ≤ 2 * (√2 - 1) → C2 ≤ rmFree C1 T1 T2.
- **Constructs:** counting slots with mod, Nat.succ_div/Nat.add_mod, case split C1 ≤ r versus C1 > r, real inequalities with Real.sqrt (Real.sq_sqrt), div_le_iff₀, nlinarith with a square-completion hint
- **Milestones:**
  1. #{s ∈ range t | s % T1 < C1} = (t / T1) * C1 + min C1 (t % T1) (induction on t)
  2. ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 2 * (√2 - 1) ≤ 1 - x * (1 - x) / (1 + x)
  3. with k = T2 / T1 ≥ 1, r = T2 % T1 and x = r / T1: C2 > T2 - k*C1 - min C1 r → U > 1 - x(1-x)/(k+x)
  4. k ≥ 1 → 1 - x(1-x)/(k+x) ≥ 1 - x(1-x)/(1+x), then combine
- **Notes:** Re-verified. The real core compiles with nlinarith [sq_nonneg (x + 1 - √2)] after le_div_iff₀. A Python brute force (T1 < 50, T2 < 80) found 0 counterexamples to the spec, and milestone 1's closed form was checked numerically. Milestone 3: with c = C1/T1, the case c ≤ x gives 1 - c(1-x)/(k+x) and the case c > x gives 1 - x(1-c)/(k+x), both ≥ 1 - x(1-x)/(k+x). The critical-instant theorem is a frozen modeling assumption stated on the card. Tightness is not proved.

**Features checked at the pin:**

| Feature | OK | Evidence |
|---|---|---|
| Library names used by the topic (re-checked by reviewer) | yes | #check ok in p1.lean: tendsto_pow_atTop_nhds_zero_iff (Tendsto (fun n => r ^ n) atTop (𝓝 0) ↔ \|r\| < 1), tendsto_pow_atTop_nhds_zero_of_lt_one, tendsto_nhds_unique, Filter.tendsto_add_atTop_iff_nat, Complex.normSq_apply, Complex.sq_norm, Matrix.det_fin_two_of, Nat.cast_div, Finset.dvd_prod_of_mem, Real.sq_sqrt, div_le_iff₀, exists_nat_gt, Finset.sum_card_fiberwise_eq_card_filter, Finset.card_eq_sum_card_fiberwise, Matrix.mulVec_mulVec, tendsto_pi_nhds, squeeze_zero, Filter.Tendsto.sqrt, Real.sqrt_sq_eq_abs, tendsto_zero_iff_abs_tendsto_zero, Nat.succ_div, Nat.div_le_div_right, Finset.card_filter_add_card_filter_not, Finset.Ico_union_Ico_eq_Ico, Finset.card_union_of_disjoint, Finset.add_sum_erase, Matrix.IsSymm.ext_iff, Nat.ceil_le, Nat.le_ceil, Finset.card_le_card, Nat.cast_sum, Finset.range_add_one, Finset.card_biUnion_le, Matrix.transpose_mul, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_smul |
| Counting names for the periodic demand medium | yes | #check ok: Finset.card_biUnion : (↑s).PairwiseDisjoint t → (s.biUnion t).card = ∑ u ∈ s, (t u).card; Nat.card_Ico : (Finset.Ico a b).card = b - a; Nat.add_div_right : 0 < z → (x + z) / z = x / z + 1; Finset.biUnion_subset; Finset.sum_fiberwise; Finset.sum_product; Finset.sum_div |
| Missing or renamed names (do not use) | **no** | Unknown constant: `Finset.card_Ico` (use Nat.card_Ico), `Real.add_pow_le_pow_mul_pow_of_sq_le_sq`; per draft also `pow_le_pow_left` (use pow_le_pow_left₀), `Finset.range_succ` (use Finset.range_add_one), `Nat.succ_mod_eq_zero_iff`; deprecated `Finset.filter_card_add_filter_neg_card_eq_card` → `Finset.card_filter_add_card_filter_not`. Note `tendsto_add_atTop_iff_nat` lives in namespace Filter. |
| Trajectory closed form and time invariance: tier check | yes | `induction k <;> simp_all [traj, pow_succ', mulVec_mulVec]` closes traj A x0 k = (A ^ k) *ᵥ x0, and `induction k <;> simp_all [traj]` closes traj A x0 (j + k) = traj A (traj A x0 j) k (p2.lean). So the problem moves to easy. |
| Non-normal Lyapunov certificate: tier check | yes | After `simp [A2, P2, dotProduct, mulVec, Fin.sum_univ_two]`, bare `nlinarith` FAILS on V (A x) ≤ (1/2) V x (linarith failed), so the hint sq_nonneg (x 0 / 2 - x 1) is needed. The witness ![0,1] part closes by refine + simp. A2 needs `noncomputable def`. |
| Saturation lemmas (easy) | yes | `simp [sat]; grind` closes both sat lo hi u ∈ Set.Icc lo hi (with lo ≤ hi) and u ∈ Icc → sat lo hi u = u. Fine for the easy tier. |
| Saturated-regime step is not automatic | yes | 1/K < \|x\| → \|x + sat (-1) 1 (-K*x)\| = \|x\| - 1 with 0<K≤1: `simp [sat]; grind` FAILS (p2.lean), so the regime lemma is real milestone work. |
| Watchdog window characterization: tier check | yes | `grind [cnt]` FAILS on W ≤ cnt kick t ↔ (W ≤ t ∧ ∀ s, t - W ≤ s → s < t → kick s = false) (p2.lean). |
| Concrete EDF over a hyperperiod: decide plus periodicity | yes | Own re-implementation (foldl pick over List.finRange 3, T = ![2,3,6]): `stateAt 6 = stateAt 0 := by decide` and `∀ t < 6, ¬ miss (stateAt t) t := by decide` compile, given a `Decidable (miss r t)` instance via unfold; infer_instance. pick_shift `pick (t+6) r = pick t r` closes by `simp only [pick, dl_shift, List.finRange_succ, List.finRange_zero, List.foldl, add_lt_add_iff_right]`, with dl_shift by `fin_cases i <;> simp [dl, T] <;> omega`. decide/simp/grind/omega all fail on ∀ t (p3.lean). Pitfall: `decide` cannot handle the strong-induction goal (no Decidable for ∀ t); case on t < 6 before reverting. |
| Thermostat liveness: tier check | yes | `grind [run, step]` and `aesop` both fail on ∃ k, (run s0 k).2 ∈ Set.Icc (lo - c) (hi + h) (p3.lean). |
| New and reshaped specs type-check (RTA soundness, periodic demand, EDF over Fintype J, clamped vs naive anti-windup, P offset, PI equilibrium) | yes | p6.lean with sorry bodies gives only 'declaration uses sorry' warnings. IsFP, pending via service < (s / T i + 1) * C i, and DemandOK over [Fintype J] [DecidableEq J] all elaborate. Helper `ceilDiv (s+1) T = s / T + 1` is proved by `rw [show s + 1 + T - 1 = s + T by omega, Nat.add_div_right _ h]`. |
| Tier checks on new and reshaped specs | yes | RTA soundness: `simp_all [service, IsFP, pending]` / `grind` fail. Clamped recovery sat (-1) 1 (Icl ki (eN N) (N+1)) < 1: `simp [sat, Icl, eN]` / `grind` fail. PI equilibrium s.1 = r ∧ s.2 = -w: closes by `obtain ⟨a,b⟩ := s; simp [piStep, Prod.ext_iff] at hs; grind`, so it is kept only as a small part of a medium. Lyapunov 2x2 main theorem: simp_all/aesop/grind fail (p7.lean). |
| Liu-Layland real core (re-verified) | yes | 2*(√2-1) ≤ 1 - x*(1-x)/(1+x) for x ∈ [0,1]: Real.sq_sqrt, rewrite to a single fraction by field_simp, le_div_iff₀, nlinarith [sq_nonneg (x + 1 - √2)]. Compiled (p7.lean). |
| Liu-Layland spec and milestone 1 sanity (re-verified) | yes | Python brute force for T1 < 50, T1 ≤ T2 < 80, all C1 ≤ T1 and C2 ≤ T2 found 0 violations of U ≤ 2(√2-1) → C2 ≤ #{s<T2 \| ¬ s%T1<C1}. The closed form #{s<t \| s%T1<C1} = (t/T1)*C1 + min C1 (t%T1) holds for all tested T1 < 15, t < 60. |
| Jury complex-root case (re-verified) | yes | congrArg Complex.re/im hz; simp [pow_two] at hre hi; z.im*(2 z.re + a1) = 0 by linear_combination hi; mul_eq_zero; rw [Complex.normSq_apply]; linear_combination (-1) * hre + z.re * hx. Compiled (p7.lean). |
| Sylvester coercivity SOS (re-verified) | yes | (a*d-b*b)/(a+d)*(x^2+y^2) ≤ a*x^2+2*b*x*y+d*y^2 from 0<a, 0<det: first 0<d by nlinarith [sq_nonneg b], then rw [div_mul_eq_mul_div, div_le_iff₀]; nlinarith [sq_nonneg (a*x+b*y), sq_nonneg (b*x+d*y)]. Compiled. |
| Deadbeat gain for the double integrator (re-verified) | yes | ext i; fin_cases i <;> simp [cl, Adi, B, dotProduct, Fin.sum_univ_two] <;> ring proves cl ![1,2] (cl ![1,2] x) = 0, where cl K x := Adi *ᵥ x - (K ⬝ᵥ x) • B. |
| Draft claims not re-run by reviewer (trusted from draft probes) | yes | Jury real-root case (abs_lt, by_contra, nlinarith), hysteresis one-step invariant (cases b <;> simp only [step] <;> split_ifs <;> simp_all <;> omega), RR sum bound S (k+m) ≤ S k + m*q by induction, service counts by decide, utilization norm_num, coordinatewise convergence from x⬝x → 0 via tendsto_pi_nhds + Tendsto.sqrt. |

**Open questions for the topic pilot:**

- There are now 5 easy warm-ups. state_space_trajectory moved down from medium because one-line automation closes it. Keep all five, or fold quadratic_lyapunov_candidate into nonnormal's first part? Easy IDs would follow E127; renumber with tools/lean_renumber.py.
- There are 7 hard problems against a target of 6. response_time_analysis_is_sound was added so that RTA is verified end to end. If one must go, saturated_integrator_global_convergence is the lightest (45-75 min).
- Should periodic_tasks_pass_the_demand_test state DemandOK for J = Fin n × Fin P directly, rather than per-task jobsIn sums? Stating it directly makes the EDF corollary immediate, but it adds about 10 min of sum_product/fiberwise regrouping and may push the medium past 20 min.
- Is the critical-instant assumption, used by both Liu-Layland and RTA soundness (first job under synchronous release), acceptable as a frozen modeling rule? Proving it in general would exceed 2 h.
- The 2x2 Lyapunov problem uses Sylvester entry conditions instead of Matrix.PosDef. Confirm this choice, or add a general-n variant with the coercivity constants given as hypotheses.
- The full tier-honesty sweep (simp, simp_all, aesop, grind, norm_num, decide, omega, linarith, nlinarith, positivity, fun_prop, exact?, try?) must run on the final stubs. The reviewer tried only a subset: simp/grind/aesop/simp_all on the trajectory, nonnormal (b), watchdog, thermostat liveness, concrete EDF, clamped recovery, RTA soundness, Lyapunov and PI equilibrium.

<details><summary>Reviewer's changes to the draft</summary>

- state_space_trajectory moved from medium to easy. Probe: `induction k <;> simp_all [traj, pow_succ', mulVec_mulVec]` closes the closed form and `induction k <;> simp_all [traj]` closes time invariance.
- proportional_control_gain_range was reshaped into proportional_control_offset_and_integral_action. The gain-range iff ((1-Kp)^k → 0 iff |1-Kp| < 1) repeats M118's Euler stability region. The new version teaches the steady-state offset w/Kp under a constant disturbance (convergence plus tendsto_nhds_unique), and that PI equilibria track r exactly.
- anti_windup_integrator was reshaped into anti_windup_recovers_from_saturation. The draft's bound |I k| ≤ M follows directly from sat_mem, and J k = k*ki is trivial. The new version keeps the safety invariant and adds the actual anti-windup property: the clamped integrator leaves saturation one step after the error flips sign, while the naive one stays saturated arbitrarily long. simp and grind fail on it (probed).
- response_time_iteration: the draft's part (d) 'least fixed point' is a one-line corollary of (c) and was replaced by termination within F steps (∃ k ≤ F, R (k+1) = R k). 'Monotone R' became an internal lemma.
- Added the medium periodic_tasks_pass_the_demand_test, the disjoint-window count and U ≤ 1 implying demand ≤ b - a. It closes the brief's 'EDF schedules any periodic task set with U ≤ 1' together with the EDF hard. This was the draft's own open question.
- Added the hard response_time_analysis_is_sound: IsFP policy, interference bounded by released work, fiberwise slot counting. The spec type-checks, the ceilDiv helper was probed, and simp_all/grind fail. It brings the hard count to 7 and gives RTA both halves (iteration and soundness).
- edf_meets_deadlines_under_the_demand_condition: the job index was generalized from Fin m to any [Fintype J] [DecidableEq J], so that the periodic job set Fin n × Fin P plugs in. The reviewer re-derived the invariant proof (work conservation is needed in the idle case). The spec type-checks.
- saturated_integrator_global_convergence: the time was retiered from 1-1.5 h to 45-75 min. Milestone 3 now says 'generalizing y'.
- discrete_lyapunov_theorem_2x2: added 'Qᵀ = Q must be derived' to milestone 2, and the alternative transpose_mul/dotProduct_mulVec/vecMul_transpose route (names checked).
- edf_on_a_concrete_task_set_forever: re-probed with an independent implementation. pick_shift closes by simp only on the unrolled foldl. Added the trap that decide cannot handle the strong-induction goal.
- features_checked: added the reviewer's re-verifications (names, the Liu-Layland core, the Jury complex case, coercivity, deadbeat, a Python recheck of the Liu-Layland spec and milestone 1) and new tier-check results. `Finset.card_Ico` is recorded as missing (use Nat.card_Ico). Added the card_biUnion, Nat.add_div_right and tendsto_nhds_unique evidence.
- modeling_rules: replaced the draft's Fin m job model with the Fintype J job model, added the IsFP and pending definitions for fixed priority, the constant-disturbance convention, and the critical-instant rule for RTA soundness.
- Scope now names the M118/M123 boundary (stability regions belong to numerics) and the H025/H039 boundary (abstract fixed points).

</details>
