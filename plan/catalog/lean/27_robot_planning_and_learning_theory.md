# Lean 27 · Robot planning and learning theory

Catalog section for `lean/medium|hard/27_robot_planning_and_learning_theory/` (warm-ups in `lean/easy/`). Part of `plan/BUILD_SPEC.md`; index and change log in [`../lean.md`](../lean.md). Source: catalog run, reviewed.

## Topic conventions

**Topic conventions** (fixed by the pilot: E187, E188, E189, M382)

- **Layout.** Four files per problem: `problem.lean`, `solution.lean`, `guide.lean`, `cheatsheet.md`. The only import is `import Mathlib`; a problem that needs nothing from it has no import (E189). Namespaces are `<ID>` and `<ID>Guide`. Header line: `ID | title | time | tags, mathlib`, then `GOAL` and `GUIDE`. `HINTS` come after `end <ID>`. The card links `TACTIC_STATES.md` as `../../` in easy and `../../../` in medium/hard.
- **Frozen spec.** Definitions and each theorem statement sit in their own `-- BEGIN SPEC`/`-- END SPEC` regions. The SKELETON goes just before its theorem's region. Statements end in `:=`, with `sorry` below `END SPEC`. The solution puts an indented `by` block there.
- **MDP block.** Copy `MDP`, `qval`, `evalOp`, `bellman` byte for byte from E187's first SPEC region. Arguments are `qval M V s a`, `evalOp M π V s`, `bellman M V s`; `bellman` needs `[Fintype A] [Nonempty A]`. M382 states the same definitions in another text (`evalOp … : S → ℝ := fun s => …`, no `noncomputable`, no `bellman`), so do not copy those from it. M382's proofs compile unchanged with E187's text.
- **Discount.** Take `γNN M : NNReal := ⟨M.γ, M.γ_nonneg⟩` from M382, only where `ContractingWith` appears. State norm bounds with `M.γ`.
- **Binders and hypotheses.** `{S A : Type} [Fintype S] (M : MDP S A) (π : S → A)`. The value of `π` is any `V` with `hV : evalOp M π V = V`, never an infinite sum. Reward bounds are `(hRmax : 0 ≤ Rmax) (hR : ∀ s a, |M.R s a| ≤ Rmax)`. Add the nonnegativity or `[Nonempty S]` hypothesis whenever the claim fails for empty `S`, and explain it in Traps.
- **Behavior trees.** M392 copies `Status`, `Status.invert`, `BT` and the `mutual` block `tick`/`tickSeq`/`tickFb` from E189's first SPEC region. Argument order is tree, then world. E189's `World` has only `atShelf` and `battery` (no `holding`, unlike the catalog entry).
- **Uncertainty model.** There is no channel, crash or leakage model here. Randomness is the exact kernel `M.P`; disturbances and nominal inputs are arbitrary sequences under `∀`. The other models (`kin`, `riccati`, `pathProb`, `Act`, `lerp`) follow the Modeling rules and their catalog entries; the pilot did not test them.
- **Naming.** Theorems are snake_case and say what is proved (`evalOp_contracting`, `value_norm_le`, `dock_q`). Value functions are `V W`, states `s s'`, actions `a`. In the card, say that the placeholder `P` ("the rest of your goal") is not the field `M.P`.
- **SKELETON.** Header `SKELETON · theorem_name`, then numbered steps in words, with entry numbers right-aligned. Give a checkpoint after each hard step, as a named `have` (`hdiff : …`, `h0 : …`) or the goal as Lean prints it. Write `calc` chains link by link. For concrete evaluations, ask for a prediction on paper first and keep the answer for H3.
- **Hints.** H1 is the idea, H2 the route by entry number, H3 near-code.
- **Guide.** Part R has one `example` per step, with typed placeholders, `P (…)` around the changing part and `h` to finish. Context steps use a goal `G` and `g : … → G`. Part W has worked combinations. Every `⊢` cell in the card must be a state reached in `guide.lean` (`tools/guide_sync.py`).
- **Placeholder objects** (never the exercise's own): `f g : ι → ℝ` and weights `w` with no fixed total for value functions and kernels; `pack c hc : NNReal` for `γNN`; `third x = 1/3 * x + 5` for a contraction; `Machine`/`score`/`toy` for a concrete structure; `![2, -3]` for the sup norm; alarm rules `Rule`/`holds`/`holdsAll`/`holdsAny` for behavior trees.
- **Card.** Order: Assumed/New here, How to read an entry, Reading the goals, one Part per theorem, Traps, Cheatsheet table.
- **Contraction route (M382).** `refine ⟨M.γ_lt_one, LipschitzWith.of_dist_le_mul fun V W => ?_⟩`, `rw [dist_eq_norm, dist_eq_norm]`, `change _ ≤ M.γ * _`, `rw [pi_norm_le_iff_of_nonneg (mul_nonneg M.γ_nonneg (norm_nonneg _))]`, `intro s`. Then prove `hdiff` and rewrite with it.
- **Difference at one state.** `simp only [evalOp, qval, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]; ring`. Weighted average: `Finset.abs_sum_le_sum_abs`, then `Finset.sum_le_sum`, then `rw [← Finset.sum_mul, M.P_sum, one_mul]`.
- **Fixed points.** `hT.fixedPoint_isFixedPt` and `hT.fixedPoint_unique hW` close existence and uniqueness by `exact`. For the equation at one state, `(congrFun hV s).symm` has type `V s = M.R s (π s) + M.γ * ∑ …` by definition (compiled).
- **Solving `‖V‖ ≤ γ‖V‖ + c`.** `rw [le_div_iff₀ (sub_pos.mpr M.γ_lt_one)]; linarith`. `linarith` treats `M.γ * ‖V‖` as one unknown.
- **`bellman`, general** (compiled). Monotone: `Finset.sup'_le`, `Finset.le_sup' (qval M W s) ha`, then `gcongr` with `M.γ_nonneg` in context; its two goals close by `M.P_nonneg _ _ _` and `h s'`. Constant shift: `unfold bellman; rw [Finset.sup'_add]; congr 1; funext a`, `simp only [qval, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, M.P_sum]`, `ring`. Best action: `Finset.exists_mem_eq_sup' Finset.univ_nonempty (qval M V s)`.
- **`bellman`, concrete `Fin 2`.** `simp only [bellman]`, `simp [Fin.univ_succ]` to get a `max`, then `norm_num [qval, dock, Fin.sum_univ_two]`. `rw [Fin.univ_succ]` fails ("motive is not type correct"), and `norm_num` while `sup'` is still there hits the recursion limit. Build proof fields with `fin_cases … <;> norm_num [Fin.sum_univ_two]`.
- **Recurring traps.** `rw` cannot go under `∑` (use `simp only`). `simp` does not open `evalOp` or `qval` unless they are named. `linarith` does not know `↑(γNN M)` is `M.γ`, so run `change … at h` first.
- **Trees.** `decide` or `rfl` runs a concrete `tick`. `decide` refuses a variable world; there use `rw [tick]` and `simp only [tickSeq, ha]`, where `ha` gives the first child's status.
- **Norm versus absolute value (learner).** After `intro s` the goal has `‖…‖` while hypotheses have `|…|`. Print `rw [Real.norm_eq_abs]` as its own SKELETON step, or say that `exact`/`simpa` sees through it.
- **Definitional steps (learner).** `exact M.γ_lt_one` closes `γNN M < 1` without a `change`. Say so in the entry, and wherever else `exact` sees through a definition.
- **Side conditions (learner).** Put the exact term in the SKELETON or the Cheatsheet table, not only in an entry's prose, e.g. `mul_nonneg M.γ_nonneg (norm_nonneg _)`.
- **Time and running.** The learner solved M382 on the first run of Lean and guessed 20–25 min against the stated 15–20, mostly on the contraction. Keep one long proof per medium. If memguard refuses `./check` (exit 75, NOT STARTED), Lean never ran: rerun it through `srun --mem=8G`.


**Scope:** Topic 27 covers the exact theory behind robot decision-making, in three parts. (1) Dynamic programming and RL on finite MDPs: Bellman operators as sup-norm contractions, policy evaluation and improvement, value and policy iteration, expected TD(0), greedy policies built from approximate values. It also covers the planning-and-learning side of simulation: the simulation lemma with sim-to-real transfer (how a simulator's model error changes values and the real-world loss of a policy that is optimal in the simulator), and Monte-Carlo rollout evaluation as an exact expectation over the simulator's path law. (2) Optimal and safe control in discrete time: scalar LQR through the Riccati recursion, discrete control barrier functions, a braking-distance shield, interval reachability of monotone systems. (3) Task and motion planning: behavior-tree algebra, STRIPS with delete relaxation, consistent heuristics for A*, BFS completeness on a finite configuration space, and the safety of what sampling planners output (RRT tree paths, with the edge checker as an abstract sound hypothesis). Boundaries: Lyapunov, PID, EDF and saturation are topic 20. Generic Banach fixed points (H047), Jacobi (H071) and E107 belong to topics 05 and 07; here ContractingWith is used only on Bellman/TD operators. IBP's center/radius boxes are topic 17, while here intervals propagate through monotone dynamics over time. Auctions and randomized algorithms are topic 19, which has no bandits, so UCB1 is here; Hoeffding itself is H057. Physics simulation (integrators, collisions, fixed-timestep loops) and estimation/kinematics (Kalman, HMM filters, SE(3)) belong to topics 28 and 26, not here. There are no probabilistic-completeness or asymptotic-optimality results for RRT or PRM.

**Libraries and features:** Mathlib only (`import Mathlib`, tag `mathlib`), no physlib. API groups: ContractingWith / fixedPoint / fixedPoint_isFixedPt / fixedPoint_unique / tendsto_iterate_fixedPoint, LipschitzWith.of_dist_le_mul, LipschitzWith.iterate, Function.IsFixedPt.iterate, NNReal. Sup norm on `S → ℝ`: norm_le_pi_norm, pi_norm_le_iff_of_nonneg, dist_eq_norm, Real.norm_eq_abs. Finset.sup' over `univ`: le_sup', sup'_le, exists_mem_eq_sup', Finset.sup'_add (stated as `s.sup' H f + a = s.sup' H (fun i => f i + a)`), Fin.univ_succ for a concrete Fin 2. Finset sums: sum_le_sum, abs_sum_le_sum_abs, sum_add_distrib, mul_sum, sum_mul, Fin.sum_univ_two. Path sums over `Fin H → S`: Fin.consEquiv, Fintype.sum_equiv, Fintype.sum_prod_type', Fin.cons_zero, Fin.tail_cons. Finite.exists_min. Fintype.card_le_of_injective for policy spaces. BFS layers: Finset.biUnion, card_lt_card, card_le_univ. Relation.ReflTransGen (head / tail / head_induction_on). STRIPS: List.foldlM and List.foldlM_cons in Option. RRT paths: List.IsChain (List.Chain' is deprecated), isChain_append, IsChain.imp, head?_append, getLast?_append, List.getD_append. UCB1: Real.log / Real.sqrt (log_le_log, lt_sqrt, sqrt_lt', sq_sqrt). Matrix.mulVec for positive linear systems. Behavior trees: mutual structural recursion over a nested inductive (BT with List children). `decide` on concrete Finset/Fin computations.

**Modeling rules** (every problem in this topic states these):

- Time is discrete (k : ℕ). The only continuous objects are real-valued states. No floats anywhere: values, costs, positions and probabilities are in ℝ, with rationals appearing as numerals.
- A finite MDP is the frozen `structure MDP (S A : Type) [Fintype S]` with fields P : S → A → S → ℝ, R : S → A → ℝ, γ : ℝ and the proof fields P_nonneg, P_sum (∑ s', P s a s' = 1), γ_nonneg and γ_lt_one. Action sets carry [Fintype A] [Nonempty A]. Three definitions are frozen once, in the first warm-up, and reused byte for byte: `qval M V s a := R s a + γ * ∑ s', P s a s' * V s'`, `evalOp M π V s := qval M V s (π s)` (π : S → A is a deterministic stationary policy) and `bellman M V s := univ.sup' univ_nonempty (qval M V s)`. The contraction constant is `γNN M : NNReal := ⟨M.γ, M.γ_nonneg⟩`.
- Value functions are `S → ℝ` with Mathlib's sup norm, and V ≤ W is the pointwise Pi order. A policy's value is never defined by an infinite sum. It is any V with evalOp M π V = V, which is unique by the evaluation medium. Problems about several policies quantify over a family `Vof : (S → A) → S → ℝ` that satisfies these equations, the same way topic 19 models Las Vegas loops by fixed-point equations.
- Simulation is modeled exactly. A simulator is a second MDP M' that shares R and γ with the real M and is ε-close in L1 per (s, a). A simulated rollout is the exact path law over `Fin H → S`, a product of kernel entries defined by frozen recursion (pathProb, pathRet). Monte-Carlo statements are about the expectation under this law, never about samples or a law of large numbers.
- RL operators are exact expectations over the finite kernel, and sampled TD/Q-learning appears only as its expected update. A bandit's random rewards are replaced by a frozen 'good event' hypothesis that bounds the estimates by the confidence radius, which makes the regret statement deterministic. The concentration step is out of scope, and the GOAL says so.
- Control: the scalar plant is x_{k+1} = a x_k + b u_k with stage cost q x² + r u², where 0 < r, 0 ≤ q and the terminal weight satisfies 0 ≤ qf. `riccati a b q r p := q + a²p − (abp)²/(r + b²p)` and `gain a b r p := abp/(r + b²p)` are frozen and shared by the medium and the hard.
- Safety: a barrier certificate is h : X → ℝ with the discrete CBF condition h(x_{k+1}) ≥ (1 − α) h(x_k), where 0 ≤ α ≤ 1. Safety is a ∀ k statement over an explicitly defined run driven by an arbitrary nominal input sequence ℕ → ℝ. The braking model uses exact constant-acceleration kinematics over one step dt > 0, including the 'stops inside the step' branch, all frozen in `kin`.
- Geometry is 2-D over ℝ × ℝ, with one explicit componentwise `lerp p q t := ((1−t)p.1 + t q.1, (1−t)p.2 + t q.2)`, used by the RRT hard (no smul version). Free space and the edge checker are abstract predicates. Sampling planners are nondeterministic Step relations in which any sample and any parent may be chosen. Only the safety of their output is proved, never completeness or optimality.
- Planning graphs and state spaces are finite types with [Fintype] [DecidableEq]. Reachability is Relation.ReflTransGen of the successor relation. STRIPS states are Finset F over a fluent type (named `Fluent`, never `Fact`, which clashes with core). Actions are the frozen `structure Act F := (pre add del : Finset F)` with `apply` returning Option, and plans run with List.foldlM. Concrete domains (a pick-and-place gripper, a 4×4 grid with a wall) are checked by decide, never native_decide.
- Behavior trees are the frozen nested inductive BT W (cond, act, seq (List), fb (List), inv) with a 3-valued Status (success, failure, running). `tick` is stateless and reactive (every tick restarts at the first child) and is defined by mutual structural recursion with tickSeq/tickFb. Memory nodes and blackboard writes are out of scope.
- Every spec region sits inside `namespace <ID>`, and no ID appears in spec text. A statement that would be false on an empty state space carries [Nonempty S] or a nonnegativity hypothesis explicitly.

| ID | Title | Tier | Time | Was |
|---|---|---|---|---|
| E187 | One Bellman backup on a two-state docking MDP | easy | 2-3 min |  |
| E188 | The sup norm on value functions | easy | 2 min |  |
| E189 | Ticking a behavior tree | easy | 2 min |  |
| M382 | Policy evaluation is a γ-contraction with a unique value | medium | 15-20 min |  |
| M383 | Blackwell's conditions make the Bellman optimality operator a contraction | medium | 15-20 min |  |
| M384 | The policy improvement theorem | medium | 15-20 min |  |
| M385 | Expected TD(0) is a damped Bellman iteration that converges to V^π | medium | 15-20 min |  |
| M386 | The simulation lemma and sim-to-real transfer | medium | 15-20 min |  |
| M387 | Acting greedily on an approximate value function (Singh–Yee bound) | medium | 15-20 min |  |
| M388 | Scalar LQR, one step: completing the square gives the Riccati update | medium | 15-20 min |  |
| M389 | A discrete control barrier function keeps a robot off the wall | medium | 15-20 min |  |
| M390 | A braking-distance shield for a double integrator | medium | 15-20 min |  |
| M391 | Interval reachability over-approximates a monotone system | medium | 15-20 min |  |
| M392 | Behavior-tree algebra: flattening, De Morgan, and a fallback that cannot fail | medium | 15 min |  |
| M393 | STRIPS planning: plans run, and the delete relaxation over-approximates | medium | 10-15 min |  |
| M394 | A* with a consistent heuristic is Dijkstra on reduced costs | medium | 10-15 min |  |
| H223 | Simulated rollouts: Monte-Carlo evaluation is unbiased for the truncated value | hard | 45-75 min |  |
| H224 | Value iteration converges, and its greedy policy is optimal | hard | 1-1.5 h |  |
| H225 | Policy iteration terminates with an optimal policy | hard | 1.5-2 h |  |
| H226 | UCB1 with two arms: logarithmic pulls of the bad arm on the good event | hard | 45-75 min |  |
| H227 | Finite-horizon scalar LQR: the Riccati recursion is the optimal cost | hard | 1-1.5 h |  |
| H228 | BFS layers decide reachability in a finite configuration space | hard | 1-1.5 h |  |
| H229 | Every path an RRT tree returns is collision-free | hard | 1-1.5 h |  |

#### E187 · One Bellman backup on a two-state docking MDP

`docking_mdp_bellman_backup` · easy · 2-3 min

- **Spec:** Freeze the topic's MDP structure, qval, evalOp and bellman, and the concrete `dock : MDP (Fin 2) (Fin 2)` with γ = 1/2. State 0 is undocked; state 1 is docked, absorbing, with reward 2. At state 0, action 0 waits (reward 0, stays at 0), and action 1 tries to dock (reward −1, reaches state 1 with probability 3/4). Prove `dock_q : qval dock ![0, 4] 0 1 = 1/2` and `dock_backup : bellman dock ![0, 4] 0 = 1/2`: from V = (0, 4), the backup at the undocked state picks 'dock'.
- **Constructs:** MDP structure with proof fields, qval / bellman as Finset.sup' over univ, Fin.univ_succ, Fin.sum_univ_two, norm_num
- **Notes:** Introduces the frozen MDP vocabulary that every RL problem in the topic uses. Probed: `simp only [bellman, Fin.univ_succ]; norm_num [qval, dock, Fin.sum_univ_two]` closes it. The card should show the Fin.univ_succ trick for sup' over Fin 2 (Fin.sup'_univ_eq_sup' does not exist). The proof fields of dock are built with fin_cases <;> norm_num [Fin.sum_univ_two].

#### E188 · The sup norm on value functions

`sup_norm_of_value_functions` · easy · 2 min

- **Spec:** For V W : S → ℝ over a Fintype S, prove `coord_le : |V s - W s| ≤ ‖V - W‖` and `norm_le_of_coord : 0 ≤ c → (∀ s, |V s| ≤ c) → ‖V‖ ≤ c`. These are the two directions of 'the Pi norm is the max over states', which every contraction proof in the topic uses.
- **Constructs:** norm_le_pi_norm, pi_norm_le_iff_of_nonneg, Real.norm_eq_abs, Pi.sub_apply
- **Notes:** One-liners are expected for an easy: `simpa [Real.norm_eq_abs] using norm_le_pi_norm (V - W) s` (re-probed) and `(pi_norm_le_iff_of_nonneg hc).mpr (by simpa [Real.norm_eq_abs] using h)`. Trap: norm_le_pi_norm states ‖f i‖ ≤ ‖f‖, so the absolute value appears only after rewriting with Real.norm_eq_abs.

#### E189 · Ticking a behavior tree

`behavior_tree_tick` · easy · 2 min

- **Spec:** Freeze Status (success/failure/running), Status.invert, the nested inductive BT W (cond, act, seq, fb over List children, inv), and the mutual tick/tickSeq/tickFb (seq returns the first non-success child status, fb the first non-failure one; empty seq succeeds and empty fb fails). Also freeze the battery-aware pick tree `task := fb [seq [lowBattery, recharge], seq [inv lowBattery, grasp]]` over `World := {holding atShelf : Bool, battery : ℕ}` with lowBattery := cond (battery < 20), recharge := act (fun _ => .running) and grasp := act (fun w => if w.atShelf then .success else .running). Prove `tick task ⟨false, true, 50⟩ = .success` and `tick task ⟨false, true, 10⟩ = .running` (low battery sends the robot to recharge).
- **Constructs:** nested inductive with List children, mutual structural recursion, decide / rfl on a concrete evaluation
- **Notes:** Freezes the BT definitions that the BT-laws medium reuses byte for byte. Both facts close by `decide` (re-probed) and by `rfl`. The card should ask the learner to predict each status before running decide.

#### M382 · Policy evaluation is a γ-contraction with a unique value

`policy_evaluation_unique_value` · medium · 15-20 min

- **Spec:** For a finite MDP M and a deterministic policy π, prove: (a) `ContractingWith (γNN M) (evalOp M π)` in the sup norm; (b) `∃! V, evalOp M π V = V`; (c) if 0 ≤ Rmax and ∀ s a, |M.R s a| ≤ Rmax, then every V with evalOp M π V = V satisfies ‖V‖ ≤ Rmax / (1 - M.γ).
- **Constructs:** ContractingWith, LipschitzWith.of_dist_le_mul, dist_eq_norm, pi_norm_le_iff_of_nonneg, Finset.abs_sum_le_sum_abs, ContractingWith.fixedPoint / fixedPoint_isFixedPt / fixedPoint_unique
- **Notes:** FIXED: the draft's (c) lacked 0 ≤ Rmax and is false on an empty state space (counterexample compiled with S = Empty, Rmax = −1). Different from E107/H047/H071: the contraction comes from P being a stochastic kernel (∑ P = 1, P ≥ 0), not from a scalar map or diagonal dominance. Key step: |∑ P (V − W)| ≤ ∑ P |V − W| ≤ ‖V − W‖. (b) is three lines of Banach API (probed). (c) uses the fixed-point equation: ‖V‖ ≤ Rmax + γ‖V‖. Bounded automation and try? fail on (a).

#### M383 · Blackwell's conditions make the Bellman optimality operator a contraction

`blackwell_bellman_contraction` · medium · 15-20 min

- **Spec:** Prove three facts, the third from the first two alone. Monotonicity: `V ≤ W → bellman M V ≤ bellman M W`. Discounting of constants: `bellman M (fun s => V s + c) = fun s => bellman M V s + M.γ * c`. Contraction: `‖bellman M V - bellman M W‖ ≤ M.γ * ‖V - W‖`.
- **Constructs:** Finset.sup'_le, Finset.le_sup', Finset.sup'_add (right to left), gcongr on sums, V ≤ W + ‖V − W‖ pointwise, Pi order
- **Notes:** Teaches Blackwell's argument: with c = ‖V − W‖, V ≤ W + c gives bellman V ≤ bellman W + γc, and symmetrically. This is a different technique from the direct sum bound in the evaluation medium. Probed: monotonicity by sup'_le + le_sup' + gcongr. For the shift, Finset.sup'_add reads `s.sup' H f + a = s.sup' H (fun i => f i + a)`, so rewrite with ← (Finset.sup'_add_const does NOT exist). Bounded automation and try? fail on both lemmas.

#### M384 · The policy improvement theorem

`policy_improvement_theorem` · medium · 15-20 min

- **Spec:** With [Nonempty S], let evalOp M π V = V and evalOp M π' V' = V', and suppose π' is at least as good as π one step ahead under V: ∀ s, qval M V s (π s) ≤ qval M V s (π' s). Prove V ≤ V' pointwise.
- **Constructs:** Finite.exists_min (the worst state of V' − V), unfolding the fixed-point equations, Finset.sum_le_sum, ← Finset.sum_mul with P_sum, nlinarith with γ < 1
- **Notes:** A full 25-line proof compiled (draft pi.lean). Let d = min_s (V' − V)(s). Then V' − V ≥ γ·P'(V' − V) ≥ γd everywhere, so d ≥ γd and d ≥ 0. No limits are needed. grind/aesop/simp_all fail (re-probed). This is also the step a rollout planner relies on: one greedy step against a simulated policy's value never hurts.

#### M385 · Expected TD(0) is a damped Bellman iteration that converges to V^π

`expected_td0_converges` · medium · 15-20 min

- **Spec:** Freeze `tdStep M π η V s := V s + η * (evalOp M π V s - V s)`, the expected TD(0) update with step size η. Prove three facts. (a) For η ≠ 0, `tdStep M π η V = V ↔ evalOp M π V = V`. (b) For 0 < η ≤ 1, ‖tdStep M π η V - tdStep M π η W‖ ≤ (1 - η * (1 - M.γ)) * ‖V - W‖. (c) For 0 < η ≤ 1, if evalOp M π Vπ = Vπ, then for every V0, `Tendsto (fun k => (tdStep M π η)^[k] V0) atTop (𝓝 Vπ)`.
- **Constructs:** funext with mul_eq_zero, splitting tdStep into (1−η)(V−W) + η(Tπ V − Tπ W), pi_norm_le_iff_of_nonneg, triangle inequality, ContractingWith with a custom NNReal constant, tendsto_iterate_fixedPoint plus fixedPoint_unique
- **Notes:** RESHAPED: (a) closes by `simp [funext_iff, tdStep, hη, sub_eq_zero]` (probed), so the draft's medium was two-thirds trivial. (c) now carries the actual claim, that expected TD(0) converges to V^π. Solution path: (b) gives ContractingWith ⟨1 − η(1−γ), _⟩, and its fixed point is Vπ by (a) and uniqueness. The stochastic-approximation convergence of sampled TD is out of scope (modeling rule).

#### M386 · The simulation lemma and sim-to-real transfer

`simulation_lemma_sim_to_real` · medium · 15-20 min

- **Spec:** Let M (the real system) and M' (the simulator) share rewards and discount (hR : M.R = M'.R, hγ : M.γ = M'.γ), and let their kernels be ε-close in L1: ∀ s a, ∑ s', |M.P s a s' - M'.P s a s'| ≤ ε. (a) Simulation lemma: if evalOp M π V = V and evalOp M' π V' = V', then ‖V - V'‖ ≤ M.γ * ε * ‖V‖ / (1 - M.γ). (b) Sim-to-real: let Vr, Vs : (S → A) → S → ℝ be the value families of M and M' (∀ π, evalOp M π (Vr π) = Vr π and evalOp M' π (Vs π) = Vs π). If π' is optimal in the simulator (∀ π, Vs π ≤ Vs π'), then for every π and s, Vr π s - Vr π' s ≤ M.γ * ε * (‖Vr π‖ + ‖Vr π'‖) / (1 - M.γ).
- **Constructs:** V − V' = γ(P − P')V + γP'(V − V'), Finset.abs_sum_le_sum_abs, coordinate bound by ‖V‖, pi_norm_le_iff_of_nonneg, div_le_iff₀ / le_div_iff₀, a three-term decomposition through the simulator
- **Notes:** EXTENDED with a sim-to-real corollary: (b) is the real reason the simulation lemma matters. A policy trained to optimality in an ε-accurate simulator loses at most γε(‖V^π‖ + ‖V^π'‖)/(1−γ) in the real system. (b) compiles from (a) in about 12 lines (probed, rev/r_s2r.lean). Trap in (a): rewrite M'.γ with hγ before factoring the P' term. try? fails on (a) (re-probed). [Nonempty S] is not needed.

#### M387 · Acting greedily on an approximate value function (Singh–Yee bound)

`greedy_from_approximate_values` · medium · 15-20 min

- **Spec:** Assume, as a frozen hypothesis, the Bellman contraction `hT : ∀ V W, ‖bellman M V - bellman M W‖ ≤ M.γ * ‖V - W‖`. Let bellman M Vs = Vs and ‖V - Vs‖ ≤ ε. Let π be greedy for V (∀ s, qval M V s (π s) = bellman M V s), and let evalOp M π Vπ = Vπ. Prove ‖Vs - Vπ‖ ≤ 2 * M.γ * ε / (1 - M.γ).
- **Constructs:** the decomposition Vs − Vπ = (T Vs − T V) + (Tπ V − Tπ Vs) + (Tπ Vs − Tπ Vπ), a Lipschitz helper for evalOp, sup-norm triangle inequality, solving ‖x‖ ≤ a + γ‖x‖
- **Notes:** This is the guarantee behind acting on a learned or simulated value: how much greedy control loses when V is only ε-accurate. hT is a true statement (the Blackwell medium proves it), so the hypothesis is not vacuous. The GOAL should say the hypothesis is a theorem proved elsewhere, in the same spirit as the GPU reduction lemma rule. Tier-checked now: try? fails (rev/r_tier.lean).

#### M388 · Scalar LQR, one step: completing the square gives the Riccati update

`lqr_one_step_completing_square` · medium · 15-20 min

- **Spec:** With the frozen riccati and gain, for 0 < r and 0 ≤ p prove four facts. (a) The identity q x² + r u² + p (a x + b u)² = riccati a b q r p · x² + (r + b² p)(u + gain a b r p · x)². (b) The lower bound riccati a b q r p · x² ≤ q x² + r u² + p (a x + b u)² for every u. (c) Uniqueness: equality forces u = −gain a b r p · x. (d) 0 ≤ q → 0 ≤ riccati a b q r p.
- **Constructs:** field_simp with a positivity side condition, ring, nlinarith with sq_nonneg, mul_eq_zero / pow_eq_zero_iff, riccati rewritten as q + a² p r/(r + b² p)
- **Notes:** Re-probed: (a) by `have : 0 < r + b^2*p := by positivity; unfold riccati gain; field_simp; ring`. unfold+nlinarith, simp+nlinarith and grind fail on (b), and unfold+positivity/nlinarith and grind fail on (d). (d) is the invariant the finite-horizon hard needs. This is not Lyapunov theory (topic 20) but the dynamic-programming minimization of one stage.

#### M389 · A discrete control barrier function keeps a robot off the wall

`cbf_safety_filter` · medium · 15-20 min

- **Spec:** (a) Generic: for h : X → ℝ, 0 ≤ α ≤ 1 and a run x : ℕ → X with ∀ k, (1 − α) h(x k) ≤ h(x (k+1)) and 0 ≤ h(x 0), prove ∀ k, (1 − α)^k h(x 0) ≤ h(x k) ∧ 0 ≤ h(x k). (b) Instance: a 1-D single integrator x_{k+1} = x_k + u_k dt (dt > 0) with a wall at d and the safety filter `filt x unom := min unom (α (d − x)/dt)`. Prove that for every nominal sequence unom : ℕ → ℝ and every x0 ≤ d, the filtered run stays ≤ d, by instantiating (a) with h x = d − x. (c) Minimal intervention: unom ≤ α (d − x)/dt → filt x unom = unom.
- **Constructs:** induction on k with pow_succ, mul_le_mul_of_nonneg_left, min_le_right, division and multiplication cancellation with dt > 0, instantiating a generic lemma
- **Notes:** The discrete CBF forward-invariance theorem and the min-norm safety filter in their simplest form. This is not topic 20: there is no Lyapunov decrease or stability, only invariance of a superlevel set. grind/aesop/simp_all fail on (a) (re-probed).

#### M390 · A braking-distance shield for a double integrator

`braking_distance_shield` · medium · 15-20 min

- **Spec:** Freeze `kin dt s a`, the exact constant-acceleration motion of PV = (p, v) over one step: if v + a dt ≥ 0, the result is (p + v dt + a dt²/2, v + a dt); otherwise it is (p − v²/(2a), 0). Freeze `Safe o b s := 0 ≤ v ∧ p + v²/(2b) ≤ o` and `shield s anom := if Safe (kin dt s anom) then anom else −b` (classical decidability). For b > 0 and dt > 0 prove four facts. (a) Full braking preserves Safe. (b) Safe s → Safe (kin dt s (shield s anom)) for every proposed anom. (c) For any nominal acceleration sequence, a shielded run from a Safe state never passes the obstacle (∀ k, p_k ≤ o). (d) A position-only check is not enough: with o = 0, b = 1, dt = 1, the state (0, 2) has p ≤ o, yet full braking gives p' = 3/2 > o.
- **Constructs:** split_ifs on the kinematics branch, field_simp; ring for the conserved quantity p + v²/(2b) under braking, induction over the run, a concrete counterexample by norm_num
- **Notes:** Probed (draft): brake_preserves via unfold, split_ifs, field_simp; ring (use rw [this], since simpa normalizes −b·dt² differently). Different lesson from the CBF medium: the barrier must contain momentum (v²/2b), and exact kinematics has a 'stopped mid-step' branch. Part (d) makes that point (hand-checked: v − b·dt = 1 ≥ 0, so p' = 2 − 1/2). try? fails on (a).

#### M391 · Interval reachability over-approximates a monotone system

`interval_reachability_monotone` · medium · 15-20 min

- **Spec:** Let f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ) be monotone in both arguments (x ≤ x' → w ≤ w' → f x w ≤ f x' w'), let the disturbances satisfy wl ≤ w k ≤ wu, and let x (k+1) = f (x k) (w k) with l ≤ x 0 ≤ u. With the frozen boxIter f w k c := (fun c => f c w)^[k] c, prove ∀ k, boxIter f wl k l ≤ x k ∧ x k ≤ boxIter f wu k u. Also prove that (x, w) ↦ A *ᵥ x + B *ᵥ w is monotone in both arguments whenever every entry of A and B is ≥ 0 (positive linear systems, e.g. the discretized double integrator A = !![1,1;0,1], B = !![0;1]).
- **Constructs:** induction on k with Function.iterate_succ_apply', Pi order (Pi.le_def), Matrix.mulVec as a sum, Finset.sum_le_sum with mul_le_mul_of_nonneg_left
- **Notes:** Distinct from topic 17's IBP (an affine center/radius box over one network pass). The lesson is that monotone dynamics carry box corners to box corners over time under bounded disturbance, which is the core of monotone reachability tools. The draft's 'under nonnegative coordinates' was wrong: nonnegative entries give monotonicity on all of ℝⁿ. try?, simp_all, aesop and grind fail on both parts (draft).

#### M392 · Behavior-tree algebra: flattening, De Morgan, and a fallback that cannot fail

`behavior_tree_laws` · medium · 15 min

- **Spec:** Reuse the frozen BT definitions from the warm-up. For all W, lists and worlds w, prove: (a) flattening, tick (.seq (l₁ ++ l₂)) w = tick (.seq [.seq l₁, .seq l₂]) w; (b) De Morgan, tick (.inv (.seq l)) w = tick (.fb (l.map .inv)) w; (c) if ∀ w, tick t w ≠ .failure, then tick (.fb (l ++ [t])) w ≠ .failure (a fallback that ends in a never-failing recovery never fails).
- **Constructs:** induction on List with the mutual tickSeq/tickFb equations, `cases h : tick t w` on Status, simp only [tick, tickSeq, tickFb] at *
- **Notes:** Re-probed: each part compiles in about 6 lines by induction + simp only on the tick equations + `cases h : tick t w <;> simp_all`; no separate append helper is needed. One-shot `induction l₁ <;> simp_all [tick, tickSeq]` fails on (a), leaving a nested match. Time lowered to 15 min. Binary associativity and identity laws alone would be easy-tier (closed by cases), which is why the n-ary list forms are frozen. (b) holds in the 3-valued semantics because inv fixes running (checked by hand).

#### M393 · STRIPS planning: plans run, and the delete relaxation over-approximates

`strips_delete_relaxation` · medium · 10-15 min

- **Spec:** Freeze Act F (pre/add/del : Finset F); apply, which returns some ((s \ del) ∪ add) if pre ⊆ s and none otherwise; runPlan via List.foldlM in Option; and relax (del := ∅). Prove three things. (a) relax_sound: runPlan plan s = some t → s ⊆ s' → ∃ t', runPlan (plan.map relax) s' = some t' ∧ t ⊆ t'. (b) The pruning corollary: if no relaxed plan from s0 reaches a state ⊇ goal, then no real plan does. (c) On a frozen pick-and-place gripper domain over `inductive Fluent` (atA, atB, holding, handEmpty, objAtA, objAtB) with pick := ⟨{atA, handEmpty, objAtA}, {holding}, {handEmpty, objAtA}⟩, moveAB := ⟨{atA}, {atB}, {atA}⟩ and place := ⟨{atB, holding}, {objAtB, handEmpty}, {holding}⟩, [pick, moveAB, place] takes {atA, handEmpty, objAtA} to {atB, handEmpty, objAtB}, and [moveAB, pick] is inapplicable (none).
- **Constructs:** List.foldlM_cons and Option bind, induction on the plan generalizing the state, split_ifs, Finset subset reasoning with mem_sdiff / mem_union, decide on a concrete domain
- **Notes:** Re-probed: (a) compiles by induction with split_ifs and `simp only [bind]` (Option.some_bind does NOT exist), and both instances of (c) pass by decide. The fluent type is named Fluent, not Fact (which clashes with core). Teaches why h_add/h_FF-style relaxed heuristics can prune dead ends soundly. Time lowered: (b) is one line and (c) is decide.

#### M394 · A* with a consistent heuristic is Dijkstra on reduced costs

`consistent_heuristic_reduced_costs` · medium · 10-15 min

- **Spec:** Freeze pathCost c over vertex lists (the sum of c x y over consecutive pairs; 0 for lists of length ≤ 1). For a heuristic h : V → ℝ prove four facts. (a) Telescoping: pathCost (fun x y => c x y - h x + h y) (u :: rest) = pathCost c (u :: rest) - h u + h ((u :: rest).getLast _). (b) If h is consistent (∀ x y, h x ≤ c x y + h y), every reduced cost is ≥ 0. (c) Admissibility: a consistent h with h g = 0 satisfies h u ≤ pathCost c (u :: rest) whenever (u :: rest).getLast _ = g. (d) For two vertex lists with the same first and last vertices, comparing their c-costs is equivalent to comparing their reduced costs.
- **Constructs:** recursion on x :: y :: rest, induction on rest generalizing u, List.getLast_cons, linarith
- **Notes:** The full A* run with a priority queue is not modeled: it is too long for a medium, and its label-setting proof is a Dijkstra proof. This problem gives the reason A* is optimal with a consistent heuristic: it is Dijkstra on nonnegative reduced costs, which preserve path order. try? fails on (a) and (c) (draft). Non-edges are modeled by a large c, and the card says so.

#### H223 · Simulated rollouts: Monte-Carlo evaluation is unbiased for the truncated value

`monte_carlo_rollouts_unbiased` · hard · 45-75 min

- **Spec:** Freeze the simulator's H-step path law by recursion on H over paths x : Fin H → S. pathProb M π 0 s x = 1 and pathProb M π (H+1) s x = M.P s (π s) (x 0) * pathProb M π H (x 0) (Fin.tail x). pathRet M π 0 s x = 0 and pathRet M π (H+1) s x = M.R s (π s) + M.γ * pathRet M π H (x 0) (Fin.tail x). Then rolloutValue M π H s := ∑ x, pathProb M π H s x * pathRet M π H s x. Prove: (a) the path law is a distribution, ∀ H s x, 0 ≤ pathProb M π H s x, and ∑ x, pathProb M π H s x = 1; (b) the expected H-step rollout return equals H steps of policy evaluation from 0: rolloutValue M π H = (evalOp M π)^[H] 0; (c) truncation error: if evalOp M π V = V, then ∀ H s, |rolloutValue M π H s - V s| ≤ M.γ ^ H * ‖V‖.
- **Constructs:** sums over function spaces split by Fin.consEquiv (Fintype.sum_equiv, Fintype.sum_prod_type'), Fin.cons_zero / Fin.tail_cons, induction on the horizon generalizing the start state, Finset.mul_sum with P_sum, Function.iterate_succ_apply', LipschitzWith.iterate with Function.IsFixedPt.iterate
- **Milestones:**
  1. sum_cons_split : ∑ x : Fin (H+1) → S, f x = ∑ s, ∑ y : Fin H → S, f (Fin.cons s y)
  2. prob_sum : ∑ x, pathProb M π H s x = 1 (induction on H generalizing s)
  3. rollout_succ : rolloutValue M π (H+1) s = M.R s (π s) + M.γ * ∑ s', M.P s (π s) s' * rolloutValue M π H s'
  4. evalOp_lipschitz : LipschitzWith (γNN M) (evalOp M π)
- **Notes:** NEW: it connects simulation (expectation over simulated trajectories) to dynamic programming. It is an exact-expectation statement, as the modeling rules require. Solution path in one line: split path sums with Fin.consEquiv, then use induction on H for (a) and (b) (prob_sum feeds rollout_succ), and for (c) apply evalOp's Lipschitz bound H times from 0 against the fixed point V. Probed (rev/r_roll.lean): sum_cons_split, prob_sum and rollout_eq compile in about 30 lines, and grind/aesop/simp_all fail on (b). Distinct from value iteration: the new content is path-space sums, not operator contraction.

#### H224 · Value iteration converges, and its greedy policy is optimal

`value_iteration_converges` · hard · 1-1.5 h

- **Spec:** With [Nonempty S], prove the conjunction of five facts. ContractingWith (γNN M) (bellman M). ∃! Vs, bellman M Vs = Vs. For every such Vs, all V0 and all k, ‖(bellman M)^[k] V0 − Vs‖ ≤ M.γ^k ‖V0 − Vs‖. Every policy value is dominated: evalOp M π W = W → W ≤ Vs. The optimum is attained by a stationary deterministic policy: ∃ π, evalOp M π Vs = Vs.
- **Constructs:** ContractingWith from a Lipschitz bound, the Banach API (fixedPoint, fixedPoint_unique), LipschitzWith.iterate with IsFixedPt.iterate for the rate, the min-gap argument for domination, Finset.exists_mem_eq_sup' with choice for the greedy policy
- **Milestones:**
  1. bellman_lipschitz : ∀ V W, ‖bellman M V − bellman M W‖ ≤ M.γ * ‖V − W‖ (via |sup' f − sup' g| ≤ sup' |f − g|, or Blackwell)
  2. eval_le_bellman : evalOp M π V ≤ bellman M V (pointwise, by le_sup')
  3. dominated : bellman M Vs = Vs → evalOp M π W = W → W ≤ Vs (min of Vs − W, as in policy improvement)
  4. greedy_exists : ∃ π, ∀ s, qval M V s (π s) = bellman M V s
- **Notes:** Solution path in one line: Lipschitz bound → ContractingWith → Banach for ∃!; the rate from LipschitzWith.iterate and IsFixedPt.iterate (no induction needed, so the draft's vi_step milestone was dropped); domination by the min-gap argument with eval_le_bellman; attainment by choosing a maximizer per state. Milestone 1 overlaps the Blackwell medium, which is acceptable: the hard's new content is domination and attainment. The statement elaborates, and simp_all/aesop/grind do not close it. Run a per-conjunct try? with maxHeartbeats before freezing.

#### H225 · Policy iteration terminates with an optimal policy

`policy_iteration_terminates` · hard · 1.5-2 h

- **Spec:** With [Nonempty S] [DecidableEq S], let Vof : (S → A) → S → ℝ satisfy ∀ π, evalOp M π (Vof π) = Vof π. Let improve be greedy for Vof π (∀ π s a, qval M (Vof π) s a ≤ qval M (Vof π) s (improve π s)), and let it keep the current action unless that action is strictly beaten (qval at improve π s ≤ qval at π s → improve π s = π s). Prove that for every π0 there is k ≤ Fintype.card (S → A) with improve (improve^[k] π0) = improve^[k] π0, bellman M (Vof π_k) = Vof π_k, and ∀ π', Vof π' ≤ Vof π_k, where π_k := improve^[k] π0.
- **Constructs:** policy improvement re-proved as a lemma, strictness from the tie-keeping rule, strict monotonicity of values along the iterates, pigeonhole via Fintype.card_le_of_injective on Fin (card + 1) → (S → A), Finset.sup' evaluated at a stable greedy policy
- **Milestones:**
  1. improve_mono : Vof π ≤ Vof (improve π) (policy improvement)
  2. improve_strict : improve π ≠ π → ∃ s, Vof π s < Vof (improve π) s
  3. chain_injective : (∀ i ≤ N, improve (improve^[i] π0) ≠ improve^[i] π0) → Function.Injective (fun i : Fin (N+1) => improve^[i] π0)
  4. stable_optimal : improve π = π → bellman M (Vof π) = Vof π ∧ ∀ π', Vof π' ≤ Vof π
- **Notes:** Solution path in one line: strict improvement makes the values along unstable iterates strictly increasing in the Pi order, so the iterates are pairwise distinct and the pigeonhole principle bounds the first stable k by card (S → A). At a stable π, greedy = π gives the Bellman equation, and the min-gap argument gives domination. Checked by hand: at a state where improve π s ≠ π s, tie-keeping gives a strict q-gain, and monotonicity of qval in V gives Vof π s < Vof π' s. The hypotheses are satisfiable (a classical tie-keeping selector exists; the solution file shows one). The statement elaborates, and bounded automation fails.

#### H226 · UCB1 with two arms: logarithmic pulls of the bad arm on the good event

`ucb1_good_event_regret` · hard · 45-75 min

- **Spec:** Freeze cnt pulls i t := #{s < t | pulls s = i} (pulls : ℕ → Fin 2) and bonus n t := √(2 log t / n). Freeze the rule IsUCB: pulls 0 = 0, pulls 1 = 1, and for t ≥ 2, pulls t = 0 iff est 1 t + bonus (cnt 1 t) t ≤ est 0 t + bonus (cnt 0 t) t (ties go to arm 0). Freeze the good event GoodEvent: ∀ i, ∀ t ≥ 2, |est i t − μ i| ≤ bonus (cnt i t) t. For μ 1 < μ 0 and T ≥ 2, prove (cnt pulls 1 T : ℝ) ≤ 8 log T / (μ 0 − μ 1)² + 1 and the pseudo-regret bound (μ 0 − μ 1) · cnt pulls 1 T ≤ 8 log T / (μ 0 − μ 1) + (μ 0 − μ 1).
- **Constructs:** Finset.range_add_one with filter/card to step the counts, induction on T from 2, the index inequality μ1 + 2·bonus > μ0, Real.lt_sqrt / Real.sq_sqrt to clear the square root, Real.log_le_log for monotonicity in t, div_le_iff₀
- **Milestones:**
  1. cnt_succ : cnt pulls i (t+1) = cnt pulls i t + (if pulls t = i then 1 else 0)
  2. cnt_pos : IsUCB pulls est → 2 ≤ t → 1 ≤ cnt pulls i t
  3. pull_bad_bound : IsUCB → GoodEvent → 2 ≤ t → pulls t = 1 → (cnt pulls 1 t : ℝ) < 8 * Real.log t / (μ 0 − μ 1)^2
- **Notes:** Solution path in one line: induct on T from 2 (cnt 1 2 = 1). If arm 1 is pulled at T, the good event gives Δ < 2·bonus, so cnt 1 T < 8 log T/Δ² and the bound at T+1 follows by log monotonicity; otherwise the count is unchanged. Checked by hand, including the base case 1 ≤ 8 log T/Δ² + 1. Re-probed: the statement elaborates, bounded automation fails, and GoodEvent is non-vacuous (exact estimates satisfy it). Concentration is deliberately out of the spec. Mathlib has ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun, but an adaptive-sampling union bound would push this past 2 h. The GOAL must say the theorem is the deterministic half of the standard UCB1 proof. Edge case: x/0 = 0 makes bonus 0 at count 0, which cnt_pos rules out for t ≥ 2.

#### H227 · Finite-horizon scalar LQR: the Riccati recursion is the optimal cost

`finite_horizon_scalar_lqr` · hard · 1-1.5 h

- **Spec:** Freeze Pk (Pk 0 = qf, Pk (k+1) = riccati a b q r (Pk k), indexed by time-to-go), traj a b x0 u (x_{k+1} = a x_k + b u_k) and cost N x0 u := ∑_{k<N} (q x_k² + r u_k²) + qf x_N². For 0 ≤ q, 0 < r and 0 ≤ qf, prove (a) ∀ u, Pk N · x0² ≤ cost N x0 u, and (b) ∃ u that follows the linear feedback u k = −gain a b r (Pk (N−1−k)) · traj x0 u k for all k < N and attains cost N x0 u = Pk N · x0².
- **Constructs:** induction on the horizon N generalizing x0 and u, a cost-shift lemma (peel off stage 0 and reindex the tail by k ↦ k+1), the one-step completing-the-square identity, nonnegativity of Pk by induction, building the control sequence by cases on k
- **Milestones:**
  1. Pk_nonneg : 0 ≤ Pk a b q r qf k
  2. cost_succ : cost (N+1) x0 u = q*x0^2 + r*(u 0)^2 + cost N (a*x0 + b*u 0) (fun k => u (k+1))
  3. traj_shift : traj a b x0 u (k+1) = traj a b (a*x0 + b*u 0) (fun j => u (j+1)) k
  4. one_step : q*x^2 + r*u^2 + p*(a*x + b*u)^2 = riccati a b q r p * x^2 + (r + b^2*p) * (u + gain a b r p * x)^2 (re-proved from the medium)
- **Notes:** Solution path in one line: induction on N with cost_succ. For the lower bound, apply the IH at the next state, then the one-step square with p = Pk N ≥ 0. For attainment, take u 0 = −gain(Pk N)·x0 and prepend it to the IH's sequence; the index (N+1)−1−(k+1) = N−1−k matches after the shift (checked by hand). Trap: the nat subtraction N − 1 − k is fine because k < N, and the guide should show the omega step. Infinite-horizon convergence of the Riccati map is out of scope.

#### H228 · BFS layers decide reachability in a finite configuration space

`bfs_layers_complete` · hard · 1-1.5 h

- **Spec:** Over [Fintype σ] [DecidableEq σ] with nbr : σ → Finset σ, freeze layer 0 = {s0} and layer (k+1) = layer k ∪ (layer k).biUnion nbr, with Reach := Relation.ReflTransGen (fun x y => y ∈ nbr x) s0. Prove bfs_complete : Reach nbr s0 s ↔ s ∈ layer nbr s0 (Fintype.card σ). Corollary, on a frozen 4×4 4-connected grid whose column 2 is a full wall: ¬ Reach nbr4 (0,0) (3,3), proved by rewriting with bfs_complete and running decide.
- **Constructs:** Relation.ReflTransGen induction (head/tail), layer monotonicity (subset_union_left), a stabilization lemma, strict card growth with Finset.card_lt_card and Finset.card_le_univ, decide on a concrete Finset computation
- **Milestones:**
  1. layer_mono : k ≤ j → layer nbr s0 k ⊆ layer nbr s0 j
  2. layer_sound : s ∈ layer nbr s0 k → Reach nbr s0 s
  3. layer_closed : layer nbr s0 (k+1) = layer nbr s0 k → ∀ j, layer nbr s0 (k + j) = layer nbr s0 k
  4. layer_card : layer nbr s0 (k+1) ≠ layer nbr s0 k → (layer nbr s0 k).card < (layer nbr s0 (k+1)).card, hence layer (card σ) contains every layer
- **Notes:** Solution path in one line: soundness by induction on k. For completeness, every reachable s is in some layer (induction on the ReflTransGen tail), and the layers stabilize by step card σ because each non-stable step adds an element and card ≤ card σ. Re-probed: the corollary `rw [bfs_complete]; decide` checks at the pin with default maxRecDepth (3.3 s for the whole file), and grind/aesop/simp_all fail on layer_sound. This is the completeness of grid/lattice planners. Shortest-plan extraction is left out to keep within 2 h.

#### H229 · Every path an RRT tree returns is collision-free

`rrt_tree_paths_safe` · hard · 1-1.5 h

- **Spec:** Points are ℝ × ℝ, with the shared componentwise lerp. A tree is a List Node (pt, parent index), started as [⟨start, 0⟩]. A Step appends ⟨q, i⟩ for any i < length with ok (ptOf T i) q = true, which models any sample and any nearest-neighbour choice; Built is ReflTransGen Step. Freeze pathTo T j: follow parents while parOf T j < j, by well-founded recursion on j. Assume an edge checker sound for a free-space predicate: hok : ok p q = true → ∀ t ∈ Icc 0 1, free (lerp p q t). Prove that for every built T and j < T.length: (pathTo T j).head? = some start, (pathTo T j).getLast? = some (ptOf T j), and List.IsChain (fun p q => ∀ t ∈ Set.Icc 0 1, free (lerp p q t)) (pathTo T j).
- **Constructs:** an inductive tree invariant over ReflTransGen (parent < index for j ≥ 1, the root's parent is 0, every parent edge passed ok), List.getD_append, strong induction on j along the pathTo recursion, List.IsChain lemmas (isChain_append, isChain_singleton, IsChain.imp, head?_append, getLast?_append)
- **Milestones:**
  1. inv_built : Built ok start T → TreeInv ok start T (TreeInv holds the root, parent-index and checked-edge facts; its formula is left to the learner)
  2. path_head_last : TreeInv ok start T → j < T.length → (pathTo T j).head? = some start ∧ (pathTo T j).getLast? = some (ptOf T j)
  3. path_chain_ok : TreeInv ok start T → j < T.length → List.IsChain (fun p q => ok p q = true) (pathTo T j)
- **Notes:** Proves the safety of what a sampling planner outputs, per the modeling rules; probabilistic completeness and asymptotic optimality are explicitly out. Changes from the draft: List.Chain' is deprecated at the pin, so the spec uses List.IsChain, and lerp is the componentwise one shared with the half-plane medium (the draft used smul). The getD_append_lt milestone was dropped because List.getD_append already exists. Solution path in one line: prove the tree invariant by induction on Built (old entries survive appending by List.getD_append), then strong induction on j along pathTo for head, last and chain, and finally map the ok-chain to the free-chain with hok via IsChain.imp. A concrete sound check is the → direction of the separating-axis test (lean 28, M407), and the GOAL may point to it. PRM roadmaps are the same argument on a graph, so they are not a separate problem.

**Features checked at the pin:**

| Feature | OK | Evidence |
|---|---|---|
| ContractingWith / Banach API for Bellman and TD fixed points (re-verified) | yes | #check prints ContractingWith.fixedPoint_unique : ContractingWith K f → [Nonempty α] [CompleteSpace α] → IsFixedPt f x → x = fixedPoint f hf; ContractingWith.fixedPoint_isFixedPt; ContractingWith.tendsto_iterate_fixedPoint (x) : Tendsto (fun n => f^[n] x) atTop (𝓝 (fixedPoint f hf)); LipschitzWith.iterate : LipschitzWith K f → ∀ n, LipschitzWith (K ^ n) f^[n]; Function.IsFixedPt.iterate; LipschitzWith.of_dist_le_mul (rev/r_rl.lean, rev/r_names.lean) |
| MDP structure, qval/evalOp/bellman via Finset.sup' over univ | yes | base.lean elaborates with [Fintype S] [Fintype A] [Nonempty A]: `noncomputable def bellman M V := fun s => univ.sup' univ_nonempty (qval M V s)`; γNN M : NNReal := ⟨M.γ, M.γ_nonneg⟩ |
| Concrete Fin 2 docking MDP backup (easy) | yes | draft probe: `simp only [bellman, Fin.univ_succ]; norm_num [qval, dock, Fin.sum_univ_two]` closes dock_backup. Hand check: qval at a=1 is −1 + ½(¼·0 + ¾·4) = ½ and at a=0 it is 0, so the max is ½. Fin.sup'_univ_eq_sup' does NOT exist |
| Sup-norm API on S → ℝ (re-verified) | yes | norm_le_pi_norm (f) (i) : ‖f i‖ ≤ ‖f‖; pi_norm_le_iff_of_nonneg : 0 ≤ r → (‖x‖ ≤ r ↔ ∀ i, ‖x i‖ ≤ r). `simpa [Real.norm_eq_abs] using norm_le_pi_norm (V - W) s` closes \|V s - W s\| ≤ ‖V - W‖ (fine for an easy) |
| Policy-evaluation sup bound (c) as drafted is FALSE on an empty state space | **no** | rev/r_lqr.lean compiles `¬ (∀ (M : MDP Empty Unit) π V Rmax, (∀ s a, \|M.R s a\| ≤ Rmax) → evalOp M π V = V → ‖V‖ ≤ Rmax / (1 - M.γ))` with Rmax = -1, via `have h0 : ‖(fun _ : Empty => (0:ℝ))‖ = 0 := norm_zero; norm_num [h0] at this`. Fixed by adding the hypothesis 0 ≤ Rmax |
| Finset.sup' lemmas for Blackwell / greedy | yes | Finset.sup'_add : s.sup' hs f + a = s.sup' hs (fun i => f i + a) (rewrite right to left for the shift lemma); Finset.sup'_le, Finset.le_sup', Finset.exists_mem_eq_sup' resolve. Finset.sup'_add_const does NOT exist |
| Tier honesty of the RL mediums (re-verified on the riskiest) | yes | rev/r_tier.lean with maxHeartbeats 200000: `try?` FAILS on greedy_bound (the Singh–Yee statement with hT) and on sim_lemma (39 s for the file); grind/aesop/simp_all fail on policy improvement (rev/r_rl.lean) and on sim_to_real |
| Expected TD(0) fixed-point part is simp-closable | yes | `simp [funext_iff, tdStep, hη, sub_eq_zero]` closes `tdStep M π η V = V ↔ evalOp M π V = V` under η ≠ 0 (rev/r_rl.lean). That is acceptable only as a sub-part. The medium's weight is now the contraction factor and the convergence to V^π |
| Sim-to-real transfer corollary from the simulation lemma | yes | rev/r_s2r.lean: from sim_lemma (sorried), `Vr π s - Vr π' s ≤ M.γ * ε * (‖Vr π‖ + ‖Vr π'‖) / (1 - M.γ)` under hopt : ∀ π, Vs π ≤ Vs π' compiles in about 12 lines (norm_le_pi_norm, Real.norm_eq_abs, neg_le_abs, le_abs_self, linarith) |
| Monte-Carlo rollout path law over Fin H → S (new hard) | yes | rev/r_roll.lean compiles: sum_cons_split `∑ x, f x = ∑ s, ∑ y : Fin H → S, f (Fin.cons s y)` by `rw [← Fintype.sum_prod_type']; exact Fintype.sum_equiv (Fin.consEquiv (fun _ => S)).symm _ _ (fun x => by simp [Fin.consEquiv])`. prob_sum (∑ x, pathProb M π H s x = 1) and rollout_eq (rolloutValue M π H = (evalOp M π)^[H] 0) are proved by induction on H with Fin.cons_zero, Fin.tail_cons, ← Finset.mul_sum, M.P_sum and Function.iterate_succ_apply'. grind/aesop/simp_all fail on rollout_eq. Equiv.piFinSucc does NOT exist |
| Behavior tree nested inductive, mutual tick, decide, and the laws (re-verified) | yes | rev/r_bt.lean: the `tick task ... = .success/.running` examples pass by decide. inv_seq, fb_never_fails and seq_flat each compile by `induction l` + `simp only [tick, tickSeq, tickFb, ...] at *` + `cases h : tick t w <;> simp_all` (about 6 lines each, with no separate tickSeq-append helper needed). One-shot `induction l₁ <;> simp_all [tick, tickSeq]` FAILS on flattening, because a nested match remains |
| LQR one-step completing the square (re-verified) | yes | `have : 0 < r + b^2*p := by positivity; unfold riccati gain; field_simp; ring` proves the identity. `unfold riccati; nlinarith`, `simp [riccati]; nlinarith` and grind all FAIL on the lower bound, and `unfold riccati; positivity`/nlinarith/grind FAIL on 0 ≤ riccati (rev/r_lqr.lean) |
| CBF forward invariance resists automation | yes | rev/r_misc.lean: grind / aesop / simp_all fail on cbf_invariant; the residual goals are (1 − α)^k h(x 0) ≤ h(x k) and 0 ≤ h(x k), so an induction is needed |
| Half-plane edge check: soundness resists automation; the counterexample is cheap | yes | rev/r_misc.lean: grind [dot, lerp, InObs, edgeOK] / aesop / simp_all fail on edge_sound. For the unit box ![(-1,0),(1,0),(0,-1),(0,1)], ![0,1,0,1] and p = (-1, 1/2), q = (1/2, 2): `fin_cases i <;> simp [boxN, boxB, dot] at h1 h2` closes ¬edgeOK, and `have := h 0; have := h 3; simp [...] at *; nlinarith` shows that the segment misses the box |
| UCB1 definitions and statement (re-verified) | yes | cnt via (range t).filter/card, bonus n t := Real.sqrt (2 * Real.log t / n), IsUCB with an iff tie rule, GoodEvent and ucb_pulls elaborate. grind/aesop/simp_all fail. Real.lt_sqrt : 0 ≤ x → (x < √y ↔ x^2 < y), Real.sqrt_lt', Real.log_le_log : 0 < x → x ≤ y → log x ≤ log y and Finset.range_add_one resolve. Non-vacuity: est i t := μ i satisfies GoodEvent (simp leaves 0 ≤ √2·√log t/√cnt, closed by positivity) |
| STRIPS with Option foldlM and decide on a concrete domain (re-verified) | yes | strips.lean re-run: `runPlan [pick, moveAB, place] {atA, handEmpty, objAtA} = some {atB, handEmpty, objAtB} := by decide` and the `= none` case pass; relax_sound compiles by induction on the plan with split_ifs and `simp only [bind]`. Option.some_bind does NOT exist. Rename the inductive to Fluent |
| BFS layers and decide on the 4×4 walled grid (re-verified) | yes | rev/r_bfs3.lean: `theorem walled_off : ¬ Reach nbr4 (0,0) (3,3) := by rw [bfs_complete]; decide` and `(1,3) ∈ layer nbr4 (0,0) (Fintype.card Cell) := by decide` pass with default maxRecDepth; the whole file takes 3.3 s wall time. grind/aesop/simp_all fail on layer_sound |
| RRT tree, well-founded pathTo, List.IsChain API (re-verified) | yes | pathTo with `termination_by j` compiles (draft hards.lean). List.IsChain.imp, List.isChain_append (↔ with getLast?/head? glue), List.isChain_singleton, List.head?_append, List.getLast?_append, and List.getD_append : ∀ n < l.length, (l ++ l').getD n d = l.getD n d all resolve. List.Chain' is DEPRECATED (warning), so the spec uses List.IsChain |
| Hard RL / LQR statements elaborate | yes | vi_converges, pi_terminates (Fintype.card (S → A) under [DecidableEq S]) and lqr_optimal elaborate (draft hards.lean / hard_rl.lean), and bounded simp_all/aesop/grind do not close them. A per-theorem `try?` with maxHeartbeats is still to be run when the problems are written |
| Misc names | yes | Fintype.card_le_of_injective, Finset.card_lt_card (s ⊂ t → card s < card t), Relation.ReflTransGen.head_induction_on, Function.iterate_succ_apply', Finset.sup'_le, Finset.le_sup', Fin.consEquiv, Fintype.sum_equiv, Fintype.sum_prod_type all resolve (rev/r_names.lean, rev/r_path.lean) |

**Open questions for the topic pilot:**

- The medium count is 13 against a target of 10 (hard 7 against 6), after the integration pass removed halfplane_edge_check. Every entry is a distinct classic result; none is padding. If the topic must shrink, the merge candidates are: braking_distance_shield into cbf_safety_filter (both are invariance of a safe set under a filter), and greedy_from_approximate_values into the value-iteration hard as a milestone.
- Simulation boundary: this topic now covers the planning/learning side of simulation (the simulation lemma, sim-to-real transfer of a simulator-optimal policy, Monte-Carlo rollouts as an exact path expectation). Settled: contact and simulation loops are topic 28, estimation and kinematics topic 26, and integrator accuracy stays in topic 07 (with its two planned additions). The dropped trapezoidal velocity profile has no Lean home; Dafny 22 has the integer version.
- UCB1 is stated on the good event (the deterministic half). A fully stochastic version could use ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun, which exists at the pin, but adaptive pull counts need a union bound over (arm, count, time) and stopping-time care, which would exceed 2 h. Keep it out, or add it later as a second hard?
- greedy_from_approximate_values takes the Bellman contraction as a frozen, true hypothesis (proved in the Blackwell medium). Confirm this style is acceptable under DESIGN §9; otherwise make it a conjunct, which pushes the problem to about 25-30 min.
- A full A* run (priority queue, closed set, label-setting invariant) was replaced by the reduced-cost medium. A Dijkstra/A* label-setting hard is feasible but would take 2 h or more in Lean. Add it if the hard count needs to grow.
- Per-theorem try? with maxHeartbeats has now been run on greedy_bound and sim_lemma (both fail). It must still be run on each hard conjunct and on the remaining mediums when the problems are written; the draft's unbounded try? over the combined hard file did not finish in 600 s.

<details><summary>Reviewer's changes to the draft</summary>

- policy_evaluation_unique_value: fixed a false statement. Part (c) needs 0 ≤ Rmax: with S = Empty and Rmax = −1 the drafted bound fails (counterexample compiled).
- expected_td0_update → expected_td0_converges: part (a) is closed by `simp [funext_iff, tdStep, hη, sub_eq_zero]` (probed). Added (c), convergence of the expected TD iterates to V^π via ContractingWith, so the medium carries a real claim.
- simulation_lemma → simulation_lemma_sim_to_real: added the sim-to-real corollary (a simulator-optimal policy loses at most γε(‖V^π‖ + ‖V^π'‖)/(1−γ) in reality). Feasibility probed: the corollary compiles from the lemma in about 12 lines.
- NEW hard monte_carlo_rollouts_unbiased: the exact path law of simulated rollouts over Fin H → S is a distribution, its expected return equals (evalOp)^[H] 0, and the truncation error is ≤ γ^H‖V‖. Core proofs compiled in about 30 lines via Fin.consEquiv / Fintype.sum_prod_type'; automation fails.
- greedy_from_approximate_values: now actually tier-checked (try? fails); the note says hT is a true, non-vacuous hypothesis.
- value_iteration_converges: dropped the vi_step milestone. The rate follows from LipschitzWith.iterate and Function.IsFixedPt.iterate (both #checked).
- rrt_tree_paths_safe: removed the getD_append_lt milestone (List.getD_append already exists); switched to the componentwise lerp shared with the half-plane medium; List.IsChain confirmed (List.Chain' is deprecated).
- behavior_tree_laws: re-probed. No separate append helper is needed; each law takes about 6 lines (induction + cases + simp_all). Time lowered to 15 min, with the note corrected.
- strips_delete_relaxation: the fluent type is renamed Fluent in the statement (the draft's probe used Fact). Time lowered to 10-15 min, since (b) is one line and (c) is decide.
- halfplane_edge_check: re-probed. The counterexample takes a few lines (fin_cases + simp, then nlinarith), so the time was lowered to 10-15 min. Normals and offsets are now given explicitly in the statement.
- interval_reachability_monotone: removed the wrong 'under nonnegative coordinates' clause (nonnegative entries give monotonicity on all of ℝⁿ), froze boxIter as an iterate, and gave B for the double integrator as a column matrix.
- ucb1_good_event_regret: added a cnt_pos milestone (both counts are ≥ 1 for t ≥ 2) to handle the x/0 edge case explicitly. Re-verified elaboration and non-vacuity of GoodEvent.
- finite_horizon_scalar_lqr: reordered the milestones and hand-checked the N−1−k index under the shift.
- bfs_layers_complete: re-verified that decide on the 4×4 grid runs in 3.3 s with default maxRecDepth; replaced the vague 'layer_stable' milestone with a card-growth milestone.
- Modeling rules: added an explicit rule for simulation (simulator as an ε-close MDP; rollouts as the exact path law, never samples), one shared componentwise lerp, the fluent naming, and a rule that statements false on an empty state space carry [Nonempty S] or a nonnegativity hypothesis.
- Scope: stated the boundary with the estimation/kinematics (26) and physics-simulation (28) topics; reordered the hards to put the rollout hard first.

</details>
