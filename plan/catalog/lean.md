# Lean catalog

Part of the v3 build spec (`plan/BUILD_SPEC.md`). Entries are designs, not built problems.
IDs are the planned final IDs (BUILD_SPEC §3.2); the tree wins if they disagree.

| | Easy | Medium | Hard |
|---|---|---|---|
| existing (topics 01–10) | 127 | 192 | 115 |
| new (this catalog) | 66 | 217 | 120 |

## Contents

- [Topic 07 additions](#topic-07-additions)
- [Topics](#topics) (one file per topic)
- [Integration changes](#integration-changes)
- [Change log](#change-log)

## Topic 07 additions

Added by hand (not from the catalog run). Their folders go in `lean/medium/07_numerical_analysis/`; their IDs follow the last new medium and are excluded from densify passes (BUILD_SPEC §3.2). M122 already proves the symplectic-Euler shadow-energy bound; these do not repeat it.

#### M408 · Symplectic maps preserve area

`symplectic_maps_preserve_area` · medium · 10-15 min

- **Spec:** For the harmonic oscillator q' = p, p' = -ω²q with step h, write each one-step method as a 2×2 real matrix acting on (q, p). Prove `det = 1` for symplectic Euler and for Störmer–Verlet (leapfrog), and `det = 1 + h²ω²` for explicit Euler, so only the first two preserve phase-space area.
- **Constructs:** `Matrix (Fin 2) (Fin 2) ℝ`, `!![a, b; c, d]`, `Matrix.det_fin_two_of`, `Matrix.mulVec`, `ring`
- **Notes:** state the matrices in the spec and prove that they are the methods' one-step maps (`mulVec` equals the update), so the determinant facts are about the methods, not arbitrary matrices.

#### M409 · Leapfrog is time-reversible

`leapfrog_is_time_reversible` · medium · 10-20 min

- **Spec:** For the Störmer–Verlet step Φ_h on (q, p) for a force F (any function ℝ → ℝ), prove Φ_{−h} ∘ Φ_h = id, and that with the momentum flip R(q, p) = (q, −p), R ∘ Φ_h ∘ R ∘ Φ_h = id.
- **Constructs:** `Prod.ext`, `funext`, `simp`, `ring`
- **Notes:** explicit Euler is not reversible; include `¬ (∀ q p, Euler_{−h} (Euler_h (q, p)) = (q, p))` for h ≠ 0 at a concrete force as a second theorem.

## Topics

| # | Topic | Easy | Medium | Hard | File |
|---|---|---|---|---|---|
| 11 | Formal languages and compilers | 3 | 12 | 8 | [11_formal_languages_and_compilers.md](lean/11_formal_languages_and_compilers.md) |
| 12 | Computer architecture and memory models | 4 | 10 | 7 | [12_computer_architecture_and_memory_models.md](lean/12_computer_architecture_and_memory_models.md) |
| 13 | Distributed systems | 4 | 11 | 6 | [13_distributed_systems.md](lean/13_distributed_systems.md) |
| 14 | Networks | 4 | 13 | 6 | [14_networks.md](lean/14_networks.md) |
| 15 | Databases (query languages and theory) | 5 | 11 | 6 | [15_databases.md](lean/15_databases.md) |
| 16 | Security | 3 | 13 | 7 | [16_security.md](lean/16_security.md) |
| 17 | ML theory and LLM math | 3 | 14 | 7 | [17_ml_theory_and_llm_math.md](lean/17_ml_theory_and_llm_math.md) |
| 18 | Quantitative finance (pricing and portfolios) | 3 | 12 | 7 | [18_quantitative_finance.md](lean/18_quantitative_finance.md) |
| 19 | Randomized algorithms and economics | 4 | 13 | 8 | [19_randomized_algorithms_and_economics.md](lean/19_randomized_algorithms_and_economics.md) |
| 20 | Control and real-time | 5 | 11 | 7 | [20_control_and_real_time.md](lean/20_control_and_real_time.md) |
| 21 | Memory hierarchy and caching theory | 4 | 10 | 7 | [21_memory_hierarchy.md](lean/21_memory_hierarchy.md) |
| 22 | Interconnects and collective communication | 4 | 12 | 6 | [22_interconnects_and_collectives.md](lean/22_interconnects_and_collectives.md) |
| 23 | GPU kernels (CUDA and Triton) | 4 | 13 | 7 | [23_gpu_kernels.md](lean/23_gpu_kernels.md) |
| 24 | Trading and market microstructure | 4 | 11 | 7 | [24_trading_and_market_microstructure.md](lean/24_trading_and_market_microstructure.md) |
| 25 | Operating-systems theory | 2 | 11 | 6 | [25_os_theory.md](lean/25_os_theory.md) |
| 26 | Robotics: geometry and estimation | 3 | 12 | 5 | [26_robotics_geometry_and_estimation.md](lean/26_robotics_geometry_and_estimation.md) |
| 27 | Robot planning and learning theory | 3 | 13 | 7 | [27_robot_planning_and_learning_theory.md](lean/27_robot_planning_and_learning_theory.md) |
| 28 | Simulation: contact, constraints and dynamics | 4 | 13 | 6 | [28_simulation_contact_and_dynamics.md](lean/28_simulation_contact_and_dynamics.md) |

## Integration changes

Cross-topic edits from the per-language integration pass, already applied above.

- removed `13/alternating_bit_protocol_safety`: Same problem as 14/alternating_bit_protocol_safety: ABP over lossy FIFO channels, proving out is a prefix of the input. Keep the 14 version. Networks is the better topic, it states the stronger out.length ≤ i + 1, and it sits next to 14/abp_breaks_under_reordering, which motivates it.
- removed `13/exactly_once_with_sequence_numbers`: Near-duplicate of 14/stop_and_wait_sequence_numbers. Both are stop-and-wait with sequence numbers over a lossy, duplicating, reordering history channel, and both prove that delivered output is an in-order prefix and that the sender index is at most the output length. Transport protocols belong in 14. If you want 13's extra out.length ≤ s + 1 conjunct, fold it into the 14 statement.
- removed `25/lru_has_no_belady_anomaly`: Duplicates 21/lru_stack_property (the same theorem, lruMisses (k+1) ≤ lruMisses k) plus 21/fifo_belady_anomaly (the same FIFO 9 vs 10 contrast on the same reference string). Topic 21 has the full paging cluster (Run, LRU, OPT, competitive ratio), so it is the better home.
- removed `25/reachable_states_invariant`: Near-duplicate of 13/lock_server_mutual_exclusion: a lock state machine, Inv given, ReflTransGen induction to reachable states. 25's version is the weaker one, because the step-preservation lemma is handed over as hstep, which leaves only a ReflTransGen induction that existing M005 already teaches. Replace it with a different OS easy (see gaps).
- removed `27/halfplane_edge_check`: Near-duplicate of 26/separating_axis_convex_polygons. Its soundness half is the → direction of SAT restricted to one polygon's face normals (a convex combination of linear inequalities), and its incompleteness half is a norm_num counterexample showing that SAT needs the segment's normal as an axis too, which can be one remark on the SAT card. 27/rrt_tree_paths_safe already takes the edge checker as an abstract sound hypothesis, so nothing downstream needs this entry. 27 also has the most mediums (14). (robotics/simulation pass)
- moved `21/consistent_hashing_join` to 13: Consistent hashing (ring ownership, key movement on join) is distributed data placement (Dynamo/Chord), not memory hierarchy. It fits next to quorums and CRDTs.
- moved `14/clos_strict_nonblocking` to 22: Clos/fat-tree switching fabrics are interconnect topology. Topic 22 (interconnects) is the natural home, next to the routing and deadlock problems. Topic 14 is about protocols, routing algorithms and queueing.
- moved `24/futures_basis_band` to 18: It is a no-arbitrage pricing bound (cost of carry with a borrow/lend spread), stated with an IsArb portfolio predicate. Topic 18 already builds this machinery (dominance, put-call parity, butterfly), so it belongs there rather than with order books and microstructure.
- moved `26/separating_axis_convex_polygons` to 28: Narrow-phase collision detection is the 'detect' stage of the contact pipeline. Without it, topic 28 has only the 1-D swept test before its impulse, LCP and friction problems. The rest of 26 is frames, cameras and estimation. The move also evens out the mediums (26: 12→11, 28: 12→13). (robotics/simulation pass)
- retiered `12/branch_squash_pipeline_flush` medium -> hard: It is a full Burch–Dill stuttering refinement with four theorems. The commute proof splits on the cases taken-beq squash, non-taken, latch empty or full, and fetch or no fetch, and it also needs the Inv and progress lemmas. That is the same size and technique as 12/forwarding_pipeline_burch_dill (hard), and well beyond a 5–20 min medium. It also lifts 12 to 7 hards.
- retiered `26/orthogonal_maps_and_cross_products` hard -> medium: Mathlib has no mulVec_cross lemma, but a short route exists. (Ra)⨯₃(Rb) = (adjugate R)ᵀ *ᵥ (a⨯₃b) is a degree-2 polynomial identity (ext; fin_cases; simp [cross_apply, adjugate_fin_three, mulVec]; ring). For orthogonal R, adjugate R = det R • Rᵀ, and det R ^ 2 = 1. That is about 25 lines. Parts (b) and (c) are one-liners (a corollary and a norm_num witness). It fits the medium budget, not 30 min–2 h with milestones. (robotics/simulation pass)

**Gaps the integration pass reported** (not yet filled; the topic pilots decide):

- 11: there is no closure-construction problem for regular languages: product DFA for intersection/union and complement by flipping accept states, with a proof that accepts equals ∩ / ᶜ. There is also no subset (powerset) construction NFA → DFA with a language-equality proof, even though this is the most classic automata construction.
- 12: there is no signed-arithmetic or ALU-flag problem, for example two's-complement overflow flag ↔ BitVec.saddOverflow, or slt via the sign bit. Weak memory beyond TSO/PSO is missing too: no ARM/RISC-V-style load buffering, and no dependency-ordering litmus test.
- 13: these classic results are missing: Raft log matching or leader completeness, ring leader election (LCR/Chang–Roberts: exactly one leader), an impossibility result (two generals or a simple FLP-style bivalence lemma), and a Byzantine quorum bound (n > 3f quorums intersect in a correct node).
- 14: no sliding-window transport beyond stop-and-wait (Go-Back-N or selective repeat with window ≤ seq-space/2). No longest-prefix-match IP lookup (a trie vs a spec). No error detection (Internet ones'-complement checksum, or CRC detects all single and burst errors).
- 15: no join-algorithm equivalence (hash join or sort-merge join = nested-loop join under bag semantics). No index structure (B+-tree search/insert invariants). No WAL/ARIES-style recovery or undo/redo idempotence (25 has only a 2-block journal). No snapshot isolation (write skew allowed under SI but not serializable).
- 16: no RSA correctness (decrypt ∘ encrypt = id, building on existing H035 Euler). No symbolic protocol analysis (Dolev–Yao deduction, or the Needham–Schroeder–Lowe attack). No differential privacy (randomized response or Laplace mechanism is ε-DP).
- 17: no stochastic optimisation (SGD expected descent with unbiased, bounded-variance gradients). No Lipschitz/robustness bound for a deep net (a product of layer norms). No LoRA/low-rank fact (rank(BA) ≤ r). No KL/cross-entropy ≥ entropy (Gibbs inequality) from the ML side.
- 18: no risk-measure problem (VaR is not subadditive, expected shortfall is coherent/subadditive). No two-fund separation or efficient-frontier result beyond the GMV and tangency portfolios.
- 19: the randomized-algorithms core is thin. Missing: Bloom filter (no false negatives, FP rate), birthday bound, universal hashing collision probability, randomized quicksort expected comparisons, and Karger min-cut success probability. Economics lacks VCG truthfulness and a general 2×2 or finite zero-sum minimax theorem.
- 20: no controllability / pole placement (Kalman rank condition for the double integrator), no ZOH discretisation of a continuous system, and no priority-ceiling protocol (blocking bound) to pair with the PI problems in 25.
- 21: no working-set/LRU vs OPT lower-bound style problem beyond k = 2, no Hong–Kung/red-blue pebbling I/O lower bound for matmul, and no write-back vs write-through traffic comparison.
- 22: no α–β cost-model comparison of collectives (ring vs tree vs recursive doubling: latency vs bandwidth terms), and no tree/double-binary-tree all-reduce correctness.
- 23: no parallel scan kernel (Hillis–Steele/Blelloch work-efficient scan = sequential prefix sum), no bitonic sort network correctness, no memory-coalescing transaction-count problem, and no warp-divergence/predication semantics.
- 24: no pro-rata matching (allocation sums and fairness), no Almgren–Chriss with a risk term (the variance-penalised optimal trajectory), and no VWAP benchmark.
- 25: these classic OS synchronisation problems are missing: Peterson's or the bakery algorithm (mutual exclusion over reachable states), a bounded buffer with semaphores (producer/consumer counts invariant), and the Banker's algorithm (safe-state ⇒ deadlock avoidance). There is no allocator invariant either (buddy allocator split/coalesce). Once reachable_states_invariant is removed, 25 has only 2 easies, and a Peterson warm-up or a semaphore-counter invariant would refill it.
- (robotics/simulation pass) 26 (estimation): particle filter / Monte Carlo localization is missing, although it is the most common robot localizer and the Bayes, Markov-localization and Kalman problems are all there. Suggested medium: with proposal q > 0 and weights w = p/q, the importance-weighted estimate ∑ q x · w x · f x equals E_p[f] (unbiased), and multinomial resampling preserves the expected weighted empirical measure (E[#copies of i]/N = w_i/∑w). It is distinct from 19's reservoir sampling.
- (robotics/simulation pass) 26 (geometry): the SO(3) exponential map / Rodrigues' formula. Suggested medium: for a unit axis k with K := skew k (reuse the skew from 26/epipolar_constraint), R θ := 1 + sin θ • K + (1 - cos θ) • K² is in specialOrthogonalGroup, R θ *ᵥ k = k, R (α+β) = R α * R β, and HasDerivAt R (K * R θ) θ (it solves Ṙ = ω̂R). Every orientation problem in 26/28 currently fixes yaw only or goes through quaternions.
- (robotics/simulation pass) 26 (estimation): no SLAM / pose-graph least squares. Suggested medium: a 1-D pose chain with odometry edges and one loop-closure edge, all with equal information. The least-squares solution spreads the loop-closure residual equally over the edges (normal equations on a tridiagonal-plus-corner system), and it agrees with the information-weighted fusion of the two estimates. It reuses the information-form ideas of 26/kalman_information_form at a medium level.
- (robotics/simulation pass) 26 (kinematics): no differential IK. Suggested medium: damped least squares δ* := (JᵀJ + λ1)⁻¹ Jᵀ e minimises ‖J δ - e‖² + λ‖δ‖² for λ > 0. When λ → 0 and J is invertible, δ* → J⁻¹ e. It can use the 2R jac from 26/planar_2r_arm_jacobian. This covers the numerical IK step that robots actually run, which the closed-form IK hard does not.
- (robotics/simulation pass) 27 (planning): no actual graph-search correctness. 27/consistent_heuristic_reduced_costs proves only the reweighting algebra, and no planned topic has Dijkstra (grep finds none). Suggested hard: a Dijkstra/A* loop over a finite graph with a consistent heuristic, frozen as a pop-min-f step relation. Prove the invariant 'every closed vertex has g = true cost' and that the returned path to the goal is optimal.
- (robotics/simulation pass) 27/28 (multi-robot / CCD): no 2-D or 3-D continuous collision test for moving bodies. Suggested medium: two discs with relative position p and relative velocity v. The squared distance ‖p + t v‖² is minimised over t ≥ 0 at t* = max 0 (-(p⬝v)/‖v‖²), and they collide during [0, T] iff the quadratic has a root in [0, T]. The velocity-obstacle corollary: if v is outside the collision cone, they never collide for t ≥ 0. 28/swept_collision_test_prevents_tunnelling is 1-D only.
- (robotics/simulation pass) 28 (simulation integrators): no velocity Verlet / leapfrog, which is the default MD and game-physics integrator. M122 covers symplectic Euler's shadow energy only. Suggested medium: for x'' = F x with a frozen kick-drift-kick step, prove time reversibility (step (-h) ∘ flip ∘ step h ∘ flip = id) and exact linear-momentum conservation for pairwise antisymmetric forces F_ij = -F_ji. For the harmonic case, prove the step matrix has det 1 (area preservation).
- (robotics/simulation pass) 28 (simulation, orientation drift): integrating rotation leaves the manifold. Suggested medium, the rotational twin of 28/velocity_constraints_drift: explicit Euler on a unit quaternion, q' := q + (h/2) • q * ω (pure ω), gives normSq q' = (1 + h²‖ω‖²/4) · normSq q. So the norm grows geometrically, renormalisation restores it, and the exact update via the exponential keeps normSq = 1.
- (robotics/simulation pass) 28 (broad phase): no AABB / sweep-and-prune culling. Suggested medium: disjoint axis-aligned bounding boxes imply disjoint sets (soundness of culling). A sweep over intervals sorted by lower endpoint reports exactly the overlapping pairs on one axis (completeness of sweep-and-prune). Real simulators run this before any narrow-phase test.
- (robotics/simulation pass) 26/28 (ray casting in grids): no voxel/grid traversal (Amanatides–Woo DDA or Bresenham) for occupancy-grid ray casting and LiDAR simulation. Suggested hard: the cells visited by DDA are exactly the cells the segment meets, in order, each consecutive pair 4-adjacent.
- (robotics/simulation pass) Tier shape: the easy tier is thin, with 3 easies in 26, 3 in 27 (after the removal) and 4 in 28, against 5 in the comparable topic 20. Cheap warm-ups that would also introduce definitions the mediums reuse: an AABB overlap check by decide/norm_num (28), normSq (p*q) = normSq p * normSq q for quaternions (26, before unit_quaternion_rotation_matrix), and one Verlet step on the harmonic oscillator (28).

**Integration notes:**

- Overlap with existing problems: 11/peephole_stack_code repeats M012's 'peephole optimiser preserves meaning' on stack code. Keep it only if the card makes the new point explicit: on untyped code with underflow only refinement holds, and the counterexample shows why. 16/stack_height_verifier also overlaps M012's depth typing, and 16/bytecode_verifier_never_stuck largely subsumes it.
- Overlap with existing M103: 17/int8_absmax_quantization part (b) is M103's roundTo error bound |h·round(x/h) − x| ≤ h/2 with a clamp added. Either cite M103's lemma as given, or shift the medium's weight onto the clamp/absmax part (c).
- Overlap with existing H025: 11/constant_propagation_imp reuses H025's IMP + abstract-state scaffold. That is fine, because it is a program transformation with an output environment, not just an analysis, but say so on the card. 11/regex_* use Mathlib RegularExpression, so they do not duplicate H022's own Re. 19/kraft_sum_of_a_code_tree shares H016's code-tree idea but proves a different theorem. 19/polynomial_identity_testing's pit_card overlaps M114's root-counting uniqueness.
- Cross-topic overlap without removal: 25/lock_ordering_prevents_deadlock and 22/dally_seitz_numbering are the same ranking-function argument (rank strictly increases along wait-for/dep, so a finite cycle is impossible). Keep both, but make them differ. For example, 25 could state no TransGen cycle in waitsFor and 22 the Finset deadlock-configuration form, each with a different proof (well-founded on ℕ vs a max-rank element of S).
- Topic 22 has six deadlock/CDG problems (ring cycle, Dally–Seitz numbering, XY routing, dateline, wormhole progress, plus credit loops), which is close to saturation. Do not add more there.
- Softmax appears in both 17 and 23: 17/stable_softmax_and_log_sum_exp (a)/(b) and 23/rescaling_a_running_exponential teach the same shift identity. This is acceptable because 23's easy is the warm-up for online softmax/flash. Keep 23's easy at 1–3 lines and do not repeat shift invariance in 23's mediums.
- 13/regular_but_not_linearizable says 'with the frozen medium Rec, legal, precedes and Linearizable', but no medium in 13 introduces linearizability (13/linearizable_register_server is a hard with a different Rec, res : Option ℕ). Freeze these definitions inside the problem itself, or add a linearizability easy/medium that introduces them first.
- Topic 19 ('randomized algorithms and economics') holds six compression problems (four LZ77, Kraft, Huffman) that are neither randomized nor economics, while the randomized core is thin (see gaps). Either rename or broaden the topic, or rebalance: drop one LZ77 medium (lz77_overlapping_copies is largely exercised inside lz77_roundtrip) and add Bloom filter, universal hashing or quicksort.
- Within-topic progressions are fine and should stay: easy→medium→hard chains in 11 (union gadget → star gadget → Thompson), 12 (rob order → rob forwarding, directory MSI → snooping MSI refinement), 13 (Paxos voting → phase 1), 14 (token bucket → rate-latency → pay-bursts-once), 18 (FTAP one asset → general), 21 (Hamming(7,4) → SECDED(8,4) → extended Hamming) and 24 (Kyle best response → equilibrium, Roll finite → Roll measure-theoretic).
- Tier counts after these edits: every topic has ≥5 hards. 13 drops to 10 mediums and 6 hards, 12 goes to 7 hards and 10 mediums, and 25 drops to 2 easies (refill it). 24/kyle_insider_best_response and 24/optimal_quote_depth are low-medium, so run the tier-honesty probe (nlinarith/field_simp) on them. Likewise 16/schnorr_special_soundness and 18/crr_binomial_pricing_formula are low-hard; keep them hard only if the probe confirms the ZMod val wrap-around and the choose reindexing are real work.
- (robotics/simulation pass) 27/value_iteration_converges partly repeats material elsewhere. Its first conjunct (ContractingWith (γNN M) (bellman M)) re-proves 27/blackwell_bellman_contraction. Its second and third (∃! fixed point, the γ^k rate) are Banach / ContractingWith API (E107, H047), already exercised by 27/policy_evaluation_unique_value. Only 'every policy value is dominated' and 'the optimum is attained by a stationary policy' are new. Recommend taking the contraction as a frozen hypothesis hT, as 27/greedy_from_approximate_values does, and dropping or slimming the ∃!/rate conjuncts. Otherwise its hard tier rests mainly on repetition.
- (robotics/simulation pass) 26/ransac_trial_count overlaps planned 19 M290 (amplification by repetition: miss = test false ^ k). What is new is counting minimal samples by Fintype.piFinset/Fintype.card_pi and turning the log bound around (log(1 - w^n) < 0 flips the inequality). It is kept as hard because the cast-heavy counting is long, but the card should cite M290 and not re-teach the (1-q)^k idea. If probing shows under ~40 lines, move it to medium.
- (robotics/simulation pass) 26/scalar_kalman_gain part (a) is essentially existing M091 (variance of an independent sum) with scalar coefficients. Parts (b) and (c) are nlinarith algebra. It is kept because it is the scalar warm-up for joseph_form_covariance and kalman_information_form. Consider replacing (a) with a frozen hypothesis, or point the card to M091, so the medium's weight is the minimisation and the P*R/(P+R) identity.
- (robotics/simulation pass) 26/markov_localization_step vs 26/bayes_filter_forward_recursion: the hard's (b) at t = 1 is the medium's (c). Both are kept because the medium teaches that stochastic kernels and normalisation preserve probability vectors, and the hard teaches induction over path sums on Fin (t+1). The hard's card should say it generalises the medium. Technique note: 27/monte_carlo_rollouts_unbiased (b) uses the same 'path sum = recursion' induction (Fin.tail there, Fin.last/castSucc here). Keep the two in different directions, as they are now, so they do not read as the same exercise.
- (robotics/simulation pass) 27/consistent_heuristic_reduced_costs uses the potential-telescoping lesson of planned 24 M353 (consistent prices ⇒ no arbitrage on closed walks) and the pathCost-over-vertex-lists shape of 14 H138. It is kept as the A* foundation, but its card should mention the connection. It would gain more novelty if paired with the Dijkstra/A* search gap listed under gaps.
- (robotics/simulation pass) 27/bfs_layers_complete: the saturation-in-card-σ-rounds argument is related to 14 H138's dv_stable and to 15 M244/H144 (Datalog closure as a fixed point). It is kept because the frontier/pigeonhole proof is different. Check that decide on the 16-cell grid finishes within the strict limit, since Finset biUnion over Fin 4 × Fin 4 for 16 layers may be slow. If it does not, freeze a smaller grid.
- (robotics/simulation pass) 27/interval_reachability_monotone shares the box-propagation idea with planned 17 M269/H157 (IBP through ReLU layers) and existing M105 (interval arithmetic). It is kept because the iteration over time under disturbances is the robotics point. Its card should not re-teach monotone box soundness from scratch.
- (robotics/simulation pass) 28/index_reduced_pendulum_keeps_its_length and 28/torque_free_rigid_body are at the low end of hard. Each is two or three 'derivative is zero, so the quantity is constant' arguments (HasDerivAt algebra plus is_const_of_deriv_eq_zero), plus one inequality combination for the minor-axis bound. They are kept as hard by precedent with existing H111, and because the order (b → a → c for the pendulum) and the I1·2T − |L|² combination for the rigid body are what the learner has to find. They need milestones that do not give away that order.
- (robotics/simulation pass) 28 already has three 'constraint solve = projection / QP' lessons: velocity_projection_is_gauss_least_constraint (equality, weighted Pythagoras), contact_lcp_uniqueness_and_least_action (b) (inequality QP via complementarity), and coulomb_friction (c) (projection onto a disk). They are distinct enough to keep, but any further projection-style problem in 28 would be redundant.
- (robotics/simulation pass) 27/cbf_safety_filter (b) and 27/braking_distance_shield (c) both show that a filtered run stays behind a wall. They are kept because the CBF is single-integrator geometric decay and the shield is a double-integrator stopping-distance invariant with a counterexample. The cards should contrast them.
- (robotics/simulation pass) 26/icp_translation_step is the translation-only special case of 26/planar_point_set_registration's ICP corollary, plus the re-matching step. It is kept as the stepping stone, and the hard's card should reference it.

## Change log

| Date | Entry | Change | Reason |
|---|---|---|---|
| 2026-12-02 | all | catalog generated | catalog run (draft → review → integration) |
| 2026-12-02 | topics 26–28; topic-07 additions renumbered M408 and M409 | added | robotics and simulation catalog run (draft → review → integration), then an adversarial audit |
| 2026-12-03 | M251 | reshaped | Expressions: the catalog's Atom (lit \| var) is replaced by M250's Expr, copied verbatim as the topic conventions require. expr_ni is restated in the spec as a given, proved lemma. The expression part is still a single expr_ni call, so the problem stays about  |
| 2026-12-03 | M255 | reshaped | M255: the spec adds a named def `Rule.grants r p a := r.beneath.isPrefixOf p && r.rights.contains a`, so `Layer.allows L p a := !L.handled.contains a \|\| L.rules.any (fun r => r.grants p a)`. `allowed ls p a := ls.all (fun L => L.allows p a)`. These are all B |
| 2026-12-03 | M261 | reshaped | Spec matches the catalog: `tag k m := k.1 * m + k.2` over `ZMod p` with key `k : ZMod p × ZMod p`; theorems `pair_unique` and `consistent_keys`, both carrying `[Fact p.Prime]`. Not a shared row: no [Rnn] in plan/catalog/shared.md. |
| 2026-12-03 | M262 | reshaped | Title is 'Merkle proof binding' (the task's title), not the catalog's 'Merkle proofs bind the leaf'. |
| 2026-12-03 | H152 | reshaped | Title is 'Symlink jail resolution' (from the task), not the catalog's 'Jailed resolution with symlinks stays in the root'. Time is 1-1.5 h, as in the catalog row. Header is tagged [R51]. |
| 2026-12-03 | H153 | reshaped | Main theorem strengthened to count only keys of nonzero probability: shannon {K M C} [Finite K] [Nonempty M] (S) (h : PerfectlySecret S) : Nat.card M ≤ Nat.card S.keygen.support. This rules out padding K with probability-0 keys. Nat.card is needed because `Fin |
| 2026-12-03 | H155 | reshaped | Title shortened to 'Schnorr special soundness' (catalog: 'Schnorr identification: special soundness extracts the key'). Header time kept at the catalog's 45-75 min. |
| 2026-12-03 | E151 | reshaped | Added positivity `∀ i, 0 < softmax x i` as a conjunct next to the sum-to-1 fact: theorem softmax_is_distribution : (∀ i, 0 < softmax x i) ∧ ∑ i, softmax x i = 1. Without it the spec does not say 'probability vector'. It costs one `unfold softmax; positivity`.  |
| 2026-12-03 | M267 | reshaped | Part (a) reshaped. The catalog's unconditional range `-127 ≤ quantize s x ∧ quantize s x ≤ 127` is closed by `simp [quantize]`. It is replaced by `quantize_eq_round (s x) (hs : 0 < s) (hx : \|x\| ≤ 127 * s) : quantize s x = round (x / s)`, which says the clamp |
| 2026-12-03 | M270 | reshaped | Signatures carry the weight matrices explicitly: score/w take Wq Wk, attn takes Wq Wk Wv (score Wq Wk X t j, w Wq Wk X t j, attn Wq Wk Wv X t). |
| 2026-12-03 | M272 | reshaped | Spec kept as in the catalog: frozen rope and rscore, parts (a) rscore_rope_relative, (b) rscore_rope_shift (uses (a)), (c) rope_sum_norm_sq. |
| 2026-12-03 | E174 | reshaped | Split the spec into two levels, which sets the topic convention: a per-thread function `kernel A B row col : ℤ := ∑ p : Fin k, A row p * B p col` (the K loop of thread (row, col)) and a launch `naive A B : Matrix (Fin m) (Fin n) ℤ := Matrix.of fun row col => k |
| 2026-12-03 | E177 | reshaped | E177: added a third spec theorem `swizzle_twice : S *ᵥ (S *ᵥ v) = v`. It is the involution read on bit vectors (swizzling an offset twice gives it back) and introduces the GF(2) fact `a + b + b = a` (CharTwo.add_cancel_right), which plain simp does not know. I |
