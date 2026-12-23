/- H224 | Value iteration converges, and its greedy policy is optimal | 1-1.5 h | MDP, Bellman optimality operator, ContractingWith, Banach fixed point, Function.iterate, Finset.sup', Finite.exists_min, choose, mathlib
GOAL
  A finite Markov decision process `M` has states `S`, actions `A`, transition probabilities `M.P s a s'`,
  rewards `M.R s a` and a discount `M.γ` with `0 ≤ γ < 1`. For `V : S → ℝ`, `qval M V s a` is the reward for `a`
  in `s` plus `γ` times the expected `V` of the next state. `bellman M V s` is the largest `qval M V s a` over all
  actions `a`; `evalOp M π V s` is `qval M V s (π s)`, for a policy `π : S → A` that picks an action in each state.
  Value iteration starts from any `V0` and applies `bellman M` again and again: `(bellman M)^[k] V0` is the result
  after `k` rounds. `‖V‖` is the largest `|V s|`. Prove:
    bellman_contracting         `bellman M` is a contraction with constant `γ` (`γNN M` is `M.γ` as a number of
                                type `NNReal`, the nonnegative reals)
    value_iteration_converges   exactly one `Vs` satisfies `bellman M Vs = Vs`, and after `k` rounds the error
                                `‖(bellman M)^[k] V0 - Vs‖` is at most `γ ^ k` times the error at the start
    greedy_policy_optimal       this `Vs` is at least the value `W` of every policy, and some policy that picks a
                                best action under `Vs` has the value `Vs` itself
  The value of a policy `π` is the `W` with `evalOp M π W = W`. Each policy has exactly one (proved in M382).

GUIDE
  Entries R1–R33: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace H224

-- BEGIN SPEC
/-- A finite Markov decision process with states `S` and actions `A`. -/
structure MDP (S A : Type) [Fintype S] where
  /-- `P s a s'` is the probability of moving from `s` to `s'` under action `a`. -/
  P : S → A → S → ℝ
  /-- `R s a` is the reward for taking action `a` in state `s`. -/
  R : S → A → ℝ
  /-- The discount factor. -/
  γ : ℝ
  P_nonneg : ∀ s a s', 0 ≤ P s a s'
  P_sum : ∀ s a, ∑ s', P s a s' = 1
  γ_nonneg : 0 ≤ γ
  γ_lt_one : γ < 1

/-- The value of taking action `a` in state `s` and then collecting `V`. -/
noncomputable def qval {S A : Type} [Fintype S] (M : MDP S A) (V : S → ℝ) (s : S) (a : A) : ℝ :=
  M.R s a + M.γ * ∑ s', M.P s a s' * V s'

/-- One backup under the fixed policy `π`. -/
noncomputable def evalOp {S A : Type} [Fintype S] (M : MDP S A) (π : S → A) (V : S → ℝ) (s : S) : ℝ :=
  qval M V s (π s)

/-- One backup under the best action: the maximum of `qval M V s a` over all actions `a`. -/
noncomputable def bellman {S A : Type} [Fintype S] [Fintype A] [Nonempty A]
    (M : MDP S A) (V : S → ℝ) (s : S) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (qval M V s)
-- END SPEC

-- BEGIN SPEC
/-- The discount as a nonnegative real, the type `ContractingWith` expects. -/
def γNN {S A : Type} [Fintype S] (M : MDP S A) : NNReal := ⟨M.γ, M.γ_nonneg⟩
-- END SPEC

/- SKELETON · qval_close   (milestone 1: one action, two value functions; used by milestone 2)
  Replace the `sorry` by tactics.
  1. The rewards cancel. Prove this equation first (unfold, split the sum, `ring`):   R1
       hdiff : qval M V s a - qval M W s a = M.γ * ∑ s', M.P s a s' * (V s' - W s')
  2. Rewrite the goal with `hdiff`; take `M.γ` out of `|…|`; cancel it:               `rw`, R2, R3
       ⊢ |∑ s', M.P s a s' * (V s' - W s')| ≤ ‖V - W‖
  3. An average of differences is at most the largest one. Three links:               R4
       |∑ s', M.P s a s' * (V s' - W s')|
         ≤ ∑ s', |M.P s a s' * (V s' - W s')|                                         R5
         ≤ ∑ s', M.P s a s' * ‖V - W‖            one term; probability out; cancel    R6, R2, R3, R7
         = ‖V - W‖                               the probabilities add up to 1        R8
     The sign facts are `M.γ_nonneg` and `M.P_nonneg _ _ _`.
-/
-- MILESTONE (optional: change or delete)
theorem qval_close {S A : Type} [Fintype S] (M : MDP S A) (V W : S → ℝ) (s : S) (a : A) :
    |qval M V s a - qval M W s a| ≤ M.γ * ‖V - W‖ := by
  have hdiff : qval M V s a - qval M W s a = M.γ * ∑ s', M.P s a s' * (V s' - W s') := by
    simp only [qval, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [hdiff, abs_mul, abs_of_nonneg M.γ_nonneg]
  refine mul_le_mul_of_nonneg_left ?_ M.γ_nonneg
  calc |∑ s', M.P s a s' * (V s' - W s')|
      ≤ ∑ s', |M.P s a s' * (V s' - W s')| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s', M.P s a s' * ‖V - W‖ := by
        refine Finset.sum_le_sum fun s' _ => ?_
        rw [abs_mul, abs_of_nonneg (M.P_nonneg _ _ _)]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (V - W) s') (M.P_nonneg _ _ _)
    _ = ‖V - W‖ := by rw [← Finset.sum_mul, M.P_sum, one_mul]

/- SKELETON · bellman_lipschitz   (milestone 2: the same bound for the best action; used by `bellman_contracting`)
  1. One half of the claim, for ARBITRARY `X` and `Y`, so that you can use it twice:
       key : ∀ (X Y : S → ℝ) (s : S), bellman M X s ≤ bellman M Y s + M.γ * ‖X - Y‖
     a. Bound every action `a` instead of the maximum:                                R9
          a : A, ha : a ∈ Finset.univ ⊢ qval M X s a ≤ bellman M Y s + M.γ * ‖X - Y‖
     b. The upper half of milestone 1 at this `a`:                                    R10
          h1 : qval M X s a - qval M Y s a ≤ M.γ * ‖X - Y‖
     c. The action `a` is no better than the best one:                                R11
          h2 : qval M Y s a ≤ bellman M Y s
     d. Finish:                                                                       R15
  2. Sup norm → one state. The bound is nonnegative by
     `mul_nonneg M.γ_nonneg (norm_nonneg _)`:                                         R12
  3. Norm of a number → absolute value → two inequalities:                            R13, R10
  4. `key V W s` and `key W V s`; in the second, turn `‖W - V‖` into `‖V - W‖`:       R14
  5. Split the `∧` and finish each half:                                              `constructor`, R15
-/
-- MILESTONE (optional: change or delete)
theorem bellman_lipschitz {S A : Type} [Fintype S] [Fintype A] [Nonempty A] (M : MDP S A)
    (V W : S → ℝ) : ‖bellman M V - bellman M W‖ ≤ M.γ * ‖V - W‖ := by
  -- WHY: `X Y` are arbitrary, so that `key` can be used with `V` and `W` swapped.
  have key : ∀ (X Y : S → ℝ) (s : S), bellman M X s ≤ bellman M Y s + M.γ * ‖X - Y‖ := by
    intro X Y s
    apply Finset.sup'_le
    intro a ha
    have h1 := (abs_le.mp (qval_close M X Y s a)).2
    have h2 : qval M Y s a ≤ bellman M Y s := Finset.le_sup' (qval M Y s) ha
    linarith
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg M.γ_nonneg (norm_nonneg _))]
  intro s
  rw [Real.norm_eq_abs, Pi.sub_apply, abs_le]
  have h1 := key V W s
  have h2 := key W V s
  rw [norm_sub_rev] at h2
  constructor
  · linarith
  · linarith

/- SKELETON · bellman_contracting   (after milestone 2)
  Replace the `sorry` by `by` and indented tactics.
  1. Split the contraction; `M.γ_lt_one` proves the first half:                       R16
  2. `LipschitzWith K f` says `dist (f x) (f y) ≤ K * dist x y` for all `x y`. Reduce to that inequality:
                                                                                      R17
       V W : S → ℝ ⊢ dist (bellman M V) (bellman M W) ≤ ↑(γNN M) * dist V W
  3. Both distances → norms. This only makes the goal readable; step 4 works without it:
                                                                                      R18
       ⊢ ‖bellman M V - bellman M W‖ ≤ ↑(γNN M) * ‖V - W‖
  4. This is milestone 2: `↑(γNN M)` is `M.γ` and `dist V W` is `‖V - W‖` by definition, and `exact` sees
     both.                                                                            `exact`
-/
-- BEGIN SPEC
theorem bellman_contracting {S A : Type} [Fintype S] [Fintype A] [Nonempty A] (M : MDP S A) :
    ContractingWith (γNN M) (bellman M) :=
-- END SPEC
  by
    refine ⟨M.γ_lt_one, LipschitzWith.of_dist_le_mul fun V W => ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    exact bellman_lipschitz M V W

/- SKELETON · value_iteration_converges   (after `bellman_contracting`)
  1. Name the contraction, then split the `∧`:
       hT : ContractingWith (γNN M) (bellman M)                                       `have`, `constructor`
  2. First part, `∃!`. Banach's theorem: a contraction of a nonempty complete metric space has exactly one
     fixed point. Offer that point:                                                   R19
     It is fixed, and every other fixed point equals it:                              R20, R21
  3. Second part: introduce `Vs hVs V0 k`. Then collect two facts:
     a. `k` rounds contract by the `k`-th power. Apply this to `V0` and `Vs`:         R22
          h : dist ((bellman M)^[k] V0) ((bellman M)^[k] Vs) ≤ ↑(γNN M ^ k) * dist V0 Vs
     b. `k` rounds leave `Vs` where it is:                                            R23
          hk : (bellman M)^[k] Vs = Vs
  4. Rewrite `h` with `hk`. Turning the distances into norms too only makes `h` readable:
                                                                                      `rw … at h`, R18
       h : ‖(bellman M)^[k] V0 - Vs‖ ≤ ↑(γNN M ^ k) * ‖V0 - Vs‖
  5. This is the goal by definition of the cast (and of the distance).                `exact`
-/
-- BEGIN SPEC
theorem value_iteration_converges {S A : Type} [Fintype S] [Fintype A] [Nonempty A] (M : MDP S A) :
    (∃! Vs, bellman M Vs = Vs) ∧
      ∀ Vs, bellman M Vs = Vs → ∀ (V0 : S → ℝ) (k : ℕ),
        ‖(bellman M)^[k] V0 - Vs‖ ≤ M.γ ^ k * ‖V0 - Vs‖ :=
-- END SPEC
  by
    have hT := bellman_contracting M
    constructor
    · refine ⟨hT.fixedPoint, ?_, ?_⟩
      · exact hT.fixedPoint_isFixedPt
      · intro W hW
        exact hT.fixedPoint_unique hW
    · intro Vs hVs V0 k
      have h := (hT.toLipschitzWith.iterate k).dist_le_mul V0 Vs
      have hk : (bellman M)^[k] Vs = Vs := Function.IsFixedPt.iterate hVs k
      rw [hk, dist_eq_norm, dist_eq_norm] at h
      exact h

/- SKELETON · eval_le_bellman   (milestone 3: the best action beats the action of `π`; used by milestone 4)
  1. `≤` between functions → one state `s`:                                           R24
       ⊢ evalOp M π V s ≤ bellman M V s
  2. The left side is `qval M V s (π s)`, one of the values in the maximum:           R11
-/
-- MILESTONE (optional: change or delete)
theorem eval_le_bellman {S A : Type} [Fintype S] [Fintype A] [Nonempty A] (M : MDP S A)
    (π : S → A) (V : S → ℝ) : evalOp M π V ≤ bellman M V := by
  intro s
  exact Finset.le_sup' (qval M V s) (Finset.mem_univ (π s))

/- SKELETON · dominated   (milestone 4: no policy beats `Vs`; used by `greedy_policy_optimal`)
  Idea: look at the state `m` where the gap `Vs - W` is smallest. If it is `≥ 0` there, it is so everywhere.
  1. `W ≤ Vs` → one state `s`. Since `s` exists, `S` is nonempty:                     R24, R25
  2. The state `m` with the smallest gap:                                             R26
       hm : ∀ (x : S), Vs m - W m ≤ Vs x - W x
  3. Both fixed-point equations at `m`, written with the action `π m`:
       h1 : M.R m (π m) + M.γ * ∑ s', M.P m (π m) s' * Vs s' ≤ Vs m                   milestone 3, R27, R28
       h2 : W m = M.R m (π m) + M.γ * ∑ s', M.P m (π m) s' * W s'                     R27
  4. The average gap after one step is at least the smallest gap:
       hsum : Vs m - W m ≤ ∑ s', M.P m (π m) s' * Vs s' - ∑ s', M.P m (π m) s' * W s'
     Three links:                                                                     R4
       Vs m - W m = ∑ s', M.P m (π m) s' * (Vs m - W m)                               R8
       … ≤ ∑ s', M.P m (π m) s' * (Vs s' - W s')                                      R6, R3, then hm
       … = the right side of hsum                                                     R1
  5. Multiply hsum by `M.γ`, then combine with h1 and h2 (the rewards cancel):        R29, R15
       hd : M.γ * (Vs m - W m) ≤ Vs m - W m
     Shortcut: `nlinarith [M.γ_nonneg]` finds this product by itself.                 R30
  6. `M.γ < 1` forces the smallest gap to be nonnegative:                             R30
       h0 : 0 ≤ Vs m - W m
  7. Go back from `m` to `s` with `hm s`:                                             R15
-/
-- MILESTONE (optional: change or delete)
theorem dominated {S A : Type} [Fintype S] [Fintype A] [Nonempty A] (M : MDP S A) {Vs W : S → ℝ}
    {π : S → A} (hVs : bellman M Vs = Vs) (hW : evalOp M π W = W) : W ≤ Vs := by
  intro s
  have : Nonempty S := ⟨s⟩
  obtain ⟨m, hm⟩ := Finite.exists_min fun x => Vs x - W x
  have h1 : M.R m (π m) + M.γ * ∑ s', M.P m (π m) s' * Vs s' ≤ Vs m :=
    (eval_le_bellman M π Vs m).trans_eq (congrFun hVs m)
  have h2 : W m = M.R m (π m) + M.γ * ∑ s', M.P m (π m) s' * W s' := (congrFun hW m).symm
  have hsum : Vs m - W m ≤ ∑ s', M.P m (π m) s' * Vs s' - ∑ s', M.P m (π m) s' * W s' := by
    calc Vs m - W m
        = ∑ s', M.P m (π m) s' * (Vs m - W m) := by rw [← Finset.sum_mul, M.P_sum, one_mul]
      _ ≤ ∑ s', M.P m (π m) s' * (Vs s' - W s') :=
          Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (hm s') (M.P_nonneg _ _ _)
      _ = ∑ s', M.P m (π m) s' * Vs s' - ∑ s', M.P m (π m) s' * W s' := by
          simp only [mul_sub, Finset.sum_sub_distrib]
  have hd : M.γ * (Vs m - W m) ≤ Vs m - W m := by
    have h := mul_le_mul_of_nonneg_left hsum M.γ_nonneg
    linarith
  -- WHY: `linarith` alone fails here: it does not multiply `M.γ < 1` by the unknown gap.
  have h0 : 0 ≤ Vs m - W m := by nlinarith [M.γ_lt_one]
  linarith [hm s]

/- SKELETON · greedy_exists   (milestone 5: a best action in every state; used by `greedy_policy_optimal`)
  1. State by state, some action attains the maximum:                                 R31
       h : ∀ (s : S), ∃ a, qval M V s a = bellman M V s
  2. One action per state → one function `π`:                                         R32
       π : S → A, hπ : ∀ (s : S), qval M V s (π s) = bellman M V s
  3. This `π` is the policy the goal asks for.                                        `exact`
-/
-- MILESTONE (optional: change or delete)
theorem greedy_exists {S A : Type} [Fintype S] [Fintype A] [Nonempty A] (M : MDP S A)
    (V : S → ℝ) : ∃ π : S → A, ∀ s, qval M V s (π s) = bellman M V s := by
  have h : ∀ s, ∃ a, qval M V s a = bellman M V s := by
    intro s
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (qval M V s)
    exact ⟨a, ha.symm⟩
  choose π hπ using h
  exact ⟨π, hπ⟩

/- SKELETON · greedy_policy_optimal   (after milestones 4 and 5)
  1. Split the `∧`. The first part is milestone 4.                                    `constructor`, `exact`
  2. Second part: take the policy of milestone 5 for `Vs`:                            `obtain`
       hπ : ∀ (s : S), qval M Vs s (π s) = bellman M Vs s
     Offer it. Its first property is `hπ`; left is                                    `refine ⟨π, hπ, ?_⟩`
       ⊢ evalOp M π Vs = Vs
  3. One state `s`; then two equations in a row, `hπ s` and `hVs` at `s`:             R33, R27
-/
-- BEGIN SPEC
theorem greedy_policy_optimal {S A : Type} [Fintype S] [Fintype A] [Nonempty A] (M : MDP S A)
    {Vs : S → ℝ} (hVs : bellman M Vs = Vs) :
    (∀ (π : S → A) (W : S → ℝ), evalOp M π W = W → W ≤ Vs) ∧
      ∃ π : S → A, (∀ s, qval M Vs s (π s) = bellman M Vs s) ∧ evalOp M π Vs = Vs :=
-- END SPEC
  by
    constructor
    · intro π W hW
      exact dominated M hVs hW
    · obtain ⟨π, hπ⟩ := greedy_exists M Vs
      refine ⟨π, hπ, ?_⟩
      funext s
      exact (hπ s).trans (congrFun hVs s)

end H224

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Contraction: for one action the rewards cancel, and an average of differences is at most the largest one. The
    maximum over actions keeps the bound. Convergence: Banach's theorem gives the fixed point; `k` rounds are a
    contraction with constant `γ ^ k`, and `Vs` does not move. Optimality: compare `Vs` with the value `W` of a
    policy at the state where `Vs - W` is smallest. There, `γ < 1` rules out a negative gap. For a policy
    that reaches `Vs`, pick a best action in each state.
H2. Milestone 1: prove `hdiff` (R1), then the chain R5, R6, R8. Milestone 2: prove `key` for arbitrary `X Y` (R9,
    R10, R11), then use it in both directions. `value_iteration_converges`: R20 and R21 for `∃!`, R22 and R23 for the
    rate. Milestone 4: `congrFun hVs m` and `congrFun hW m` are the equations at `m`; milestone 3 at `m` moves the
    first one to the action `π m`, so that both sums have the same weights. Milestone 5: R31 inside a
    `have h : ∀ s, ∃ a, …`, then R32.
H3. `hdiff`: `simp only [qval, mul_sub, Finset.sum_sub_distrib]`, then `ring`.
    Rate: `have h := (hT.toLipschitzWith.iterate k).dist_le_mul V0 Vs` and
    `have hk : (bellman M)^[k] Vs = Vs := Function.IsFixedPt.iterate hVs k`, then
    `rw [hk, dist_eq_norm, dist_eq_norm] at h`.
    Milestone 4: `h1` is `(eval_le_bellman M π Vs m).trans_eq (congrFun hVs m)`; `h2` is `(congrFun hW m).symm`;
    `hd` is `have h := mul_le_mul_of_nonneg_left hsum M.γ_nonneg`, then `linarith`; `h0` is
    `nlinarith [M.γ_lt_one]`.
    `greedy_policy_optimal` ends with `exact (hπ s).trans (congrFun hVs s)`.
-/
