/- M384 | The policy improvement theorem | 15-20 min | MDP, policy value, Finite.exists_min, Pi order, Finset sums, nlinarith, Finset.sup', mathlib
GOAL
  A finite Markov decision process `M` has states `S`, actions `A`, transition probabilities `M.P s a s'`,
  rewards `M.R s a` and a discount `M.γ` with `0 ≤ γ < 1`. A policy `π : S → A` picks an action in each state.
  `qval M V s a = R s a + γ * ∑ s', P s a s' * V s'` is the worth of taking `a` in `s` and then collecting `V`.
  The value of `π` is the `V : S → ℝ` with `evalOp M π V = V`, that is, `V s = qval M V s (π s)` in every state.
  `bellman M V s` is the largest `qval M V s a` over all actions `a`.
  Let `V` be the value of `π` and `V'` the value of `π'`. Prove: if taking the action of `π'` for one step and
  then collecting `V` is never worse than following `π`, then `V ≤ V'` in every state. Conclude the same for a
  `π'` that is greedy for `V` (it picks a best action under `V`). So one greedy step never makes a policy worse.

GUIDE
  Entries R1–R17: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M384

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

/- SKELETON · policy_improvement
  Idea: look at the state `m` where `V' - V` is smallest. If the gap is `≥ 0` there, it is `≥ 0` everywhere.
  1. `V ≤ V'` → one state `s`. Since `s` exists, `S` is nonempty:                     R1, R2
  2. Take the state `m` with the smallest gap:                                       R3
       hm : ∀ (x : S), V' m - V m ≤ V' x - V x
  3. Open the two value equations at `m`. Both sums get the weights of the action `π' m`:
       h1 : V' m = M.R m (π' m) + M.γ * ∑ s', M.P m (π' m) s' * V' s'                R4, R5
       h2 : V m ≤ M.R m (π' m) + M.γ * ∑ s', M.P m (π' m) s' * V s'                  R4, R5, R6 with `himp m`
  4. The average gap after one step is at least the smallest gap:
       hsum : V' m - V m ≤ ∑ s', M.P m (π' m) s' * V' s' - ∑ s', M.P m (π' m) s' * V s'
     A chain of three links:                                                         R7
       V' m - V m = ∑ s', M.P m (π' m) s' * (V' m - V m)    (`M.P_sum`: they add to 1)  R8, one_mul
       … ≤ ∑ s', M.P m (π' m) s' * (V' s' - V s')                                    R9, R10, then hm
       … = ∑ s', M.P m (π' m) s' * V' s' - ∑ s', M.P m (π' m) s' * V s'              R11
  5. Multiply hsum by `M.γ`, then subtract h2 from h1 (the rewards cancel):          R12, R13
       hd : M.γ * (V' m - V m) ≤ V' m - V m
  6. Since `M.γ < 1`, this forces the smallest gap to be nonnegative:                R14
       h0 : 0 ≤ V' m - V m
  7. Go back from `m` to `s` with `hm s`:                                            R13
-/
-- BEGIN SPEC
theorem policy_improvement {S A : Type} [Fintype S] (M : MDP S A) (π π' : S → A) {V V' : S → ℝ}
    (hV : evalOp M π V = V) (hV' : evalOp M π' V' = V')
    (himp : ∀ s, qval M V s (π s) ≤ qval M V s (π' s)) : V ≤ V' :=
-- END SPEC
  by
    intro s
    have : Nonempty S := ⟨s⟩
    obtain ⟨m, hm⟩ := Finite.exists_min fun x => V' x - V x
    have h1 : V' m = M.R m (π' m) + M.γ * ∑ s', M.P m (π' m) s' * V' s' :=
      (congrFun hV' m).symm
    -- WHY: `himp m` moves `V m` to the action `π' m`, so that h1 and h2 have the same rewards and weights.
    have h2 : V m ≤ M.R m (π' m) + M.γ * ∑ s', M.P m (π' m) s' * V s' :=
      (congrFun hV m).symm.trans_le (himp m)
    have hsum : V' m - V m
        ≤ ∑ s', M.P m (π' m) s' * V' s' - ∑ s', M.P m (π' m) s' * V s' := by
      calc V' m - V m
          = ∑ s', M.P m (π' m) s' * (V' m - V m) := by rw [← Finset.sum_mul, M.P_sum, one_mul]
        _ ≤ ∑ s', M.P m (π' m) s' * (V' s' - V s') :=
            Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (hm s') (M.P_nonneg _ _ _)
        _ = ∑ s', M.P m (π' m) s' * V' s' - ∑ s', M.P m (π' m) s' * V s' := by
            simp only [mul_sub, Finset.sum_sub_distrib]
    have hd : M.γ * (V' m - V m) ≤ V' m - V m := by
      have h := mul_le_mul_of_nonneg_left hsum M.γ_nonneg
      linarith
    have h0 : 0 ≤ V' m - V m := by nlinarith [M.γ_lt_one]
    linarith [hm s]

/- SKELETON · greedy_improvement
  1. Use the first theorem. Only its hypothesis `himp` is left, at one state `s`:    R15
       ⊢ qval M V s (π s) ≤ qval M V s (π' s)
  2. The greedy action attains the maximum:                                          R16
       ⊢ qval M V s (π s) ≤ bellman M V s
  3. One action is at most the maximum over all actions:                             R17
-/
-- BEGIN SPEC
theorem greedy_improvement {S A : Type} [Fintype S] [Fintype A] [Nonempty A] (M : MDP S A)
    (π π' : S → A) {V V' : S → ℝ} (hV : evalOp M π V = V) (hV' : evalOp M π' V' = V')
    (hgreedy : ∀ s, qval M V s (π' s) = bellman M V s) : V ≤ V' :=
-- END SPEC
  by
    refine policy_improvement M π π' hV hV' fun s => ?_
    rw [hgreedy s]
    exact Finset.le_sup' (qval M V s) (Finset.mem_univ _)

end M384

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. No limits and no iteration are needed. Let `d` be the smallest value of `V' s - V s`. An average of gaps is
    at least `d`, and one step of the two value equations gives `d ≥ γ * d`. What does `γ < 1` say about `d`?
H2. Get the state `m` of the smallest gap from R3. `congrFun hV' m` is the value equation at `m`, and
    `himp m` switches `V m` to the action `π' m` (R6), so both sums have the same weights. Prove `hsum` with
    the `calc` of step 4, then finish with R12, R13, R14. Second theorem: R15 with `policy_improvement`.
H3. `h1` is `(congrFun hV' m).symm`; `h2` is `(congrFun hV m).symm.trans_le (himp m)`.
    First link of `hsum`: `rw [← Finset.sum_mul, M.P_sum, one_mul]`. Middle link:
    `Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (hm s') (M.P_nonneg _ _ _)`.
    `hd`: `have h := mul_le_mul_of_nonneg_left hsum M.γ_nonneg`, then `linarith`.
    `h0`: `nlinarith [M.γ_lt_one]`. Greedy: `exact Finset.le_sup' (qval M V s) (Finset.mem_univ _)`.
-/
