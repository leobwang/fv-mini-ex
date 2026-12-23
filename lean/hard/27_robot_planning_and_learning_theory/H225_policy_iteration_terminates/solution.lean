/- H225 | Policy iteration terminates with an optimal policy | 1.5-2 h | MDP, policy iteration, Finite.exists_min, gcongr, StrictMono, Function.iterate, Fintype.card_le_of_injective, Finset.sup', mathlib
GOAL
  A finite Markov decision process `M` has states `S`, actions `A`, transition probabilities `M.P s a s'`,
  rewards `M.R s a` and a discount `M.γ` with `0 ≤ γ < 1`. A policy `π : S → A` picks an action in each state.
  `qval M V s a = R s a + γ * ∑ s', P s a s' * V s'` is the worth of taking `a` in `s` and then collecting `V`.
  `Vof π : S → ℝ` is the value of `π`: it satisfies `evalOp M π (Vof π) = Vof π`, that is,
  `Vof π s = qval M (Vof π) s (π s)` in every state. `bellman M V s` is the largest `qval M V s a` over all `a`.
  Policy iteration replaces `π` by `improve π` again and again. `improve π s` is a best action in `s` under
  `Vof π`, and it is the old action `π s` whenever that one is already a best action (ties keep the old action).
  Let `π_k = improve^[k] π0` be the policy after `k` rounds from `π0`. Prove: for some `k`, at most the number of
  policies, `π_k` no longer changes, its value solves the Bellman equation `bellman M V = V`, and no policy has a
  larger value in any state.

GUIDE
  Entries R1–R35: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
  Five milestones (helper theorems) come before the main theorem. Prove them in order, or use your own.
-/
import Mathlib

namespace H225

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

/- SKELETON · comparison   (milestone 1: used by milestones 2 and 5)
  Suppose `X s ≤ qval M X s (π s)` and `qval M Y s (π s) ≤ Y s` in every state `s`. Then `X ≤ Y`.
  Idea: look at the state `m` where `Y - X` is smallest. If the gap is `≥ 0` there, it is `≥ 0` everywhere.
  1. `X ≤ Y` → one state `s`. Since `s` exists, `S` is nonempty:                      R1, R2
  2. Take the state `m` with the smallest gap:                                        R3
       hm : ∀ (x : S), Y m - X m ≤ Y x - X x
  3. The two hypotheses at `m`, with the sums visible:                                R4
       h1 : X m ≤ M.R m (π m) + M.γ * ∑ s', M.P m (π m) s' * X s'
       h2 : M.R m (π m) + M.γ * ∑ s', M.P m (π m) s' * Y s' ≤ Y m
  4. The average gap after one step is at least the smallest gap:
       hsum : Y m - X m ≤ ∑ s', M.P m (π m) s' * Y s' - ∑ s', M.P m (π m) s' * X s'
     A chain of three links:                                                          R5
       Y m - X m = ∑ s', M.P m (π m) s' * (Y m - X m)     (`M.P_sum`: they add to 1)  R6, one_mul
       … ≤ ∑ s', M.P m (π m) s' * (Y s' - X s')                                       R7, R8, then hm
       … = ∑ s', M.P m (π m) s' * Y s' - ∑ s', M.P m (π m) s' * X s'                  R9
  5. Multiply hsum by `M.γ` (it is nonnegative by `M.γ_nonneg`):                      R10
       hd : M.γ * (Y m - X m) ≤ M.γ * (∑ s', M.P m (π m) s' * Y s' - ∑ s', M.P m (π m) s' * X s')
  6. h1, h2 and hd together: the rewards cancel.                                      R11
       hgap : M.γ * (Y m - X m) ≤ Y m - X m
     Since `γ < 1`, the gap is not negative:                                          R12
       h0 : 0 ≤ Y m - X m
  7. Go back from `m` to `s` with `hm s`:                                             R11
-/
-- MILESTONE (optional: change or delete)
theorem comparison {S A : Type} [Fintype S] (M : MDP S A) (π : S → A) {X Y : S → ℝ}
    (hX : ∀ s, X s ≤ qval M X s (π s)) (hY : ∀ s, qval M Y s (π s) ≤ Y s) : X ≤ Y := by
  intro s
  have : Nonempty S := ⟨s⟩
  obtain ⟨m, hm⟩ := Finite.exists_min fun x => Y x - X x
  have h1 : X m ≤ M.R m (π m) + M.γ * ∑ s', M.P m (π m) s' * X s' := hX m
  have h2 : M.R m (π m) + M.γ * ∑ s', M.P m (π m) s' * Y s' ≤ Y m := hY m
  have hsum : Y m - X m
      ≤ ∑ s', M.P m (π m) s' * Y s' - ∑ s', M.P m (π m) s' * X s' := by
    calc Y m - X m
        = ∑ s', M.P m (π m) s' * (Y m - X m) := by rw [← Finset.sum_mul, M.P_sum, one_mul]
      _ ≤ ∑ s', M.P m (π m) s' * (Y s' - X s') :=
          Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (hm s') (M.P_nonneg _ _ _)
      _ = ∑ s', M.P m (π m) s' * Y s' - ∑ s', M.P m (π m) s' * X s' := by
          simp only [mul_sub, Finset.sum_sub_distrib]
  have hd := mul_le_mul_of_nonneg_left hsum M.γ_nonneg
  have hgap : M.γ * (Y m - X m) ≤ Y m - X m := by linarith
  have h0 : 0 ≤ Y m - X m := by nlinarith [M.γ_lt_one]
  linarith [hm s]

/- SKELETON · improve_mono   (milestone 2: used by milestone 3)
  One improvement step never lowers the value.
  1. Milestone 1. Which policy, which `X` and which `Y`? Two goals, each at one state `s`:   R13
       ⊢ Vof π s ≤ qval M (Vof π) s (improve π s)
       ⊢ qval M (Vof (improve π)) s (improve π s) ≤ Vof (improve π) s
  2. First goal: replace `Vof π s` by a `qval`, with the value equation of `π` at `s`:       R14, R15
     What is left is `hgreedy` at one action.
  3. Second goal: the value equation of `improve π` at `s`, as an inequality:                R14, R16
-/
-- MILESTONE (optional: change or delete)
theorem improve_mono {S A : Type} [Fintype S] (M : MDP S A) {Vof : (S → A) → S → ℝ}
    {improve : (S → A) → S → A} (hVof : ∀ π, evalOp M π (Vof π) = Vof π)
    (hgreedy : ∀ π s a, qval M (Vof π) s a ≤ qval M (Vof π) s (improve π s)) (π : S → A) :
    Vof π ≤ Vof (improve π) := by
  refine comparison M (improve π) (fun s => ?_) (fun s => ?_)
  · exact (congrFun (hVof π) s).symm.trans_le (hgreedy π s (π s))
  · exact (congrFun (hVof (improve π)) s).le

/- SKELETON · improve_strict   (milestone 3: used by the main theorem)
  If the policy changes, its value goes up strictly in some state. Here the tie rule `hkeep` is needed.
  1. Milestone 2 as a fact:
       hmono : Vof π ≤ Vof (improve π)
  2. The two policies differ in some state `s`:                                       R17
       hs : improve π s ≠ π s
  3. In that state the new action is strictly better one step ahead. Suppose not;
     then `hkeep` contradicts hs:                                                     R18
       hgain : qval M (Vof π) s (π s) < qval M (Vof π) s (improve π s)
  4. `qval` grows with the value function. Unfold it, put `hγ : 0 ≤ M.γ` into the
     context, and strip what both sides share:                                        R19, R20
       hq : qval M (Vof π) s (improve π s) ≤ qval M (Vof (improve π)) s (improve π s)
       after R20:  ⊢ 0 ≤ M.P s (improve π s) s'    and    ⊢ Vof π s' ≤ Vof (improve π) s'
  5. `<` between functions is `≤` plus one strict state. That state is `s`:           R21
       ⊢ Vof π s < Vof (improve π) s
  6. A chain: value equation, hgain, hq, value equation:                              R5, R14
-/
-- MILESTONE (optional: change or delete)
theorem improve_strict {S A : Type} [Fintype S] (M : MDP S A) {Vof : (S → A) → S → ℝ}
    {improve : (S → A) → S → A} (hVof : ∀ π, evalOp M π (Vof π) = Vof π)
    (hgreedy : ∀ π s a, qval M (Vof π) s a ≤ qval M (Vof π) s (improve π s))
    (hkeep : ∀ π s, qval M (Vof π) s (improve π s) ≤ qval M (Vof π) s (π s) → improve π s = π s)
    {π : S → A} (hne : improve π ≠ π) : Vof π < Vof (improve π) := by
  have hmono := improve_mono M hVof hgreedy π
  obtain ⟨s, hs⟩ := Function.ne_iff.mp hne
  -- WHY: without the tie rule, `improve` could swap one best action for another forever.
  have hgain : qval M (Vof π) s (π s) < qval M (Vof π) s (improve π s) := by
    by_contra h
    exact hs (hkeep π s (not_lt.mp h))
  have hq : qval M (Vof π) s (improve π s) ≤ qval M (Vof (improve π)) s (improve π s) := by
    unfold qval
    have hγ := M.γ_nonneg
    gcongr with s' _
    · exact M.P_nonneg s (improve π s) s'
    · exact hmono s'
  refine Pi.lt_def.mpr ⟨hmono, s, ?_⟩
  calc Vof π s = qval M (Vof π) s (π s) := (congrFun (hVof π) s).symm
    _ < qval M (Vof π) s (improve π s) := hgain
    _ ≤ qval M (Vof (improve π)) s (improve π s) := hq
    _ = Vof (improve π) s := congrFun (hVof (improve π)) s

/- SKELETON · chain_injective   (milestone 4: used by the main theorem)
  No MDP here: `Pol` is any type, `val` gives each element a value, and every real change raises the value. If the
  first `N + 1` iterates all still change, then they are pairwise different.
  1. The values of the iterates increase strictly:
       hmono : StrictMono fun i : Fin (N + 1) => val (improve^[i] π0)
     a. Compare neighbours only:                                                      R22
          i : Fin N ⊢ val (improve^[↑i.castSucc] π0) < val (improve^[↑i.succ] π0)
     b. Turn the two indices into numbers:                                            R23
          ⊢ val (improve^[↑i] π0) < val (improve^[↑i + 1] π0)
     c. Iterate number `i + 1` is one more `improve`:                                 R24
          ⊢ val (improve^[↑i] π0) < val (improve (improve^[↑i] π0))
     d. This is `hstrict` at `improve^[↑i] π0`. It asks for `hun` at `i`; the bound
        `↑i ≤ N` is `i.isLt.le`.
  2. Strictly increasing → injective:                                                 R25
     If the values differ, the policies differ:                                       R26
-/
-- MILESTONE (optional: change or delete)
theorem chain_injective {Pol S : Type} {val : Pol → S → ℝ} {improve : Pol → Pol}
    (hstrict : ∀ π, improve π ≠ π → val π < val (improve π)) {π0 : Pol} {N : ℕ}
    (hun : ∀ i ≤ N, improve (improve^[i] π0) ≠ improve^[i] π0) :
    Function.Injective fun i : Fin (N + 1) => improve^[i] π0 := by
  have hmono : StrictMono fun i : Fin (N + 1) => val (improve^[i] π0) := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    simp only [Fin.val_castSucc, Fin.val_succ]
    rw [Function.iterate_succ_apply']
    exact hstrict _ (hun i i.isLt.le)
  exact Function.Injective.of_comp hmono.injective

/- SKELETON · stable_optimal   (milestone 5: used by the main theorem)
  A policy that `improve` leaves alone is optimal.
  1. No action beats the value of `π`:
       hbest : ∀ (s : S) (a : A), qval M (Vof π) s a ≤ Vof π s
     `hgreedy π s a`, then replace `improve π` by `π`, then the value equation:       R27, R14, R28
  2. Split the `∧`:                                                                   `constructor`
  3. Bellman equation: one state, then two inequalities:                              R29
       ⊢ bellman M (Vof π) s ≤ Vof π s      every action is bounded:                  R30, hbest
       ⊢ Vof π s ≤ bellman M (Vof π) s      value equation, then one action:          R14, R15, R31
  4. Domination: for any `π'`, milestone 1 again. Now `π'` is the policy; which `X`
     and which `Y`?                                                                   R13, R14, R16, hbest
-/
-- MILESTONE (optional: change or delete)
theorem stable_optimal {S A : Type} [Fintype S] [Fintype A] [Nonempty A] (M : MDP S A)
    {Vof : (S → A) → S → ℝ} {improve : (S → A) → S → A}
    (hVof : ∀ π, evalOp M π (Vof π) = Vof π)
    (hgreedy : ∀ π s a, qval M (Vof π) s a ≤ qval M (Vof π) s (improve π s))
    {π : S → A} (hst : improve π = π) :
    bellman M (Vof π) = Vof π ∧ ∀ π', Vof π' ≤ Vof π := by
  have hbest : ∀ s a, qval M (Vof π) s a ≤ Vof π s := by
    intro s a
    have h := hgreedy π s a
    rw [hst] at h
    exact h.trans_eq (congrFun (hVof π) s)
  constructor
  · funext s
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun a _ => hbest s a
    · exact (congrFun (hVof π) s).symm.trans_le (Finset.le_sup' (qval M (Vof π) s) (Finset.mem_univ _))
  · intro π'
    refine comparison M π' (fun s => ?_) (fun s => ?_)
    · exact (congrFun (hVof π') s).ge
    · exact hbest s (π' s)

/- SKELETON · policy_iteration_terminates   (after milestones 3, 4 and 5)
  Replace the `sorry` by `by` and indented tactics.
  1. First only the stable policy:
       hstable : ∃ k ≤ Fintype.card (S → A), improve (improve^[k] π0) = improve^[k] π0
     a. Suppose there is none, and move the negation inside:                          R18, R32
          h : ∀ k ≤ Fintype.card (S → A), improve (improve^[k] π0) ≠ improve^[k] π0
     b. Milestone 3 for all policies at once, as a named fact:
          hstrict : ∀ (π : S → A), improve π ≠ π → Vof π < Vof (improve π)
     c. Milestone 4 with hstrict and h. What is `N`?
          hinj : Function.Injective fun i => improve^[↑i] π0
     d. An injective function needs enough room (pigeonhole):                         R33, R34
          hcard : Fintype.card (S → A) + 1 ≤ Fintype.card (S → A)
        That is impossible:                                                           R35
  2. Unpack hstable, reuse its `k`, and take the rest from milestone 5:               `obtain`, `exact`
-/
-- BEGIN SPEC
theorem policy_iteration_terminates {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    (M : MDP S A) (Vof : (S → A) → S → ℝ) (improve : (S → A) → S → A)
    (hVof : ∀ π, evalOp M π (Vof π) = Vof π)
    (hgreedy : ∀ π s a, qval M (Vof π) s a ≤ qval M (Vof π) s (improve π s))
    (hkeep : ∀ π s, qval M (Vof π) s (improve π s) ≤ qval M (Vof π) s (π s) → improve π s = π s)
    (π0 : S → A) :
    ∃ k ≤ Fintype.card (S → A),
      improve (improve^[k] π0) = improve^[k] π0 ∧
      bellman M (Vof (improve^[k] π0)) = Vof (improve^[k] π0) ∧
      ∀ π', Vof π' ≤ Vof (improve^[k] π0) :=
-- END SPEC
  by
    have hstable : ∃ k ≤ Fintype.card (S → A), improve (improve^[k] π0) = improve^[k] π0 := by
      by_contra h
      push Not at h
      have hstrict : ∀ π, improve π ≠ π → Vof π < Vof (improve π) :=
        fun π hne => improve_strict M hVof hgreedy hkeep hne
      have hinj := chain_injective hstrict h
      have hcard := Fintype.card_le_of_injective _ hinj
      rw [Fintype.card_fin] at hcard
      omega
    obtain ⟨k, hk, hst⟩ := hstable
    exact ⟨k, hk, hst, stable_optimal M hVof hgreedy hst⟩

open Classical in
/-- Not part of the exercise: the hypotheses on `improve` can be met. Take a best action in each state, but keep
the old one if it is just as good. -/
theorem tie_keeping_exists {S A : Type} [Fintype S] [Fintype A] [Nonempty A] (M : MDP S A)
    (Vof : (S → A) → S → ℝ) : ∃ improve : (S → A) → S → A,
      (∀ π s a, qval M (Vof π) s a ≤ qval M (Vof π) s (improve π s)) ∧
      (∀ π s, qval M (Vof π) s (improve π s) ≤ qval M (Vof π) s (π s) → improve π s = π s) := by
  choose best hbest using fun π s => Finite.exists_max (qval M (Vof π) s)
  refine ⟨fun π s => if qval M (Vof π) s (best π s) ≤ qval M (Vof π) s (π s) then π s else best π s,
    fun π s a => ?_, fun π s h => ?_⟩ <;> dsimp only at *
  · split_ifs with hc
    · exact (hbest π s a).trans hc
    · exact hbest π s a
  · split_ifs at h ⊢ with hc
    · rfl
    · exact absurd h hc

end H225

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. There are only finitely many policies, so it is enough that no policy comes back. Values never go down, and
    whenever the policy really changes, the value goes up strictly in some state (that is what the tie rule is for).
    So the policies `π_0, π_1, …` stay pairwise different until one is stable. For a stable policy, "best action
    under my own value" is the Bellman equation. No limits are needed anywhere.
H2. Milestone 1 is the worst-gap argument: R3 on `Y x - X x`, then the `calc` for `hsum`, then R10–R12.
    Milestone 2 uses it with the policy `improve π`, `X = Vof π`, `Y = Vof (improve π)`; milestone 5 with the
    policy `π'`, `X = Vof π'`, `Y = Vof π`. Milestone 3: R17–R21. Milestone 4: R22–R26; W3 has the same shape.
    Main theorem: contradiction (R32), milestone 4 with `N = Fintype.card (S → A)`, then R33–R35.
H3. Milestone 1: `Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (hm s') (M.P_nonneg _ _ _)`;
    `hgap` by `linarith`, then `h0` by `nlinarith [M.γ_lt_one]`.
    Milestone 2, first goal: `(congrFun (hVof π) s).symm.trans_le (hgreedy π s (π s))`.
    Milestone 3: `hgain` is `by_contra h`, then `hs (hkeep π s (not_lt.mp h))`.
    Milestone 4: `exact hstrict _ (hun i i.isLt.le)`, and at the end
    `Function.Injective.of_comp hmono.injective`.
    Main: `chain_injective hstrict h`, then `Fintype.card_le_of_injective _ hinj`.
-/
