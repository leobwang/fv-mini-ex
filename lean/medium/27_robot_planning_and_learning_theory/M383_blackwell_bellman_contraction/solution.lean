/- M383 | Blackwell's conditions make the Bellman optimality operator a contraction | 15-20 min | MDP, Bellman optimality operator, Finset.sup', gcongr, sup norm, Pi order, mathlib
GOAL
  A finite Markov decision process `M` has states `S`, actions `A`, transition probabilities `M.P s a s'`,
  rewards `M.R s a` and a discount `M.γ` with `0 ≤ γ < 1`. For `V : S → ℝ`, `qval M V s a` is the reward for `a`
  in `s` plus `γ` times the expected `V` of the next state, and `bellman M V s` is the largest `qval M V s a` over
  all actions `a`. Prove Blackwell's two conditions, where `V ≤ W` means `V s ≤ W s` in every state:
    monotone      a larger `V` gives a larger backup:     V ≤ W → bellman M V ≤ bellman M W
    discounting   adding a constant `c` to `V` adds `γ * c` to the backup
  Then prove Blackwell's theorem: ANY map `T` from value functions to value functions that has these two
  properties shrinks distances by the factor `γ`: `‖T V - T W‖ ≤ γ * ‖V - W‖`, with `‖V‖ = max over s of |V s|`.
  Last, apply it to `T = bellman M`.
  (`evalOp M π V s`, the backup under a fixed choice of actions `π : S → A`, belongs to the same vocabulary; no
  theorem here uses it.)

GUIDE
  Entries R1–R19: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M383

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

/- SKELETON · bellman_mono
  1. One state `s`, then unfold `bellman`, so that two maxima appear:                R1, R2
       ⊢ Finset.univ.sup' ⋯ (qval M V s) ≤ Finset.univ.sup' ⋯ (qval M W s)
  2. Left maximum: bound every action `a` (`ha` says that `a` is an action):         R3
       ⊢ qval M V s a ≤ Finset.univ.sup' ⋯ (qval M W s)
  3. Right maximum: it is at least its value at the same `a`:                        R4
       ⊢ qval M V s a ≤ qval M W s a
  4. Unfold `qval`, and put `hγ : 0 ≤ M.γ` into the context for the next step:       R2, `have`
  5. Strip everything the two sides share:                                           R5
       ⊢ 0 ≤ M.P s a s'          and          ⊢ V s' ≤ W s'
     The first is `M.P_nonneg s a s'`; the second is `h` at the state `s'`.
-/
-- BEGIN SPEC
theorem bellman_mono {S A : Type} [Fintype S] [Fintype A] [Nonempty A] (M : MDP S A) {V W : S → ℝ}
    (h : V ≤ W) : bellman M V ≤ bellman M W :=
-- END SPEC
  by
    intro s
    unfold bellman
    apply Finset.sup'_le
    intro a ha
    refine le_trans ?_ (Finset.le_sup' (qval M W s) ha)
    unfold qval
    have hγ := M.γ_nonneg  -- WHY: without it `gcongr` leaves `0 ≤ M.γ` as a third goal
    gcongr with s' _
    · exact M.P_nonneg s a s'
    · exact h s'

/- SKELETON · bellman_add_const
  1. One state `s`, then unfold `bellman`:                                           R6, R2
  2. Move `+ M.γ * c` inside the maximum on the right:                               R7
       ⊢ Finset.univ.sup' ⋯ (qval M (fun s => V s + c) s) = Finset.univ.sup' ⋯ fun i => qval M V s i + M.γ * c
  3. Equal functions have equal maxima. Then one action `a`:                         R8, R6
       ⊢ qval M (fun s => V s + c) s a = qval M V s a + M.γ * c
  4. Unfold `qval` and split the sum, in one `simp only`:                            R2, R9
       ⊢ M.R s a + (M.γ * ∑ x, M.P s a x * V x + M.γ * ∑ x, M.P s a x * c)
           = M.R s a + M.γ * ∑ x, M.P s a x * V x + M.γ * c
  5. Pull `c` out of the last sum; the probabilities add up to 1:                    R10, rw [M.P_sum]
  6. Both sides are now the same up to ring laws:                                    R11
-/
-- BEGIN SPEC
theorem bellman_add_const {S A : Type} [Fintype S] [Fintype A] [Nonempty A] (M : MDP S A)
    (V : S → ℝ) (c : ℝ) :
    bellman M (fun s => V s + c) = fun s => bellman M V s + M.γ * c :=
-- END SPEC
  by
    funext s
    unfold bellman
    rw [Finset.sup'_add]
    congr 1
    funext a
    simp only [qval, mul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, M.P_sum]
    ring

/- SKELETON · blackwell_contraction
  1. One half of the claim, for ARBITRARY `X` and `Y`, so that you can use it twice:
       key : ∀ (X Y : S → ℝ) (s : S), T X s ≤ T Y s + γ * ‖X - Y‖
     a. `X` is at most `Y` raised by the constant `‖X - Y‖`:                         R1
          hle : X ≤ fun s => Y s + ‖X - Y‖
        At one state: a coordinate is at most the norm; norm → absolute value;
        the upper half of the absolute value; finish.                                R12 → R13 → R14 → R18
     b. Monotonicity at `s`, `hmono _ _ hle s`; then discounting, `hdisc`:           R15, R16
          h : T X s ≤ (fun s => T Y s + γ * ‖X - Y‖) s
        This is the goal of `key` by definition, so `exact h` closes it.
  2. Sup norm → one state `s`. The bound is nonnegative by
     `mul_nonneg hγ (norm_nonneg _)`:                                                R17
  3. Norm → absolute value → two inequalities:                                       R13, R14
       ⊢ -(γ * ‖V - W‖) ≤ T V s - T W s ∧ T V s - T W s ≤ γ * ‖V - W‖
  4. Use `key` in both directions, and turn `‖W - V‖` into `‖V - W‖`:                R15, R16 (`norm_sub_rev`)
       h1 : T V s ≤ T W s + γ * ‖V - W‖
       h2 : T W s ≤ T V s + γ * ‖V - W‖
  5. Split the `∧` and finish each half:                                             `constructor`, R18
-/
-- BEGIN SPEC
/-- Blackwell's theorem: a monotone map `T` that discounts constants by `γ` is a `γ`-contraction. -/
theorem blackwell_contraction {S : Type} [Fintype S] {γ : ℝ} (hγ : 0 ≤ γ) {T : (S → ℝ) → S → ℝ}
    (hmono : ∀ V W : S → ℝ, V ≤ W → T V ≤ T W)
    (hdisc : ∀ (V : S → ℝ) (c : ℝ), T (fun s => V s + c) = fun s => T V s + γ * c)
    (V W : S → ℝ) : ‖T V - T W‖ ≤ γ * ‖V - W‖ :=
-- END SPEC
  by
    have key : ∀ (X Y : S → ℝ) (s : S), T X s ≤ T Y s + γ * ‖X - Y‖ := by
      intro X Y s
      have hle : X ≤ fun s => Y s + ‖X - Y‖ := by
        intro s
        have h1 := norm_le_pi_norm (X - Y) s
        rw [Real.norm_eq_abs, Pi.sub_apply] at h1
        have h2 := (abs_le.mp h1).2
        linarith
      have h := hmono _ _ hle s
      rw [hdisc] at h
      exact h
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hγ (norm_nonneg _))]
    intro s
    rw [Real.norm_eq_abs, Pi.sub_apply, abs_le]
    have h1 := key V W s
    have h2 := key W V s
    rw [norm_sub_rev] at h2
    constructor
    · linarith
    · linarith

/- SKELETON · bellman_contraction
  1. Apply `blackwell_contraction`. Lean finds `T = bellman M` and leaves its three hypotheses:   R19
       ⊢ 0 ≤ M.γ
       ⊢ ∀ (V W : S → ℝ), V ≤ W → bellman M V ≤ bellman M W
       ⊢ ∀ (V : S → ℝ) (c : ℝ), (bellman M fun s => V s + c) = fun s => bellman M V s + M.γ * c
  2. The first is a field of `M`. The other two are the first two theorems:                       `intro`, `exact`
-/
-- BEGIN SPEC
theorem bellman_contraction {S A : Type} [Fintype S] [Fintype A] [Nonempty A] (M : MDP S A)
    (V W : S → ℝ) : ‖bellman M V - bellman M W‖ ≤ M.γ * ‖V - W‖ :=
-- END SPEC
  by
    apply blackwell_contraction
    · exact M.γ_nonneg
    · intro V W h
      exact bellman_mono M h
    · exact bellman_add_const M

end M383

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Monotone: for each action, a larger `V` gives a larger expected value, so the best action does too.
    Discounting: the probabilities add up to 1, so `c` contributes `γ * c` to every action, and the maximum
    moves up by exactly that. Contraction: raise `W` by the constant `‖V - W‖`. The result lies above `V`.
    Apply the two conditions to that, then swap the roles of `V` and `W`. The last theorem is a special case.
H2. Monotone: R1–R4 leave one action, and R5 reduces that to two short goals (`qval` must be unfolded). Discounting:
    R7 is what lets R8 compare the two maxima. Contraction: prove `key` for arbitrary `X Y` first; its `c` is
    `‖X - Y‖`. Then R17, R13, R14 leave two inequalities, which are `key V W s` and `key W V s`.
    For `bellman M`: R19, then the first two theorems.
H3. Monotone: `refine le_trans ?_ (Finset.le_sup' (qval M W s) ha)`, and later `gcongr with s' _`.
    Discounting: `rw [Finset.sup'_add]; congr 1; funext a`, then
    `simp only [qval, mul_add, Finset.sum_add_distrib]`, `rw [← Finset.sum_mul, M.P_sum]`, `ring`.
    Contraction: inside `key`, `have h := hmono _ _ hle s`, then `rw [hdisc] at h`.
    Inside `hle`, the upper half is `(abs_le.mp h1).2`, where `h1 : |X s - Y s| ≤ ‖X - Y‖`.
    For `bellman M`: `apply blackwell_contraction`; the second goal is `intro V W h; exact bellman_mono M h`.
-/
