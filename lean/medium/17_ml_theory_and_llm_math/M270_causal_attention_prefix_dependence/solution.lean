/- M270 | Causal attention sees only the past, and stacking preserves it | 15-20 min | causal attention, transformer, Matrix.mulVec, dotProduct, Finset.filter, Finset.sum_filter, Finset.sum_congr, Finset.sum_pos, split_ifs, list induction, mathlib
GOAL
  Over ℝ (reals, never floats), with tokens `X : Fin T → Fin d → ℝ` and `d × d` matrices `Wq Wk Wv`: `w Wq Wk X t j`
  is the softmax weight of key `j` for query `t` (0 for `j > t`), `attn … X t = ∑ j, w … • (Wv *ᵥ X j)`, and `Causal T F`
  says `F X t` sees only `X 0, …, X t`. Prove: weights sum to 1; attn, a residual block, a stack of causal layers are causal.

GUIDE
  Entries R1–R19: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

open Finset Real Matrix

namespace M270

-- BEGIN SPEC
noncomputable def score {T d : ℕ} (Wq Wk : Matrix (Fin d) (Fin d) ℝ) (X : Fin T → Fin d → ℝ)
    (t j : Fin T) : ℝ :=
  (Wq *ᵥ X t) ⬝ᵥ (Wk *ᵥ X j)

noncomputable def w {T d : ℕ} (Wq Wk : Matrix (Fin d) (Fin d) ℝ) (X : Fin T → Fin d → ℝ)
    (t j : Fin T) : ℝ :=
  if j ≤ t then exp (score Wq Wk X t j) / ∑ k ∈ univ.filter (· ≤ t), exp (score Wq Wk X t k)
  else 0

noncomputable def attn {T d : ℕ} (Wq Wk Wv : Matrix (Fin d) (Fin d) ℝ) (X : Fin T → Fin d → ℝ)
    (t : Fin T) : Fin d → ℝ :=
  ∑ j, w Wq Wk X t j • (Wv *ᵥ X j)

def Causal (T : ℕ) {α β : Type} (F : (Fin T → α) → Fin T → β) : Prop :=
  ∀ X Y t, (∀ j ≤ t, X j = Y j) → F X t = F Y t

noncomputable def block {T d : ℕ} (Wq Wk Wv : Matrix (Fin d) (Fin d) ℝ)
    (φ : (Fin d → ℝ) → Fin d → ℝ) (X : Fin T → Fin d → ℝ) : Fin T → Fin d → ℝ :=
  fun t => φ (X t + attn Wq Wk Wv X t)

def stack {T : ℕ} {α : Type} : List ((Fin T → α) → Fin T → α) → (Fin T → α) → Fin T → α
  | [] => fun X => X
  | F :: Fs => fun X => stack Fs (F X)
-- END SPEC

/- SKELETON · weights_sum_one
  Below, S is the denominator `∑ k ∈ univ.filter (· ≤ t), exp (score Wq Wk X t k)`
  (the infoview prints `∑ k with k ≤ t, rexp (score Wq Wk X t k)`).
  1. Expose the masked weights: a sum of `if j ≤ t then … / S else 0`:     R1
  2. A sum of `if … else 0` → a sum over the filter `j ≤ t`:               R2
  3. Pull the common `/ S` out of that sum:                                R3
  4. S is positive. Prove it (t itself is in the filter, by R4):
       hS : 0 < ∑ k ∈ univ.filter (· ≤ t), exp (score Wq Wk X t k)        R4, R5
     (`positivity` cannot: it does not know the filter is nonempty)
  5. `S / S` → `1`; `rw` then closes `1 = 1`:                              R6
-/
-- BEGIN SPEC
theorem weights_sum_one {T d : ℕ} (Wq Wk : Matrix (Fin d) (Fin d) ℝ) (X : Fin T → Fin d → ℝ)
    (t : Fin T) : ∑ j, w Wq Wk X t j = 1 :=
-- END SPEC
  by
    unfold w
    rw [← sum_filter, ← sum_div]
    -- WHY: `positivity` cannot see that the filter is nonempty; `t ≤ t` puts `t` in it.
    have hS : 0 < ∑ k ∈ univ.filter (· ≤ t), exp (score Wq Wk X t k) :=
      sum_pos (fun k _ => exp_pos _) ⟨t, mem_filter.2 ⟨mem_univ t, le_rfl⟩⟩
    rw [div_self hS.ne']

/- SKELETON · attn_causal
  1. Take the two inputs, the query position and the agreement fact:       R7
       X Y : Fin T → Fin d → ℝ, t : Fin T, h : ∀ j ≤ t, X j = Y j
  2. Scores agree on every visible key. Prove it first:
       hs : ∀ k ≤ t, score Wq Wk X t k = score Wq Wk Y t k
     `intro k hk`, expose score, then replace `X t` and `X k`;
     the last `rw` closes the goal by `rfl`                                R1, R8
  3. The denominators agree. Prove it next (`rw` cannot reach the bound
     `k` under `∑`, so go term by term):
       hden : ∑ k ∈ univ.filter (· ≤ t), exp (score Wq Wk X t k)
            = ∑ k ∈ univ.filter (· ≤ t), exp (score Wq Wk Y t k)
     one goal per k in the filter; read `k ≤ t` off the membership;
     `rw [hs k …]` closes it                                               R9 → R10
  4. Compare the two attn sums term by term; `refine` sees through
     `attn` by itself, so no `unfold attn` is needed                       R9
  5. Expose w and split on `j ≤ t`                                          R1, R11
  6. Visible key: `rw` with hs, hden and `h j hj` closes it.
     Masked key: both sides are `0 • …`; two `rw` close it                  R12
-/
-- BEGIN SPEC
theorem attn_causal {T d : ℕ} (Wq Wk Wv : Matrix (Fin d) (Fin d) ℝ) :
    Causal T (attn Wq Wk Wv) :=
-- END SPEC
  by
    intro X Y t h
    have hs : ∀ k ≤ t, score Wq Wk X t k = score Wq Wk Y t k := by
      intro k hk
      unfold score
      rw [h t le_rfl, h k hk]
    -- WHY: `rw [hs k _]` cannot reach the bound `k` under `∑`; compare term by term.
    have hden : ∑ k ∈ univ.filter (· ≤ t), exp (score Wq Wk X t k)
        = ∑ k ∈ univ.filter (· ≤ t), exp (score Wq Wk Y t k) := by
      refine sum_congr rfl (fun k hk => ?_)
      rw [mem_filter] at hk
      rw [hs k hk.2]
    refine sum_congr rfl (fun j _ => ?_)
    unfold w
    split_ifs with hj
    · rw [hs j hj, hden, h j hj]
    -- WHY: for a masked key `X j` and `Y j` may differ; only the zero weight saves us.
    · rw [zero_smul, zero_smul]

/- SKELETON · block_causal
  Use the theorem above.
  1. Take X, Y, t and the agreement fact h:                                R7
  2. Expose block                                                          R1
  3. The residual input: replace `X t` by `Y t`                            R8
  4. The attention output: rewrite with `attn_causal` applied to
     X, Y, t and h; `rw` then closes the goal by `rfl`                      R13
-/
-- BEGIN SPEC
theorem block_causal {T d : ℕ} (Wq Wk Wv : Matrix (Fin d) (Fin d) ℝ)
    (φ : (Fin d → ℝ) → Fin d → ℝ) : Causal T (block Wq Wk Wv φ) :=
-- END SPEC
  by
    intro X Y t h
    unfold block
    rw [h t le_rfl, attn_causal Wq Wk Wv X Y t h]

/- SKELETON · stack_causal
  1. Induction on the list; the hypothesis h moves into the induction
     hypothesis by itself:                                                 R14
       ih : (∀ F ∈ Fs, Causal T F) → Causal T (stack Fs)
  2. nil: take X, Y, t, hXY; `stack [] X t` is `X t`, so `exact`
     hXY at t (with R8's `le_rfl`) closes it                                R7, R17
  3. cons F Fs: get the two facts first:
       hF  : Causal T F             from h, F is the head                  R15
       hFs : Causal T (stack Fs)    ih, fed h on the tail                  R16
  4. Take X, Y, t, hXY. `stack (F :: Fs) X t` is `stack Fs (F X) t` (R17):
       apply hFs to `F X`, `F Y`, t → goal: the layer outputs agree up to t R18
       intro j hj, then apply hF to X, Y, j → goal: the inputs agree up to j R18
       intro i hi; `exact` hXY at i, with `i ≤ t` from hi and hj          R19
-/
-- BEGIN SPEC
theorem stack_causal {T : ℕ} {α : Type} (Fs : List ((Fin T → α) → Fin T → α))
    (h : ∀ F ∈ Fs, Causal T F) : Causal T (stack Fs) :=
-- END SPEC
  by
    induction Fs with
    | nil =>
      intro X Y t hXY
      exact hXY t le_rfl
    | cons F Fs ih =>
      have hF := h F List.mem_cons_self
      have hFs := ih (fun G hG => h G (List.mem_cons_of_mem F hG))
      intro X Y t hXY
      apply hFs (F X) (F Y) t
      intro j hj
      apply hF X Y j
      intro i hi
      exact hXY i (hi.trans hj)

end M270

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Weights: the `if … else 0` sum is a sum over the filter `j ≤ t` (`Finset.sum_filter`), every
    term has the same denominator, and that denominator is positive because `t ≤ t` puts `t` in the
    filter. Causality: for a visible key `j ≤ t`, the score uses only `X t` and `X j`, which agree with
    `Y`; for a masked key the weight is `0`, so its value vector does not matter. Stacking: if the
    inputs agree up to `t`, a causal layer's outputs agree up to `t`, which is exactly what the next
    layer needs.
H2. Weights: `unfold w`, `rw [← sum_filter, ← sum_div]`, then `div_self` with `hS.ne'`, where
    `hS` comes from `Finset.sum_pos` and `Finset.mem_filter`. attn: `intro X Y t h`; prove `hs`
    and `hden` first; then `Finset.sum_congr rfl` (no `unfold attn`), `unfold w`,
    `split_ifs with hj`, and `zero_smul` on the masked side. block: `rw [h t le_rfl, attn_causal Wq Wk Wv X Y t h]`.
    stack: `induction Fs with`, `List.mem_cons_self`, `List.mem_cons_of_mem`, `apply`, `le_trans`.
H3. `have hS : 0 < ∑ k ∈ univ.filter (· ≤ t), exp (score Wq Wk X t k) :=
       sum_pos (fun k _ => exp_pos _) ⟨t, mem_filter.2 ⟨mem_univ t, le_rfl⟩⟩`, then
    `rw [div_self hS.ne']`.
    hs: `intro k hk; unfold score; rw [h t le_rfl, h k hk]`.
    hden: `refine sum_congr rfl (fun k hk => ?_); rw [mem_filter] at hk; rw [hs k hk.2]`.
    Visible key: `rw [hs j hj, hden, h j hj]`; masked key: `rw [zero_smul, zero_smul]`.
    cons case: `have hF := h F List.mem_cons_self`,
    `have hFs := ih (fun G hG => h G (List.mem_cons_of_mem F hG))`, `intro X Y t hXY`,
    `apply hFs (F X) (F Y) t`, `intro j hj`, `apply hF X Y j`, `intro i hi`,
    `exact hXY i (hi.trans hj)`.
-/
