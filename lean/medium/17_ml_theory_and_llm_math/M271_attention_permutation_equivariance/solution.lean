/- M271 | Attention without positions is permutation-equivariant | 10-15 min | attention, softmax, permutation equivariance, Equiv.Perm, Fintype.sum_equiv, congr, rfl, mathlib
GOAL
  Over ℝ (reals, never floats): tokens `X : Fin (T + 1) → Fin d → ℝ` (no positional encoding), `Wq Wk Wv : Matrix (Fin d) (Fin d) ℝ`,
  `score Wq Wk X t j = (Wq *ᵥ X t) ⬝ᵥ (Wk *ᵥ X j)` (`*ᵥ` matrix-vector, `⬝ᵥ` dot), `softmax x i = exp (x i) / ∑ j, exp (x j)`,
  `attnFull Wq Wk Wv X t = ∑ j, softmax (score Wq Wk X t) j • (Wv *ᵥ X j)`. For a permutation `σ` (`X ∘ σ` reorders the tokens),
  softmax and attnFull commute with `σ`, and sum pooling `∑ t, attnFull Wq Wk Wv X t` (mean pooling times `T + 1`) is unchanged.

GUIDE
  Entries R1–R8: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

open Finset Real Matrix

namespace M271

-- BEGIN SPEC
noncomputable def softmax {n : ℕ} (x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  fun i => exp (x i) / ∑ j, exp (x j)

def score {T d : ℕ} (Wq Wk : Matrix (Fin d) (Fin d) ℝ) (X : Fin (T + 1) → Fin d → ℝ)
    (t j : Fin (T + 1)) : ℝ :=
  (Wq *ᵥ X t) ⬝ᵥ (Wk *ᵥ X j)

noncomputable def attnFull {T d : ℕ} (Wq Wk Wv : Matrix (Fin d) (Fin d) ℝ)
    (X : Fin (T + 1) → Fin d → ℝ) (t : Fin (T + 1)) : Fin d → ℝ :=
  ∑ j, softmax (fun j => score Wq Wk X t j) j • (Wv *ᵥ X j)
-- END SPEC

/- SKELETON · softmax_comp_perm
  1. Equality of functions → equality at one index `i`:                    funext i
  2. Expose both softmaxes:                                                R1
  3. The numerators agree by definition; keep only the denominators:       R2
       ∑ j, rexp ((x ∘ ⇑σ) j) = ∑ j, rexp (x j)
  4. Reindex that sum by σ: `exact` closes it                              R3
-/
-- BEGIN SPEC
theorem softmax_comp_perm {n : ℕ} (x : Fin (n + 1) → ℝ) (σ : Equiv.Perm (Fin (n + 1))) :
    softmax (x ∘ σ) = softmax x ∘ σ :=
-- END SPEC
  by
    funext i
    unfold softmax
    congr 1
    exact Fintype.sum_equiv σ _ _ (fun _ => rfl)

/- SKELETON · attnFull_comp_perm
  Use the theorem above. Below, s is `fun j => score Wq Wk X (σ t) j`.
  1. Equality of functions → equality at one position `t`:                 funext t
  2. Match the two attention sums term by term through σ (no `unfold`
     needed: R4 sees through `attnFull` and `∘`):                          R4
       softmax (fun j => score Wq Wk (X ∘ ⇑σ) t j) j • Wv *ᵥ (X ∘ ⇑σ) j
         = softmax s (σ j) • Wv *ᵥ X (σ j)
  3. The scores of the reordered tokens are the reordered scores, by
     definition. Prove it with `rfl`:                                      R5
       hs : (fun j => score Wq Wk (X ∘ σ) t j) = s ∘ σ
  4. Rewrite with hs, then with softmax_comp_perm:                         R6 → R7
  5. The sides now differ only by `∘`: `(softmax s ∘ ⇑σ) j` against
     `softmax s (σ j)`, `(X ∘ ⇑σ) j` against `X (σ j)`. `rw` does not
     close that (it does not unfold `∘`); `rfl` does:                      R8
-/
-- BEGIN SPEC
theorem attnFull_comp_perm {T d : ℕ} (Wq Wk Wv : Matrix (Fin d) (Fin d) ℝ)
    (X : Fin (T + 1) → Fin d → ℝ) (σ : Equiv.Perm (Fin (T + 1))) :
    attnFull Wq Wk Wv (X ∘ σ) = attnFull Wq Wk Wv X ∘ σ :=
-- END SPEC
  by
    funext t
    refine Fintype.sum_equiv σ _ _ (fun j => ?_)
    -- WHY: `rw [softmax_comp_perm]` needs the argument in the form `_ ∘ σ`; `rfl` gets it there.
    have hs : (fun j => score Wq Wk (X ∘ σ) t j) = (fun j => score Wq Wk X (σ t) j) ∘ σ := rfl
    rw [hs, softmax_comp_perm]
    -- WHY: `rw` closes goals only up to reducible definitions, and `∘` is not one.
    rfl

/- SKELETON · sum_attnFull_comp_perm
  Use the theorem above.
  1. Rewrite the left sum's terms:                                         rw [attnFull_comp_perm]
       ∑ t, (attnFull Wq Wk Wv X ∘ ⇑σ) t = ∑ t, attnFull Wq Wk Wv X t
  2. Reindex that sum by σ: `exact` closes it                              R3
-/
-- BEGIN SPEC
theorem sum_attnFull_comp_perm {T d : ℕ} (Wq Wk Wv : Matrix (Fin d) (Fin d) ℝ)
    (X : Fin (T + 1) → Fin d → ℝ) (σ : Equiv.Perm (Fin (T + 1))) :
    ∑ t, attnFull Wq Wk Wv (X ∘ σ) t = ∑ t, attnFull Wq Wk Wv X t :=
-- END SPEC
  by
    rw [attnFull_comp_perm]
    exact Fintype.sum_equiv σ _ _ (fun _ => rfl)

end M271

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Every step is a finite sum reindexed by σ: `∑ j, f (σ j) = ∑ j, f j` (`Fintype.sum_equiv σ`).
    Softmax's denominator is such a sum over keys, and so is attention's outer sum over values. And
    `score Wq Wk (X ∘ σ) t j` is `score Wq Wk X (σ t) (σ j)` by definition.
H2. softmax: `funext i`, `unfold softmax`, `congr 1`, then reindex the denominator.
    attention: `funext t`, then `refine Fintype.sum_equiv σ _ _ (fun j => ?_)` leaves one term. Write
    the score function as `(fun j => score Wq Wk X (σ t) j) ∘ σ` with a `have … := rfl`, then use
    `softmax_comp_perm`. Pooling: rewrite with `attnFull_comp_perm`, then reindex.
H3. softmax: end with `exact Fintype.sum_equiv σ _ _ (fun _ => rfl)`.
    attention: `have hs : (fun j => score Wq Wk (X ∘ σ) t j) = (fun j => score Wq Wk X (σ t) j) ∘ σ := rfl`,
    then `rw [hs, softmax_comp_perm]` and finish with `rfl`.
    Pooling: `rw [attnFull_comp_perm]`, then `exact Fintype.sum_equiv σ _ _ (fun _ => rfl)`.
-/
