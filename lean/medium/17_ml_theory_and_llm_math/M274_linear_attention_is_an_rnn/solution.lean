/- M274 | Causal linear attention is a recurrent network | 15-20 min | linear attention, RNN, induction, Finset.sum_range_succ, Matrix.vecMul_sum, Matrix.vecMul_vecMulVec, dotProduct_sum, mathlib
GOAL
  Over ℝ (reals, never floats): feature-mapped queries, keys `q k : ℕ → Fin d → ℝ`, values `v : ℕ → Fin e → ℝ`. Causal
  linear attention at step `t` is `num t / den t`, `num t = ∑ j ≤ t, (q t ⬝ᵥ k j) • v j`, `den t = ∑ j ≤ t, q t ⬝ᵥ k j`
  (`⬝ᵥ`: dot product). RNN form: a d×e matrix `S 0 = 0`, `S (t+1) = S t + vecMulVec (k t) (v t)` (outer product), a vector
  `z 0 = 0`, `z (t+1) = z t + k t`. Prove `q t ᵥ* S (t+1) = num t` (`ᵥ*`: row vector times matrix), `q t ⬝ᵥ z (t+1) = den t`.

GUIDE
  Entries R1–R9: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

open Finset Matrix

namespace M274

-- BEGIN SPEC
def num {d e : ℕ} (q k : ℕ → Fin d → ℝ) (v : ℕ → Fin e → ℝ) (t : ℕ) : Fin e → ℝ :=
  ∑ j ∈ range (t + 1), (q t ⬝ᵥ k j) • v j

def den {d : ℕ} (q k : ℕ → Fin d → ℝ) (t : ℕ) : ℝ :=
  ∑ j ∈ range (t + 1), q t ⬝ᵥ k j

def S {d e : ℕ} (k : ℕ → Fin d → ℝ) (v : ℕ → Fin e → ℝ) : ℕ → Matrix (Fin d) (Fin e) ℝ
  | 0 => 0
  | t + 1 => S k v t + vecMulVec (k t) (v t)

def z {d : ℕ} (k : ℕ → Fin d → ℝ) : ℕ → Fin d → ℝ
  | 0 => 0
  | t + 1 => z k t + k t
-- END SPEC

/- SKELETON · recurrent_eq_parallel
  A plain `induction t` on this statement gets stuck: the query `q t` changes with `t`, so the
  induction hypothesis is about the wrong query. Prove closed forms for the two states first.
  1. The matrix state is the sum of the outer products so far. Prove it for every n:
       hS : ∀ n, S k v n = ∑ j ∈ range n, vecMulVec (k j) (v j)
     intro n, then induct on n:                                                    R1
       zero: one equation of S, then the empty sum; `rw` closes `0 = 0`        R2, R3
       succ: one equation of S, then ih, then split off the last term;
             `rw` closes the goal                                     R2, rw [ih], R4
  2. The same for the vector state:                                             R1–R4
       hz : ∀ n, z k n = ∑ j ∈ range n, k j
  3. Split the conjunction:                                               constructor
  4. Numerator: expose `num`, replace `S k v (t + 1)` by its sum, move
     `q t ᵥ*` into the sum, then turn each `q t ᵥ* vecMulVec …` into
     `(q t ⬝ᵥ k j) • v j` under `∑`, which closes the goal:            R6, R5, R7, R9
  5. Denominator: expose `den`, replace `z k (t + 1)` by its sum, move
     `q t ⬝ᵥ` into the sum; `rw` closes the goal:                          R6, R5, R8
-/
-- BEGIN SPEC
theorem recurrent_eq_parallel {d e : ℕ} (q k : ℕ → Fin d → ℝ) (v : ℕ → Fin e → ℝ) (t : ℕ) :
    q t ᵥ* S k v (t + 1) = num q k v t ∧ q t ⬝ᵥ z k (t + 1) = den q k t :=
-- END SPEC
  by
    have hS : ∀ n, S k v n = ∑ j ∈ range n, vecMulVec (k j) (v j) := by
      intro n
      induction n with
      | zero => rw [S, sum_range_zero]
      | succ n ih => rw [S, ih, sum_range_succ]
    have hz : ∀ n, z k n = ∑ j ∈ range n, k j := by
      intro n
      induction n with
      | zero => rw [z, sum_range_zero]
      | succ n ih => rw [z, ih, sum_range_succ]
    constructor
    · unfold num
      rw [hS, vecMul_sum]
      -- WHY: the product sits under `∑ i`, where `rw` cannot reach; `simp only` can.
      simp only [vecMul_vecMulVec]
    · unfold den
      rw [hz, dotProduct_sum]

end M274

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. After `n` tokens the state is a prefix sum: `S k v n` adds up the outer products `vecMulVec (k j) (v j)`
    for `j < n`, and `z k n` adds up the keys. Reading a sum with the query `q t` is linear, so `q t ᵥ*`
    and `q t ⬝ᵥ` can move inside the sum, and one term `q t ᵥ* vecMulVec (k j) (v j)` is `(q t ⬝ᵥ k j) • v j`.
H2. Prove the prefix-sum facts `hS` and `hz` by `induction n`, with `Finset.sum_range_zero` and
    `Finset.sum_range_succ`. Then `unfold num` / `unfold den`, `rw [hS]` / `rw [hz]`, and
    `Matrix.vecMul_sum` / `dotProduct_sum`; finish the numerator with `Matrix.vecMul_vecMulVec`.
H3. State the helpers and induct:
    `have hS : ∀ n, S k v n = ∑ j ∈ range n, vecMulVec (k j) (v j) := by intro n; induction n with …`
    `have hz : ∀ n, z k n = ∑ j ∈ range n, k j := by intro n; induction n with …`
    Each case is one `rw` line: an equation of `S` (or `z`), then R3 (zero) or `ih` and R4 (succ).
    Then `constructor`; in each branch `unfold`, `rw [hS]` (or `rw [hz]`), then R7 + R9 (or R8).
-/
