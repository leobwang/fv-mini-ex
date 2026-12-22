/- E142 | The geometric queue-length law sums to one | 2-3 min | queueing, M/M/1, geometric series, HasSum, hasSum_geometric_of_lt_one, HasSum.mul_left, mul_inv_cancel₀, linarith, mathlib
GOAL
  An M/M/1 queue has one server, packets arriving at random at rate `lam`, and service at rate `mu`.
  Its utilisation is `ρ = lam / mu`. For `0 ≤ ρ < 1` its long-run queue-length law is geometric: `n`
  packets are in the system with probability `(1 - ρ) * ρ ^ n`. Prove that these probabilities sum to
  1 over all `n : ℕ`. `HasSum f s` says that the infinite series of the terms `f n` converges to `s`.

GUIDE
  Entries R1–R5: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace E142

/- SKELETON · geometric_queue_law_hasSum
  1. Get the series of the bare powers `ρ ^ n` from the library, as a fact `h`:   R1
  2. Multiply every term of `h`, and with it the sum, by the constant `1 - ρ`:    R2
  3. The sum in `h` is now `(1 - ρ) * (1 - ρ)⁻¹`. Cancel it to `1`;
     the side condition `1 - ρ ≠ 0` comes from `ρ < 1`:                           R3, R4
  4. `h` is now the goal:                                                         R5
-/
-- BEGIN SPEC
-- `ρ` is the utilisation (arrival rate / service rate) of an M/M/1 queue, and `(1 - ρ) * ρ ^ n` is
-- the stationary probability that `n` packets are in the system (waiting or in service).
theorem geometric_queue_law_hasSum (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    HasSum (fun n : ℕ => (1 - ρ) * ρ ^ n) 1 :=
-- END SPEC
  by
    have h := (hasSum_geometric_of_lt_one h0 h1).mul_left (1 - ρ)
    rw [mul_inv_cancel₀ (by linarith)] at h
    exact h

end E142

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. `1 - ρ` does not depend on `n`, so this is the geometric series times a constant. Mathlib knows
    the geometric series (R1). Work forward from that fact instead of rewriting the goal.
H2. `HasSum.mul_left` (R2) multiplies the terms and the sum by `1 - ρ`. That leaves the sum
    `(1 - ρ) * (1 - ρ)⁻¹`, which `mul_inv_cancel₀` (R3) turns into `1`.
H3. Start with `have h := (hasSum_geometric_of_lt_one h0 h1).mul_left (1 - ρ)` (R1, R2). Then rewrite
    in `h`, not in the goal, and prove the side condition with `(by linarith)` (R3, R4).
-/
