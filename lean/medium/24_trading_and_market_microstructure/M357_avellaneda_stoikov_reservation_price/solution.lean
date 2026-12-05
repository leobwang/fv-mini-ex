/- M357 | Avellaneda-Stoikov: reservation prices from the exponential ansatz | 15-20 min | Real.exp_add, Real.exp_eq_exp, neg_mul, neg_inj, push_cast, ℤ→ℝ casts, Iff, mul_left_cancel₀, linear_combination, mathlib
GOAL
  A market maker (MM) holds cash `x` and `q` lots, marked at the mid price `s`. It values this
  position with the Avellaneda-Stoikov frozen-inventory ansatz
  `u x s q = -exp(-γ (x + q s)) * exp(γ² q² σ² τ / 2)`. Here `γ > 0` is the risk aversion, `σ` the
  mid's volatility and `τ = T - t` the time left from the current time `t` to the horizon `T`.
  Prove three things:
  - buying one lot at price `r` leaves `u` unchanged exactly when `r = s - (1 + 2q) γ σ² τ / 2`
    (the reservation bid);
  - selling one lot at `r` leaves `u` unchanged exactly when `r = s + (1 - 2q) γ σ² τ / 2` (the
    reservation ask);
  - the midpoint of the two is the reservation price `s - q γ σ² τ`, and their gap is `γ σ² τ`.
BANNED: grind, try?

GUIDE
  Entries R1–R12: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M357

/- MODEL: one MM's value function, frozen at the stated ansatz.
  · Cash `x`, mid `s`, the trade price `r` and the parameters `γ σ τ` are real numbers (`ℝ`). This is
    the continuous Avellaneda-Stoikov model, not a tick-level book. Inventory `q` is a signed whole
    number of lots (`ℤ`), cast into `ℝ` inside `u`. No floats.
  · Sign convention: `q > 0` is a long position. Buying one lot at `r` changes cash by `-r` and
    inventory by `+1`: `u (x - r) s (q + 1)`. Selling one lot at `r` changes cash by `+r` and
    inventory by `-1`: `u (x + r) s (q - 1)`.
  · The mark is the mid `s`, so `x + q * s` is the marked wealth. The second factor of `u` is the
    risk penalty for carrying `q` lots for the time `τ` that is left.
  · Nothing evolves in time: `τ` is a parameter. Each theorem is about a single fill of one lot.
    There is no event list and no adversary.
  · `u` is a frozen definition. The theorems check what this formula implies. They do not claim that
    it solves the Avellaneda-Stoikov HJB equation, and none of them claims a profit.
  · Only `0 < γ` is assumed, to cancel `γ`. The theorems hold for every `σ`, `τ`, `x`, `s` and `q`.
-/

-- BEGIN SPEC
/-- The frozen-inventory value of holding cash `x` and `q` lots at mid `s`, with risk aversion `γ`,
  volatility `σ` and time left `τ`. -/
noncomputable def u (γ σ τ x s : ℝ) (q : ℤ) : ℝ :=
  -Real.exp (-γ * (x + q * s)) * Real.exp (γ ^ 2 * q ^ 2 * σ ^ 2 * τ / 2)
-- END SPEC

/- SKELETON · bid_indifference   (replace `sorry` with `by`, then these steps)
  1. Unfold the value function:                                                        R1
  2. Pull every minus sign out of its product, then drop the outer minus on both
     sides of the `=`:                                                                  R2, R3
  3. Merge each side's product of two exponentials into one exponential, then
     compare the exponents:                                                            R4, R4, R5
  4. Move the inventory casts inward (`↑(q + 1)` becomes `↑q + 1`):                    R6
     Checkpoint: the goal is then `-(γ * (x - r + (↑q + 1) * s)) + … = -(γ * (x + ↑q * s)) + … ↔
     r = …`, with no `Real.exp` and no `↑(q + 1)` left.
  5. Split the `↔` and introduce the hypothesis in each direction:                     R7, R8
     → : cancel `γ` on both sides, then the goal is `h` rearranged:                    R10 → R9, R11
     ← : substitute `r`, then finish:                                                  rw [h], ring
-/
-- BEGIN SPEC
theorem bid_indifference (γ σ τ x s r : ℝ) (q : ℤ) (hγ : 0 < γ) :
    u γ σ τ (x - r) s (q + 1) = u γ σ τ x s q ↔ r = s - (1 + 2 * q) * γ * σ ^ 2 * τ / 2 :=
-- END SPEC
  by
    unfold u
    -- WHY: `simp only`, not `rw`: `rw [neg_mul]` fixes `a` and `b` at the first match and rewrites
    -- only that product, the outer one on the left. The inner `-γ * …` would keep its minus and
    -- the right side would not match the left.
    simp only [neg_mul]
    rw [neg_inj, ← Real.exp_add, ← Real.exp_add, Real.exp_eq_exp]
    push_cast
    constructor
    · intro h
      -- WHY: the exponents differ by `γ * (r - rb)` with `rb` the reservation bid, so `h` gives
      -- `γ * r = γ * rb`, not `r = rb`. `linarith` cannot divide by the unknown `γ`.
      apply mul_left_cancel₀ hγ.ne'
      linear_combination h
    · intro h
      rw [h]
      ring

/- SKELETON · ask_indifference   (replace `sorry` with `by`, then these steps)
  1. The same steps 1–4 as `bid_indifference`:                                         R1, R2, R3, R4, R4, R5, R6
     Checkpoint: the goal is then `-(γ * (x + r + (↑q - 1) * s)) + … = -(γ * (x + ↑q * s)) + … ↔
     r = …`, with no `Real.exp` and no `↑(q - 1)` left.
  2. Split the `↔` and introduce the hypothesis in each direction:                     R7, R8
     → : cancel `γ`, then the goal is `h` rearranged, but with which coefficient?      R10 → R9, R11
     ← : substitute `r`, then finish:                                                  rw [h], ring
-/
-- BEGIN SPEC
theorem ask_indifference (γ σ τ x s r : ℝ) (q : ℤ) (hγ : 0 < γ) :
    u γ σ τ (x + r) s (q - 1) = u γ σ τ x s q ↔ r = s + (1 - 2 * q) * γ * σ ^ 2 * τ / 2 :=
-- END SPEC
  by
    unfold u
    simp only [neg_mul]
    rw [neg_inj, ← Real.exp_add, ← Real.exp_add, Real.exp_eq_exp]
    push_cast
    constructor
    · intro h
      apply mul_left_cancel₀ hγ.ne'
      -- WHY: selling puts `+r` into the cash, so `r` enters `h` with the opposite sign: the goal
      -- minus its right side is `-1` times `h`'s left minus its right side.
      linear_combination -h
    · intro h
      rw [h]
      ring

/- SKELETON · reservation_price   (replace `sorry` with `by`, then these steps)
  1. Turn each indifference equation into its price with the two theorems above:      R12
       hb' : rb = s - (1 + 2 * ↑q) * γ * σ ^ 2 * τ / 2
       ha' : ra = s + (1 - 2 * ↑q) * γ * σ ^ 2 * τ / 2
  2. Split the `∧`:                                                                    constructor
  3. In each goal substitute both prices:                                              rw [ha', hb']
     Checkpoint: the first goal is then `(s + (1 - 2 * ↑q) * γ * σ ^ 2 * τ / 2 + (s - (1 + 2 * ↑q)
     * γ * σ ^ 2 * τ / 2)) / 2 = s - ↑q * γ * σ ^ 2 * τ`, with no `ra` or `rb` left.
  4. Finish each goal:                                                                 ring
-/
-- BEGIN SPEC
theorem reservation_price (γ σ τ x s rb ra : ℝ) (q : ℤ) (hγ : 0 < γ)
    (hb : u γ σ τ (x - rb) s (q + 1) = u γ σ τ x s q)
    (ha : u γ σ τ (x + ra) s (q - 1) = u γ σ τ x s q) :
    (ra + rb) / 2 = s - q * γ * σ ^ 2 * τ ∧ ra - rb = γ * σ ^ 2 * τ :=
-- END SPEC
  by
    have hb' := (bid_indifference γ σ τ x s rb q hγ).mp hb
    have ha' := (ask_indifference γ σ τ x s ra q hγ).mp ha
    constructor
    · rw [ha', hb']
      ring
    · rw [ha', hb']
      ring

end M357

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Both sides of the indifference equation are `-(exp a * exp b)`. `exp` is injective and
    `exp a * exp b = exp (a + b)`, so the equation says two exponents are equal. That is linear in
    `r`, with `γ` in front of `r`; `0 < γ` lets you divide it out. The third theorem needs no
    exponentials: the first two give `rb` and `ra`, and the rest is algebra.
H2. `unfold u`, `simp only [neg_mul]`, `rw [neg_inj]` (R1–R3); `rw [← Real.exp_add, ← Real.exp_add,
    Real.exp_eq_exp]` (R4, R5); `push_cast` (R6); `constructor`, `intro h` (R7, R8);
    `apply mul_left_cancel₀ hγ.ne'` (R9, R10); `linear_combination h` (R11). For the third theorem,
    `(bid_indifference γ σ τ x s rb q hγ).mp hb` (R12).
H3. The key step is the `→` direction of the bid. After `intro h`, the line
    `apply mul_left_cancel₀ hγ.ne'` turns the goal into `γ * r = γ * (s - (1 + 2 * ↑q) * γ * σ ^ 2 *
    τ / 2)`, which is `h` rearranged: `linear_combination h`. For the ask, the coefficient `k` in
    `linear_combination k * h` is fixed by the sign of `γ * r` in `h`. The third theorem starts
    with `have hb' := (bid_indifference γ σ τ x s rb q hγ).mp hb`.
-/
