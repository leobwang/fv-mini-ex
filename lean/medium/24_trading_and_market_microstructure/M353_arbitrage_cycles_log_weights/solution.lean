/- M353 | Arbitrage cycles, -log weights and consistent prices | 15-20 min | arbitrage, exchange rates, recursion along a walk, induction generalizing, Real.log_mul, Real.log_pos_iff, mul_le_mul_of_nonneg_left, linarith, mathlib
GOAL
  `n` currencies are numbered by `Fin n`. The rate `r a b > 0` is the number of units of currency `b`
  received for one unit of currency `a`. A walk from `i` through the list `js` converts along
  `i → js[0] → js[1] → …`; its rate `walkRate r i js` is the product of the rates on its edges, and
  its cost `walkCost w i js` is the sum of the edge weights `w a b`. The walk is closed when `js`
  ends in `i` (written `js ++ [i]`). Prove (1) a closed walk is an arbitrage (`1 < rate`) exactly
  when its cost under the weights `-Real.log (r a b)` is negative (`Real.log` = natural log), and
  (2) if there are consistent prices `π a > 0` (the value of one unit of `a`, with
  `r a b * π b ≤ π a`: no single conversion gains value), then no closed walk is an arbitrage.

GUIDE
  Entries R1–R14: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M353

/- MODEL: currency conversion along a walk.
  · Rates are positive reals, `0 < r a b`, with no fees; `r a b` = units of `b` per unit of `a`.
    No floats.
  · A walk is a start currency `i` and the list `js` of currencies visited after it, in list order:
    `i → js[0] → js[1] → …`. Converting 1 unit of `i` along it gives `walkRate r i js` units of the
    last currency (1 unit of `i` itself for the empty walk).
  · A walk is closed when its last currency is its start: `js ++ [i]` (any `js`, repeats allowed).
  · The weight of the edge `a → b` is `-Real.log (r a b)`; a walk's cost adds its edge weights.
  · Prices `π a` are the value of one unit of currency `a` in one common unit (a numeraire). They
    are consistent when `r a b * π b ≤ π a` for every edge: converting never gains value.
  · No theorem says a trade is profitable: (1) is an iff, (2) is a bound.
-/

-- BEGIN SPEC
/-- Units of the last currency received for 1 unit of currency `i`, converting along `i → js`. -/
def walkRate {n : ℕ} (r : Fin n → Fin n → ℝ) : Fin n → List (Fin n) → ℝ
  | _, [] => 1
  | i, j :: js => r i j * walkRate r j js

/-- The sum of the edge weights `w a b` along the walk `i → js`. -/
def walkCost {n : ℕ} (w : Fin n → Fin n → ℝ) : Fin n → List (Fin n) → ℝ
  | _, [] => 0
  | i, j :: js => w i j + walkCost w j js
-- END SPEC

/- SKELETON · arbitrage_iff_negative_cycle   (replace `sorry` with `by`, then these steps)
  1. Every walk has a positive rate, for EVERY start and walk, as a `have`:
       hpos : ∀ (a : Fin n) (l : List (Fin n)), 0 < walkRate r a l
     proof: `intro a l`, then induction on `l` letting the start `a` vary:              R1
       nil: unfold `walkRate` at `[]`; `0 < 1`:                                        R3
       cons b l ih: unfold the cons clause (R2); the goal is then
         `0 < r a b * walkRate r b l`, a product of two positives:                     R4
  2. The cost of every walk is minus the log of its rate:
       hlog : ∀ (a : Fin n) (l : List (Fin n)),
         walkCost (fun a b => -Real.log (r a b)) a l = -Real.log (walkRate r a l)
     proof: the same induction:                                                         R1
       nil: unfold both sums at `[]`; `Real.log 1 = 0`:                                 R3
       cons b l ih: unfold both cons clauses, `rw [ih]`, split the log of the product,
         side conditions `≠ 0` from `hr a b` and `hpos b l`:                            R2, R5, R6
         Checkpoint: the goal is then
           `-Real.log (r a b) + -Real.log (walkRate r b l)
              = -(Real.log (r a b) + Real.log (walkRate r b l))`, which `ring` closes.
  3. `rw [hlog]`, then `-x < 0 ↔ 0 < x`, then `0 < Real.log x ↔ 1 < x` with its side
     condition `0 ≤ walkRate …` from `hpos`:                                            R7, R8, R9
     Checkpoint: after `rw [hlog]` the goal is
       `1 < walkRate r i (js ++ [i]) ↔ -Real.log (walkRate r i (js ++ [i])) < 0`;
     after the last rewrite both sides are the same and `rw` closes the goal.
-/
-- BEGIN SPEC
theorem arbitrage_iff_negative_cycle {n : ℕ} (r : Fin n → Fin n → ℝ) (hr : ∀ a b, 0 < r a b)
    (i : Fin n) (js : List (Fin n)) :
    1 < walkRate r i (js ++ [i]) ↔ walkCost (fun a b => -Real.log (r a b)) i (js ++ [i]) < 0 :=
-- END SPEC
  by
    have hpos : ∀ (a : Fin n) (l : List (Fin n)), 0 < walkRate r a l := by
      intro a l
      -- WHY: the cons case continues the walk from `b`, so `ih` must hold for every start.
      induction l generalizing a with
      | nil => simp [walkRate]
      | cons b l ih =>
        simp only [walkRate]
        exact mul_pos (hr a b) (ih b)
    have hlog : ∀ (a : Fin n) (l : List (Fin n)),
        walkCost (fun a b => -Real.log (r a b)) a l = -Real.log (walkRate r a l) := by
      intro a l
      induction l generalizing a with
      | nil => simp [walkCost, walkRate]
      | cons b l ih =>
        simp only [walkCost, walkRate]
        -- WHY: `Real.log_mul` needs both factors `≠ 0`; the rate of the rest of the walk is
        -- positive only by `hpos` (`positivity` cannot see through the recursion).
        rw [ih, Real.log_mul (hr a b).ne' (hpos b l).ne']
        ring
    rw [hlog, neg_lt_zero, Real.log_pos_iff (hpos i _).le]

/- SKELETON · consistent_prices_no_arbitrage   (replace `sorry` with `by`, then these steps)
  1. Generalize: fix the LAST currency `k` and let the start vary, as a `have`:
       key : ∀ (k a : Fin n) (l : List (Fin n)), walkRate r a (l ++ [k]) * π k ≤ π a
     proof: `intro k a l`, then induction on `l` letting `a` vary:                      R1
       nil: `[] ++ [k]` is `[k]`, unfold, `x * 1` is `x`:                               R10, R2, R11
         Checkpoint: the goal is then `r a k * π k ≤ π a`, which is `hc a k`.
       cons b l ih: `(b :: l) ++ [k]` is `b :: (l ++ [k])`, unfold:                     R10, R2
         h1 : r a b * (walkRate r b (l ++ [k]) * π k) ≤ r a b * π b
           proof: multiply `ih b` by `r a b ≥ 0`:                                       R12, R9
         h2 : r a b * π b ≤ π a                                                         := hc a b
         Checkpoint: the goal is then `r a b * walkRate r b (l ++ [k]) * π k ≤ π a`,
         which `linarith` closes from `h1`, `h2` (products are compared as monomials):  R13
  2. `key i i js : walkRate r i (js ++ [i]) * π i ≤ π i`; cancel `π i > 0`:               R14
-/
-- BEGIN SPEC
theorem consistent_prices_no_arbitrage {n : ℕ} (r : Fin n → Fin n → ℝ) (hr : ∀ a b, 0 < r a b)
    (π : Fin n → ℝ) (hπ : ∀ a, 0 < π a) (hc : ∀ a b, r a b * π b ≤ π a)
    (i : Fin n) (js : List (Fin n)) :
    walkRate r i (js ++ [i]) ≤ 1 :=
-- END SPEC
  by
    -- WHY: induction on `js ++ [i]` is stuck (the start changes, the end must stay `i`). Fix the end
    -- `k`, let the start vary, and carry the end's price `π k` along.
    have key : ∀ (k a : Fin n) (l : List (Fin n)), walkRate r a (l ++ [k]) * π k ≤ π a := by
      intro k a l
      induction l generalizing a with
      | nil =>
        simp only [List.nil_append, walkRate, mul_one]
        exact hc a k
      | cons b l ih =>
        simp only [List.cons_append, walkRate]
        have h1 : r a b * (walkRate r b (l ++ [k]) * π k) ≤ r a b * π b :=
          mul_le_mul_of_nonneg_left (ih b) (hr a b).le
        have h2 := hc a b
        linarith
    exact (mul_le_iff_le_one_left (hπ i)).mp (key i i js)

end M353

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Both theorems talk about closed walks, but no induction works on `js ++ [i]` directly: the
    cons case continues the walk from a NEW start. Prove a fact about EVERY walk with EVERY start
    first (`induction l generalizing a`, R1), then specialise. For (2) the generalised fact keeps
    the end currency `k` fixed and multiplies the rate by its price `π k`.
H2. (1): `hpos : ∀ a l, 0 < walkRate r a l` (R4 in the cons case), then
    `hlog : ∀ a l, walkCost (fun a b => -Real.log (r a b)) a l = -Real.log (walkRate r a l)`
    (R2, `rw [ih]`, R5 with R6, `ring`), then `rw [hlog, neg_lt_zero, Real.log_pos_iff …]` (R7–R9).
    (2): `key : ∀ k a l, walkRate r a (l ++ [k]) * π k ≤ π a` (R10–R13), then R14.
H3. hlog cons: `simp only [walkCost, walkRate]; rw [ih, Real.log_mul (hr a b).ne' (hpos b l).ne']; ring`.
    Final step of (1): `rw [hlog, neg_lt_zero, Real.log_pos_iff (hpos i _).le]`.
    key cons: `simp only [List.cons_append, walkRate]`, then
    `have h1 : r a b * (walkRate r b (l ++ [k]) * π k) ≤ r a b * π b :=
       mul_le_mul_of_nonneg_left (ih b) (hr a b).le`, `have h2 := hc a b`, `linarith`.
    End of (2): `exact (mul_le_iff_le_one_left (hπ i)).mp (key i i js)`.
-/
