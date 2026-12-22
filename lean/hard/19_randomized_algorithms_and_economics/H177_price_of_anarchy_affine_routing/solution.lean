/- H177 | Selfish routing: price of anarchy 4/3 | 45-75 min | routing games, Wardrop equilibrium, price of anarchy, Finset.sum_le_sum, Finset.sum_mul, Finset.sum_nonpos, nlinarith, fin_cases, mathlib
GOAL
  One unit of traffic is split over `n` parallel links, numbered by `Fin n`. `f i : ℝ` is the amount on
  link `i`; `Feasible f` says that no amount is negative and that they add up to 1. A link gets slower
  with its own traffic: its latency (travel time) is `lat a c f i = a i * f i + c i`. `cost a c f` is
  the total travel time `∑ i, f i * lat a c f i`. `Wardrop a c f` says that `f` is feasible and is an
  equilibrium of selfish drivers: no link in use (`0 < f i`) is slower than any other link `j`.
  Prove that for `a i ≥ 0` and `c i ≥ 0` an equilibrium `f` costs at most 4/3 of any feasible flow `g`
  (the price of anarchy is at most 4/3), and that Pigou's two-link network reaches 4/3 exactly:
  link 0 always takes time 1, and link 1 takes time equal to its traffic.

GUIDE
  Entries R1–R22: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace H177

-- BEGIN SPEC
-- Latency of link `i` under the flow `f`: slope times traffic plus a constant.
def lat {n : ℕ} (a c f : Fin n → ℝ) (i : Fin n) : ℝ := a i * f i + c i

-- Total travel time: `f i` drivers each spend `lat a c f i`.
def cost {n : ℕ} (a c f : Fin n → ℝ) : ℝ := ∑ i, f i * lat a c f i

-- A way to split one unit of traffic over the links.
def Feasible {n : ℕ} (f : Fin n → ℝ) : Prop := (∀ i, 0 ≤ f i) ∧ ∑ i, f i = 1

-- Equilibrium: a driver on a used link `i` would not be faster on any link `j`.
def Wardrop {n : ℕ} (a c f : Fin n → ℝ) : Prop :=
  Feasible f ∧ ∀ i j, 0 < f i → lat a c f i ≤ lat a c f j
-- END SPEC

/- SKELETON · exists_used   (milestone 1; variational starts with it)
  1. Take `hf` apart; you need the part about the sum:                         R1
  2. Suppose no link is used, and move the negation inwards:                   R2 → R3
       h : ∀ (k : Fin n), f k ≤ 0 ⊢ False
  3. Then the whole sum is at most 0. But it is 1:                             R4 → R5
-/
-- MILESTONE (optional: change or delete)
-- some link carries traffic
theorem exists_used {n : ℕ} (f : Fin n → ℝ) (hf : Feasible f) : ∃ k, 0 < f k := by
  obtain ⟨-, hf1⟩ := hf
  by_contra h
  push Not at h
  have h2 : ∑ i, f i ≤ 0 := Finset.sum_nonpos fun i _ => h i
  linarith

/- SKELETON · variational   (milestone 2; poa uses it for `f` against `g`)
  1. Take a used link `k` from milestone 1. Then take `hf` and `hg` apart:     R6 → R1
       hk : 0 < f k, hw : ∀ (i j : Fin n), 0 < f i → lat a c f i ≤ lat a c f j
  2. Compare both sides with the latency of `k`. First the left side:          `have`
       h1 : cost a c f ≤ ∑ i, f i * lat a c f k
     unfold `cost` (optional: R8 sees through it), compare term by term:       R7 → R8 → R9
       ⊢ f i * lat a c f i ≤ f i * lat a c f k
     link `i` is unused, or it is used and `hw` speaks about it:               R10, then R11 | R12
  3. Then the right side, where no case split is needed:                       `have`
       h2 : ∑ i, g i * lat a c f k ≤ ∑ i, g i * lat a c f i                    R8 → R9 → R12
  4. `lat a c f k` does not depend on `i`: pull it out of the sum in `h1` and
     in `h2`, and use that each flow adds up to 1:                             R13 → R14
       h1 : cost a c f ≤ lat a c f k, h2 : lat a c f k ≤ ∑ i, g i * lat a c f i
  5. Chain the two:                                                            R5
-/
-- MILESTONE (optional: change or delete)
-- at the equilibrium's latencies, no other flow is cheaper
theorem variational {n : ℕ} (a c f g : Fin n → ℝ) (hf : Wardrop a c f) (hg : Feasible g) :
    cost a c f ≤ ∑ i, g i * lat a c f i := by
  obtain ⟨k, hk⟩ := exists_used f hf.1
  obtain ⟨⟨hf0, hf1⟩, hw⟩ := hf
  obtain ⟨hg0, hg1⟩ := hg
  have h1 : cost a c f ≤ ∑ i, f i * lat a c f k := by
    unfold cost
    apply Finset.sum_le_sum
    intro i _
    -- WHY: `hw` says nothing about an unused link, but there both sides are 0.
    rcases (hf0 i).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (hw i k hpos) (hf0 i)
  have h2 : ∑ i, g i * lat a c f k ≤ ∑ i, g i * lat a c f i := by
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (hw k i hk) (hg0 i)
  rw [← Finset.sum_mul, hf1, one_mul] at h1
  rw [← Finset.sum_mul, hg1, one_mul] at h2
  linarith

/- SKELETON · pointwise   (milestone 3; poa uses it on every link)
  1. On paper: right side minus left side is `a` times a perfect square.
     Find the square.
  2. Give the fact "`a` times that square is nonnegative" as a hint:           R16 → R15
     (its two factors as separate hints also work)
-/
-- MILESTONE (optional: change or delete)
-- on one link, latency at `f` instead of `g` costs at most a quarter of `a * f ^ 2` more
theorem pointwise (a c f g : ℝ) (ha : 0 ≤ a) :
    g * (a * f + c) ≤ g * (a * g + c) + 1 / 4 * (a * f ^ 2) := by
  -- WHY: the difference of the two sides is a * (g - f / 2) ^ 2; `nlinarith` needs that product.
  nlinarith [mul_nonneg ha (sq_nonneg (g - f / 2))]

/- SKELETON · sum_bound   (milestone 4; poa uses it to bound the extra quarter)
  1. Unfold `cost`, compare term by term, unfold `lat`:                        R7 → R8 → R9 → R7
       ⊢ a i * f i ^ 2 ≤ f i * (a i * f i + c i)
     The first R7 is optional (R8 sees through `cost`), the last one is not.
  2. The difference is a product of two nonnegative numbers. Give it as a hint: R16 → R15
     Optional: the signs of the two factors as separate hints are enough, because `nlinarith`
     multiplies them. With no hint it fails.
-/
-- MILESTONE (optional: change or delete)
-- the traffic-dependent part of the cost is at most the cost
theorem sum_bound {n : ℕ} (a c f : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i) (hf : Feasible f) :
    ∑ i, a i * f i ^ 2 ≤ cost a c f := by
  unfold cost
  apply Finset.sum_le_sum
  intro i _
  unfold lat
  nlinarith [mul_nonneg (hf.1 i) (hc i)]

/- SKELETON · poa
  1. Milestones 2 and 4, each as a `have`:                                     `have`
       h1 : cost a c f ≤ ∑ i, g i * lat a c f i, h2 : ∑ i, a i * f i ^ 2 ≤ cost a c f
  2. Sum milestone 3 over all links. State the result:                         `have`
       h3 : ∑ i, g i * lat a c f i ≤ cost a c g + 1 / 4 * ∑ i, a i * f i ^ 2
     unfold `cost`, make the right side a single sum:                          R7 → R17 → R18
       ⊢ ∑ i, g i * lat a c f i ≤ ∑ x, (g x * lat a c g x + 1 / 4 * (a x * f x ^ 2))
     compare term by term, unfold `lat`, finish with milestone 3:              R8 → R9 → R7
     The last R7 is optional: `exact` sees through `lat`. It only makes the goal readable.
  3. `h1`, `h2`, `h3` are linear in the two costs and the two sums:            R5
-/
-- BEGIN SPEC
theorem poa {n : ℕ} (a c f g : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) (hc : ∀ i, 0 ≤ c i)
    (hf : Wardrop a c f) (hg : Feasible g) : cost a c f ≤ 4 / 3 * cost a c g :=
-- END SPEC
  by
    have h1 := variational a c f g hf hg
    have h2 := sum_bound a c f hc hf.1
    have h3 : ∑ i, g i * lat a c f i ≤ cost a c g + 1 / 4 * ∑ i, a i * f i ^ 2 := by
      unfold cost
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      unfold lat
      exact pointwise (a i) (c i) (f i) (g i) (ha i)
    linarith

/- SKELETON · pigou_tight
  1. Split into six goals: three for `Wardrop`, two for `Feasible`, the costs: R19
  2. A goal `∀ i, …` or `∀ i j, …`: name the links, one goal per link, then
     compute the entries (name `lat` where it occurs):                         R9 → R20 → R22
  3. A goal `∑ i, … = 1`: write the sum out, compute:                          R21 → R22
  4. The costs: unfold `cost`, write out both sums, compute:                   R7 → R21 → R22
  R21 is optional in steps 3 and 4: R22 also writes out sums over `Fin 2`. Use it to see the terms.
  Shortcut: R22 alone proves the theorem if you name all four definitions. The steps show what that
  one line has to check.
-/
-- BEGIN SPEC
theorem pigou_tight : Wardrop ![0, 1] ![1, 0] ![0, 1] ∧ Feasible ![1 / 2, 1 / 2] ∧
    cost ![0, 1] ![1, 0] ![0, 1] = 4 / 3 * cost ![0, 1] ![1, 0] ![1 / 2, 1 / 2] :=
-- END SPEC
  by
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · intro i
      fin_cases i <;> norm_num
    · rw [Fin.sum_univ_two]
      norm_num
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num [lat]
    · intro i
      fin_cases i <;> norm_num
    · rw [Fin.sum_univ_two]
      norm_num
    · unfold cost
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      norm_num [lat]

end H177

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. All used links of an equilibrium have the same latency `L`, and no link is faster. So the equilibrium
    costs `L`, and any flow `g` would also pay at least `L` if the latencies stayed as they are
    (milestone 2). They do not stay: `g` changes them, and milestone 3 bounds the difference on each link.
H2. Milestone 1 is R1 → R2 → R3 → R4 → R5. In milestone 2, `h1` splits on `0 = f i` or `0 < f i` (R10);
    `h2` uses `hw` with the used link `k` first. Milestones 3 and 4 are one `nlinarith` (R15) each, with a
    product from `mul_nonneg` (R16) as the hint. `poa` adds up: cost f ≤ cost g + (1/4) ∑ a f², and
    ∑ a f² ≤ cost f, so (3/4) cost f ≤ cost g.
H3. Milestone 1: `have h2 : ∑ i, f i ≤ 0 := Finset.sum_nonpos fun i _ => h i`.
    Milestone 2: `exact mul_le_mul_of_nonneg_left (hw i k hpos) (hf0 i)` in `h1`, the same with
    `(hw k i hk) (hg0 i)` in `h2`; then `rw [← Finset.sum_mul, hf1, one_mul] at h1`.
    Milestone 3: the square is `(g - f / 2) ^ 2`, so the hint is `mul_nonneg ha (sq_nonneg (g - f / 2))`.
    Milestone 4: the hint is `mul_nonneg (hf.1 i) (hc i)`.
    `poa`, inside `h3`: `rw [Finset.mul_sum, ← Finset.sum_add_distrib]`, and at the end
    `exact pointwise (a i) (c i) (f i) (g i) (ha i)`.
    `pigou_tight`: `refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ⟨?_, ?_⟩, ?_⟩`; the third goal is
    `intro i j; fin_cases i <;> fin_cases j <;> norm_num [lat]`.
-/
