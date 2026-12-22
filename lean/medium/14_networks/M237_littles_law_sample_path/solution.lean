/- M237 | Little's law on a finite sample path | 15 min | networks, queueing, Little's law, double counting, Finset.sum_comm, card_filter, Finset.Ico, field_simp, mathlib
GOAL
  Prove Little's law, L = λ · W, for one recorded run of `T` clock cycles in which `n` customers pass through a
  system: L is the average number of customers in the system, λ (written `lam`) is `n / T`, the customers per
  cycle, and W is a customer's average stay. `area_eq` proves the same law for the totals, before dividing.
BANNED: grind, try?

GUIDE
  Entries R1–R12: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

open Finset

namespace M237

/- MODEL: time is a cycle counter `t : ℕ`. We watch the cycles `0, 1, …, T-1`, which is the set `range T`.
  · The system can be a queue, a router or a whole network, and a customer can be a packet. Customer `i : Fin n`
    (one of `n`, numbered from 0) arrives in cycle `a i` and has left by cycle `d i`: it is in the system in
    cycle `t` when `a i ≤ t` and `t < d i`. Its stay is therefore `d i - a i` cycles long.
  · Nobody leaves before arriving (`a i ≤ d i`), and everybody has left when we stop watching (`d i ≤ T`).
    A customer with `a i = d i` stays 0 cycles: it is never seen in the system, but it is one of the `n`.
  · Nothing else is assumed: no order of service, no number of servers, no probabilities.
  · `#s` is the number of elements of the finite set `s`, and `{i | …}` is here a finite set of customers.
  · Counts are in ℕ. The three averages are in ℚ, where `/` is exact division (and `x / 0 = 0`).
-/

-- BEGIN SPEC
-- The number of customers in the system in cycle `t`.
def inSystem {n : ℕ} (a d : Fin n → ℕ) (t : ℕ) : ℕ :=
  #{i | a i ≤ t ∧ t < d i}

-- The number in the system, added up over the cycles `0, …, T-1`.
def area {n : ℕ} (a d : Fin n → ℕ) (T : ℕ) : ℕ :=
  ∑ t ∈ range T, inSystem a d t

-- The time spent in the system, added up over the customers.
def totalStay {n : ℕ} (a d : Fin n → ℕ) : ℕ :=
  ∑ i, (d i - a i)

-- L: the average number in the system, per cycle.
def L {n : ℕ} (a d : Fin n → ℕ) (T : ℕ) : ℚ :=
  (area a d T : ℚ) / T

-- λ: the arrival rate, in customers per cycle.
def lam (n T : ℕ) : ℚ :=
  (n : ℚ) / T

-- W: the average stay, per customer.
def W {n : ℕ} (a d : Fin n → ℕ) : ℚ :=
  (totalStay a d : ℚ) / n
-- END SPEC

/- SKELETON · area_eq
  Replace the `sorry` by `by` and indented tactics.
  Picture a table with one row per customer and one column per cycle, and a 1 wherever the customer is in the
  system. `area` adds it up column by column, `totalStay` row by row.
  1. Unfold the three names:                                                            R1
  2. Write each count as a sum of ones and zeros:                                       R2
  3. Swap the two sums, so that the outer one runs over the customers:                  R3
       checkpoint: ⊢ (∑ y, ∑ x ∈ range T, if a y ≤ x ∧ x < d y then 1 else 0) = ∑ i, (d i - a i)
  4. Both sides are now sums over the customers. Compare them for one customer `i`:     R4
  5. Turn the ones and zeros back into a count of cycles:                               R5
       checkpoint: ⊢ #({i_1 ∈ range T | a i ≤ i_1 ∧ i_1 < d i}) = d i - a i
       (`i_1` is a cycle: Lean chose the name, because `i` is taken)
  6. The cycles counted form an interval. State it:
       hI : {t ∈ range T | a i ≤ t ∧ t < d i} = Ico (a i) (d i)
     and prove it, cycle by cycle:                                                      R6 → R7
       checkpoint: ⊢ t < T ∧ a i ≤ t ∧ t < d i ↔ a i ≤ t ∧ t < d i
       this needs the assumption about customer `i`                                     R8 → R9
  7. Use `hI`, then count the interval:                                                 rw [hI], R10
-/
-- BEGIN SPEC
theorem area_eq {n : ℕ} (a d : Fin n → ℕ) (T : ℕ) (h : ∀ i, a i ≤ d i ∧ d i ≤ T) :
    area a d T = totalStay a d :=
-- END SPEC
  by
    simp only [area, totalStay, inSystem]
    simp only [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← card_filter]
    have hI : {t ∈ range T | a i ≤ t ∧ t < d i} = Ico (a i) (d i) := by
      ext t
      simp only [mem_filter, mem_range, mem_Ico]
      -- WHY: without `d i ≤ T`, a customer could still be there after we stop watching.
      have hi := h i
      omega
    rw [hI, Nat.card_Ico]

/- SKELETON · littles_law
  1. Unfold the three averages, but not `area` and `totalStay`:                         R1
       checkpoint: ⊢ ↑(area a d T) / ↑T = ↑n / ↑T * (↑(totalStay a d) / ↑n)
  2. Replace the area, by the theorem above:                                            R11
       checkpoint: ⊢ ↑(totalStay a d) / ↑T = ↑n / ↑T * (↑(totalStay a d) / ↑n)
  3. Cancel `↑n`, which is not 0 because of `hn`:                                       R12
-/
-- BEGIN SPEC
theorem littles_law {n : ℕ} (a d : Fin n → ℕ) (T : ℕ) (hn : 0 < n)
    (h : ∀ i, a i ≤ d i ∧ d i ≤ T) :
    L a d T = lam n T * W a d :=
-- END SPEC
  by
    simp only [L, lam, W]
    rw [area_eq a d T h]
    field_simp

end M237

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Count the pairs (customer, cycle) in which the customer is in the system. Counting them cycle by cycle gives
    `area`; counting them customer by customer gives `totalStay`.
H2. A count is a sum of ones and zeros (R2), and two finite sums can be swapped (R3). For one customer (R4), the
    cycles counted are exactly the interval `Ico (a i) (d i)` (R6, R7, R9). `T` disappears because `d i ≤ T`,
    so give `omega` the fact `h i` (R8). The second theorem only divides the first one by `T` (R11, R12).
H3. First theorem: `simp only [area, totalStay, inSystem, card_filter]`, `rw [sum_comm]`,
    `refine sum_congr rfl fun i _ => ?_`, `rw [← card_filter]`. In `hI`: `ext t`,
    `simp only [mem_filter, mem_range, mem_Ico]`, `have hi := h i`, `omega`. The last lemma is `Nat.card_Ico`.
    Second theorem: `rw [area_eq a d T h]`, then `field_simp`.
-/
