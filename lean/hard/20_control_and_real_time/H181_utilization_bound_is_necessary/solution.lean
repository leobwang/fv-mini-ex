/- H181 | No schedule beats utilization 1 | 45-75 min | Finset.sum, induction, card_union_of_disjoint, card_biUnion, sum_le_sum, dvd_prod_of_mem, Nat.cast_div, casts ℕ → ℚ, real-time scheduling, mathlib
GOAL
  One processor runs `n` periodic tasks in unit time slots; slot `s` is the interval `[s, s+1)`. A schedule `sched` says
  who runs in each slot: `sched s = some i` means task `i`, `sched s = none` means the processor is idle. Every `T i`
  slots (the *period*) task `i` releases a *job*, a piece of work that needs `C i` slots. Job `p = 0, 1, …` of task `i` is
  released at `p * T i` and due at `(p + 1) * T i`; the time between the two is its *window*. `servedIn sched i a b` counts
  the slots of `[a, b)` that `sched` gives to task `i`. The *utilization* `∑ i, C i / T i` is the share of the processor's
  time that the tasks ask for. Take any schedule at all, however clever, and suppose every job of every task gets its
  `C i` slots inside its own window (`hmeet`). Prove that the utilization is at most 1. Read backwards: if the
  utilization is above 1, every schedule misses a deadline.

GUIDE
  Entries R1–R29: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace H181

-- BEGIN SPEC
/-- The number of slots `s` with `a ≤ s < b` in which `sched` runs task `i`. -/
def servedIn {n : ℕ} (sched : ℕ → Option (Fin n)) (i : Fin n) (a b : ℕ) : ℕ :=
  ((Finset.Ico a b).filter (fun s => sched s = some i)).card

/-- The share of the processor's time that tasks with work `C i` and period `T i` ask for. -/
def utilization {n : ℕ} (C T : Fin n → ℕ) : ℚ :=
  ∑ i, (C i : ℚ) / T i
-- END SPEC

/- SKELETON · windows_add   (milestone 1: the first `k` windows of one task; used by milestone 3)
  Consecutive windows of length `L` fill `[0, k * L)`, so their counts add up. Replace the `sorry` by tactics.
  1. Induction on `k`:                                                      R1
  2. `k = 0`: nothing to count.                                             `simp [servedIn]`
  3. `k + 1`: split off the last window, then use `ih`:                     R2, `rw [ih]`
       checkpoint: ⊢ servedIn sched i 0 (k * L) + servedIn sched i (k * L) ((k + 1) * L) =
                       servedIn sched i 0 ((k + 1) * L)
  4. Open the counts. Two sizes added → the size of one union:              R3, R4
  5. First goal: one filter around both intervals, then one interval:       R5 → R6 (with R7)
  6. Second goal: the two filtered intervals share no slot:                 R8 → R9
-/
-- MILESTONE (optional: change or delete)
theorem windows_add {n : ℕ} (sched : ℕ → Option (Fin n)) (i : Fin n) (L k : ℕ) :
    ∑ p ∈ Finset.range k, servedIn sched i (p * L) ((p + 1) * L) = servedIn sched i 0 (k * L) := by
  induction k with
  | zero => simp [servedIn]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    unfold servedIn
    rw [← Finset.card_union_of_disjoint]
    · rw [← Finset.filter_union,
        Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) (Nat.mul_le_mul_right L (Nat.le_succ k))]
    · apply Finset.disjoint_filter_filter
      exact Finset.Ico_disjoint_Ico_consecutive _ _ _

/- SKELETON · slots_shared   (milestone 2: all tasks together; used by milestone 3)
  A slot goes to at most one task, so the tasks together get at most the `N` slots there are.
  1. Open the counts. A sum of sizes → the size of one union:               R3, R10
  2. First goal: the union lies in `[0, N)`, so compare the sizes:          W2
       hsub : (Finset.univ.biUnion fun i => (Finset.Ico 0 N).filter (fun s => sched s = some i)) ⊆ Finset.Ico 0 N
         one task at a time; a filtered set is part of the set:             R11 → R12
       sizes, and the size of `[0, N)`:                                     R13 → R14
  3. Second goal: two tasks `i ≠ j` share no slot:                          R10
       checkpoint: hij : i ≠ j
                   ⊢ Disjoint ({s ∈ Finset.Ico 0 N | sched s = some i}) ({s ∈ Finset.Ico 0 N | sched s = some j})
     a slot that both tasks have:                                           R15
       hi : sched s = some i    hj : sched s = some j    ⊢ False
     `sched s` has only one value:                                          `rw [hi] at hj`, R16
-/
-- MILESTONE (optional: change or delete)
theorem slots_shared {n : ℕ} (sched : ℕ → Option (Fin n)) (N : ℕ) :
    ∑ i, servedIn sched i 0 N ≤ N := by
  unfold servedIn
  rw [← Finset.card_biUnion]
  · have hsub : (Finset.univ.biUnion fun i => (Finset.Ico 0 N).filter (fun s => sched s = some i)) ⊆
        Finset.Ico 0 N := by
      rw [Finset.biUnion_subset]
      intro i _
      exact Finset.filter_subset _ _
    have hle := Finset.card_le_card hsub
    rw [Nat.card_Ico, Nat.sub_zero] at hle
    exact hle
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_filter]
    intro s _ hi hj
    rw [hi] at hj
    exact hij (Option.some.inj hj)

/- SKELETON · work_fits   (milestone 3: after milestones 1 and 2; used by `utilization_le_one`)
  If `N` is a whole number of windows for every task, then `[0, N)` holds the work of all those windows.
  1. One task first, as a fact:
       hone : ∀ i, N / T i * C i ≤ servedIn sched i 0 N
     How many windows of task `i` fit in `[0, N)`? Chain with `calc`:       R17, W3
       a product → a sum of a constant, one term per window:                R18
       each term is at most what its window received (`hmeet`):             R19
       milestone 1 joins the windows; then `N / T i * T i` is `N`:          `rw [windows_add]`, R20
  2. Add `hone` over the tasks, then use milestone 2:                       R19, `.trans`
-/
-- MILESTONE (optional: change or delete)
theorem work_fits {n : ℕ} {C T : Fin n → ℕ} {sched : ℕ → Option (Fin n)}
    (hmeet : ∀ i p, C i ≤ servedIn sched i (p * T i) ((p + 1) * T i))
    {N : ℕ} (hN : ∀ i, T i ∣ N) : ∑ i, N / T i * C i ≤ N := by
  have hone : ∀ i, N / T i * C i ≤ servedIn sched i 0 N := by
    intro i
    calc N / T i * C i = ∑ p ∈ Finset.range (N / T i), C i := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ ∑ p ∈ Finset.range (N / T i), servedIn sched i (p * T i) ((p + 1) * T i) :=
          Finset.sum_le_sum fun p _ => hmeet i p
      _ = servedIn sched i 0 N := by
          rw [windows_add, Nat.div_mul_cancel (hN i)]
  exact (Finset.sum_le_sum fun i _ => hone i).trans (slots_shared sched N)

/- SKELETON · cast_share   (milestone 4: one term, from ℕ to ℚ; used by `utilization_le_one`)
  Division in `ℕ` rounds down. Here `t` divides `N`, so nothing is lost.
  1. Move the cast inside the product, then inside the division:            R21 → R22
       checkpoint: ⊢ ↑N / ↑t * ↑c = ↑N * (↑c / ↑t)
  2. Finish:                                                                `ring`
-/
-- MILESTONE (optional: change or delete)
theorem cast_share {N t : ℕ} (c : ℕ) (ht : 0 < t) (hdvd : t ∣ N) :
    ((N / t * c : ℕ) : ℚ) = N * (c / t) := by
  -- WHY: `Nat.cast_div` needs `t ∣ N`; without it `↑(N / t)` is only the rounded-down quotient.
  rw [Nat.cast_mul, Nat.cast_div hdvd (Nat.cast_ne_zero.2 ht.ne')]
  ring

/- SKELETON · utilization_le_one   (after milestones 3 and 4)
  Replace the `sorry` by `by` and indented tactics.
  1. Milestone 3 needs a number that every period divides, and step 5 needs it positive. State that one exists:
       ∃ N, 0 < N ∧ ∀ i, T i ∣ N                                            R23, W5
     On paper: from the numbers `T i`, build such an `N`. Decide on it before you look at the entries that prove
     its two properties; they are the last two of Part 5:                   R28, R29
  2. Milestone 3 at this `N`, cast to `ℚ`:                                  R24
       hw : ↑(∑ i, N / T i * C i) ≤ ↑N
  3. Move the cast into the sum, then rewrite every term by milestone 4:    R21, R25
       checkpoint: hw : ∑ i, ↑N * (↑(C i) / ↑(T i)) ≤ ↑N
  4. Take the common factor out of the sum:                                 R26
       checkpoint: hw : ↑N * ∑ i, ↑(C i) / ↑(T i) ≤ ↑N
  5. Open `utilization` in the goal. Multiply both sides by `↑N`:           R3, R24, R27
       checkpoint: ⊢ ↑N * ∑ i, ↑(C i) / ↑(T i) ≤ ↑N * 1
     clean up the right side; this is `hw`.                                 `rw [mul_one]`, `exact`
-/
-- BEGIN SPEC
theorem utilization_le_one {n : ℕ} (C T : Fin n → ℕ) (hT : ∀ i, 0 < T i)
    (sched : ℕ → Option (Fin n))
    (hmeet : ∀ i p, C i ≤ servedIn sched i (p * T i) ((p + 1) * T i)) :
    utilization C T ≤ 1 :=
-- END SPEC
  by
    -- WHY: any positive common multiple works; the product of the periods is the easiest one to build.
    obtain ⟨N, hpos, hdvd⟩ : ∃ N, 0 < N ∧ ∀ i, T i ∣ N :=
      ⟨∏ j, T j, Finset.prod_pos fun i _ => hT i,
        fun i => Finset.dvd_prod_of_mem T (Finset.mem_univ i)⟩
    have hw : ((∑ i, N / T i * C i : ℕ) : ℚ) ≤ N := Nat.cast_le.2 (work_fits hmeet hdvd)
    rw [Nat.cast_sum] at hw
    rw [Finset.sum_congr rfl fun i _ => cast_share (C i) (hT i) (hdvd i)] at hw
    rw [← Finset.mul_sum] at hw
    unfold utilization
    refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 hpos : (0 : ℚ) < N)
    rw [mul_one]
    exact hw

end H181

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Do not look at one deadline. Look at a stretch of time `[0, N)` that is a whole number of windows for every task at
    once, and count its slots in two ways: the work that must fit in it, and the `N` slots that exist.
H2. Milestone 1: R1, R2, then join two filtered intervals (R4–R9); W1 has the same shape. Milestone 2: the slot sets of
    the tasks are disjoint pieces of `[0, N)` (R10–R16); W2. Milestone 3: a `calc` for one task (R17–R20), then R19; W3.
    The theorem: any positive common multiple of the periods will do as `N` (R28, R29); then R21, R25, R26, R27; W4.
H3. Milestone 1, first goal: `rw [Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) (Nat.mul_le_mul_right L (Nat.le_succ k))]`.
    Milestone 3: the middle step is `Finset.sum_le_sum fun p _ => hmeet i p`.
    The theorem: the product of all periods, `⟨∏ j, T j, Finset.prod_pos fun i _ => hT i, fun i =>
    Finset.dvd_prod_of_mem T (Finset.mem_univ i)⟩`. Step 3 is
    `rw [Nat.cast_sum, Finset.sum_congr rfl fun i _ => cast_share (C i) (hT i) (hdvd i)] at hw`.
-/
