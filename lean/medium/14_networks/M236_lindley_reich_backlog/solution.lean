/- M236 | Lindley's recursion and Reich's backlog formula | 15-20 min | networks, queueing, backlog, Finset.sup', Finset.le_sup', Finset.sup'_le, Finset.sum_Ico_succ_top, Nat.le_induction, le_antisymm, max, mathlib
GOAL
  A queue gets `a i` units of work in cycle `i` and serves up to `c`; `lindley a c t` is what waits at the start of
  cycle `t`. `reich`: it is the maximum, over all starts `s ≤ t`, of `∑ (a i - c)` over the cycles `s, …, t - 1`.
  `backlog_le`: if each such window brings at most `b + r * (t - s)` units, and `r ≤ c`, then it is at most `b`.

GUIDE
  Entries R1–R20: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

open Finset

namespace M236

/- MODEL: time is a cycle counter `t : ℕ`; amounts of work are integers.
  · One cycle: the arrivals `a t` join the queue, then up to `c` units leave. The queue starts empty, its buffer
    is unlimited, and nothing is lost.
  · `lindley a c t` is the backlog, computed cycle by cycle (Lindley's recursion): add what arrives, subtract `c`,
    and never go below 0. `reich` gives the same number without recursion (Reich's formula).
  · `Ico s t` is the set of cycles `s, s + 1, …, t - 1`: the window from `s` to `t`. It is empty for `s = t`.
  · `range (t + 1)` is the set `0, 1, …, t`, and `(range (t + 1)).sup' h f` is the maximum of `f s` over it. The
    argument `h` is a proof that the set is not empty; an empty set has no maximum.
  · No theorem needs `0 ≤ a i` or `0 ≤ c`, so neither is assumed.
-/

-- BEGIN SPEC
-- The backlog at the start of cycle `t`, for arrivals `a` and a service of `c` units per cycle.
def lindley (a : ℕ → ℤ) (c : ℤ) : ℕ → ℤ
  | 0 => 0
  | t + 1 => max (lindley a c t + a t - c) 0
-- END SPEC

-- Given, already proved: the backlog is never negative. Use it as `lindley_nonneg a c n`.
theorem lindley_nonneg (a : ℕ → ℤ) (c : ℤ) (n : ℕ) : 0 ≤ lindley a c n := by
  cases n with
  | zero => exact le_rfl
  | succ n =>
    rw [lindley]
    exact le_max_right _ _

/- SKELETON · reich
  In both theorems, replace the `sorry` after `-- END SPEC` by `by` and indented tactics.
  A maximum is an upper bound that is attained. Prove these facts first, each with `have … := by`:
  1. No window beats the backlog:
       above : ∀ s n, s ≤ n → ∑ i ∈ Ico s n, (a i - c) ≤ lindley a c n
     `intro s n hsn`, then induction on `n`, starting at `s`:                         R2
     base: the window is empty; then use `lindley_nonneg`:                            R3
     succ: split off the last cycle, and unfold the recursion:                        R4 → R1
       checkpoint   ih : ∑ i ∈ Ico s n, (a i - c) ≤ lindley a c n
                    ⊢ ∑ k ∈ Ico s n, (a k - c) + (a n - c) ≤ max (lindley a c n + a n - c) 0
       The left argument of `max` is large enough:                                    R5 → R6
  2. Some window equals the backlog:
       attained : ∀ n, ∃ s ≤ n, lindley a c n = ∑ i ∈ Ico s n, (a i - c)
     `intro n`, then induction on `n`:                                                R8
     zero: the window from 0 to 0. Both sides compute to 0:                           R9, then `rfl`
     succ: name the window that `ih` gives:                                           R10
       checkpoint   hs : s ≤ n, h : lindley a c n = ∑ i ∈ Ico s n, (a i - c)
                    ⊢ ∃ s ≤ n + 1, lindley a c (n + 1) = ∑ i ∈ Ico s (n + 1), (a i - c)
       Which argument of the `max` is larger?                                         R11
       a. `h0 : 0 ≤ lindley a c n + a n - c`: keep the window's start:                R9, R7
            checkpoint, after R1 → R12 → R4
              ⊢ lindley a c n + a n - c = ∑ k ∈ Ico s n, (a k - c) + (a n - c)        R6
       b. `h0 : lindley a c n + a n - c ≤ 0`: the queue runs empty. Start a new
          window at `n + 1`:                                                          R9, R1 → R12 → R3
  3. Combine them. Split the equation into two inequalities:                          R13
     `lindley … ≤ sup' …`: take the window from `attained t` and rewrite with it:     R10, rw [h]
       The start `s` is in the range; then the window's sum is at most the maximum:   R14, R7 → R15
     `sup' … ≤ lindley …`: bound every window:                                        R16 → R14 → R7
       checkpoint   hs : s < t + 1 ⊢ ∑ i ∈ Ico s t, (a i - c) ≤ lindley a c t         `above`
-/
-- BEGIN SPEC
theorem reich (a : ℕ → ℤ) (c : ℤ) (t : ℕ) :
    lindley a c t = (range (t + 1)).sup' nonempty_range_add_one (fun s => ∑ i ∈ Ico s t, (a i - c)) :=
-- END SPEC
  by
    have above : ∀ s n, s ≤ n → ∑ i ∈ Ico s n, (a i - c) ≤ lindley a c n := by
      intro s n hsn
      induction n, hsn using Nat.le_induction with
      | base =>
        rw [Finset.Ico_self, Finset.sum_empty]
        exact lindley_nonneg a c s
      | succ n hsn ih =>
        rw [Finset.sum_Ico_succ_top hsn, lindley]
        apply le_max_of_le_left; linarith
    have attained : ∀ n, ∃ s ≤ n, lindley a c n = ∑ i ∈ Ico s n, (a i - c) := by
      intro n
      induction n with
      | zero =>
        exact ⟨0, le_rfl, rfl⟩
      | succ n ih =>
        obtain ⟨s, hs, h⟩ := ih
        rcases le_total 0 (lindley a c n + a n - c) with h0 | h0
        · refine ⟨s, by omega, ?_⟩
          rw [lindley, max_eq_left h0, Finset.sum_Ico_succ_top hs]
          linarith
        · -- WHY: the queue runs empty here, so the maximum is the empty window, not the old one.
          refine ⟨n + 1, le_rfl, ?_⟩
          rw [lindley, max_eq_right h0, Finset.Ico_self, Finset.sum_empty]
    apply le_antisymm
    · obtain ⟨s, hs, h⟩ := attained t
      rw [h]
      have hmem : s ∈ range (t + 1) := by rw [Finset.mem_range]; omega
      exact Finset.le_sup' (fun s => ∑ i ∈ Ico s t, (a i - c)) hmem
    · apply Finset.sup'_le
      intro s hs
      rw [Finset.mem_range] at hs
      exact above s t (by omega)

/- SKELETON · backlog_le
  1. Replace the backlog by the maximum, and bound every window:            rw [reich], R16 → R14
     Then state `hst : s ≤ t` and take the bound on the arrivals:                     R7
       h : ∑ i ∈ Ico s t, a i ≤ b + r * (↑t - ↑s)            proof: `ha s t hst`
  2. Take the service out of the sum: arrivals minus (number of cycles) times `c`:    R17 → R18 → R19
       checkpoint   ⊢ ∑ x ∈ Ico s t, a x - (↑t - ↑s) * c ≤ b
  3. Compare the two rates over the window. Its length is not negative:               R7, R20
       checkpoint   hlen : 0 ≤ ↑t - ↑s, hrate : r * (↑t - ↑s) ≤ c * (↑t - ↑s)
  4. The rest is linear arithmetic:                                                   R6
-/
-- BEGIN SPEC
theorem backlog_le (a : ℕ → ℤ) (b r c : ℤ) (hrc : r ≤ c)
    (ha : ∀ s t : ℕ, s ≤ t → ∑ i ∈ Ico s t, a i ≤ b + r * ((t : ℤ) - s)) (t : ℕ) :
    lindley a c t ≤ b :=
-- END SPEC
  by
    rw [reich]
    apply Finset.sup'_le
    intro s hs
    rw [Finset.mem_range] at hs
    have hst : s ≤ t := by omega
    have h := ha s t hst
    rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hst]
    have hlen : (0 : ℤ) ≤ (t : ℤ) - s := by omega
    have hrate := mul_le_mul_of_nonneg_right hrc hlen
    linarith

end M236

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Look at the last cycle `s` at which the queue was empty. Since then it has served `c` in every cycle, so the
    backlog is exactly the sum over the window that starts at `s`. For any other start, the sum is at most
    that, because the queue never goes below 0.
H2. Prove the two halves as separate `have`s, by induction: `above` with `Nat.le_induction` (R2; W1 has the same
    shape) and `attained` with a case split on the sign of `lindley a c n + a n - c` (R11; W2). Then join them
    with `le_antisymm` (R13; W3). For `backlog_le`, rewrite with `reich`, bound each window with R16, and compute
    the constant part of the sum with R17–R19 (W4).
H3. above, succ: `rw [Finset.sum_Ico_succ_top hsn, lindley]`, `apply le_max_of_le_left`, `linarith`.
    attained, case a: `refine ⟨s, by omega, ?_⟩`, then
    `rw [lindley, max_eq_left h0, Finset.sum_Ico_succ_top hs]`, `linarith`.
    Case b: `refine ⟨n + 1, le_rfl, ?_⟩`, then `rw [lindley, max_eq_right h0, Finset.Ico_self, Finset.sum_empty]`.
    Upper half of `reich`: `exact Finset.le_sup' (fun s => ∑ i ∈ Ico s t, (a i - c)) hmem`.
    backlog_le: `have hrate := mul_le_mul_of_nonneg_right hrc hlen`, then `linarith`.
-/
