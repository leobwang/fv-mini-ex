/- H183 | Response-time analysis is sound for fixed-priority scheduling | 60-90 min | real-time, fixed priority, response-time analysis, Finset.filter, Finset.card, Finset.sum_insert, Nat.add_div_right, gcongr, split_ifs, induction, by_contra, mathlib
GOAL
  One processor runs tasks `i : Fin n` in unit slots `s = 0, 1, …`. Task `i` releases a job of `C i` slots of work at the
  start of slots `0, T i, 2 * T i, …`, with `0 < T i`. In a fixed-priority schedule `sched` (`IsFP`), each slot goes to the
  task of lowest index that has released but unfinished work; the processor idles only if no task has any.
  Prove that response-time analysis is sound: if `R` passes the test `C k + ∑ j < k, ⌈R / T j⌉ * C j ≤ R` (one job of
  `k` and all work released above `k` in `[0, R)` fit into `R` slots), task `k` gets its first `C k` slots by time `R`.

GUIDE
  Entries R1–R22: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace H183

-- BEGIN SPEC
/-- Service of task `i` in `[0, t)`: the number of slots `s < t` in which `sched` runs `i`.
`none` is an idle slot. -/
def service {ι : Type} [DecidableEq ι] (sched : ℕ → Option ι) (i : ι) (t : ℕ) : ℕ :=
  ((Finset.range t).filter (fun s => sched s = some i)).card

/-- `a / b` rounded up; for `0 < b`, the number of multiples of `b` (0 included) in `[0, a)` -/
def ceilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

/-- Task `i` has unfinished work at the start of slot `s`: it has been served less than the
`s / T i + 1` jobs of size `C i` that were released in the slots `0, …, s`. -/
def pending {n : ℕ} (C T : Fin n → ℕ) (sched : ℕ → Option (Fin n)) (i : Fin n) (s : ℕ) : Prop :=
  service sched i s < (s / T i + 1) * C i

/-- `sched` obeys fixed priority (a lower index is a higher priority). In every slot, a task that
runs is pending and no task of higher priority is pending; an idle slot means nothing is pending. -/
def IsFP {n : ℕ} (C T : Fin n → ℕ) (sched : ℕ → Option (Fin n)) : Prop :=
  ∀ s, (∀ i, sched s = some i → pending C T sched i s ∧ ∀ j < i, ¬pending C T sched j s) ∧
    (sched s = none → ∀ i, ¬pending C T sched i s)
-- END SPEC

/- SKELETON · service_succ   (milestone 1: used by milestones 2 and 4)
  One more slot adds 1 to the service of the task that runs in it.
  1. Replace `service` by its body:                                            R1
  2. Take slot `t` out of `range (t + 1)`, then out of the filter:             R2 → R3
       checkpoint: ⊢ (if sched t = some i then insert t ({s ∈ Finset.range t | sched s = some i})
                       else {s ∈ Finset.range t | sched s = some i}).card =
                     {s ∈ Finset.range t | sched s = some i}.card + if sched t = some i then 1 else 0
  3. Does `i` run in slot `t`?                                                 R4
       Yes: the size of a set with one new element; slot `t` is new:           R5, R6
       No: both sides are the same.                                            `rfl`
-/
-- MILESTONE (optional: change or delete)
theorem service_succ {n : ℕ} (sched : ℕ → Option (Fin n)) (i : Fin n) (t : ℕ) :
    service sched i (t + 1) = service sched i t + if sched t = some i then 1 else 0 := by
  unfold service
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    simp
  · rfl

/- SKELETON · service_le_released   (milestone 2: used by `first_job_done_by`)
  No task is ever served more than it has released.
  1. Induction on `t`; for `t = 0` nothing was served:                         R7, `simp [service]`
  2. `t + 1`: first count the releases, as a fact:                             R1, R8, R9
       hc : ceilDiv (t + 1) (T j) = t / T j + 1
     Its checkpoint after R8: ⊢ (t + T j) / T j = t / T j + 1
  3. Rewrite the goal with milestone 1 and ask whether `j` runs in slot `t`:   `rw`, R4
  4. `h : sched t = some j`. What does the policy say about a task that runs?
     Read it off, open `pending`, and rewrite the goal with `hc`:              R10, R1, `rw`
       checkpoint: h1 : service sched j t < (t / T j + 1) * C j
                   ⊢ service sched j t + 1 ≤ (t / T j + 1) * C j
     then linear arithmetic with the product as one unknown:                   `omega` (see W3)
  5. `h : ¬sched t = some j`. The service stands still, and the released work
     does not shrink. State the second half as a fact:                         R1, R11
       h1 : ceilDiv t (T j) * C j ≤ ceilDiv (t + 1) (T j) * C j
     R11 stops at the part that differs, ⊢ t ≤ t + 1:                          `omega`
     Then chain `h1` with `ih`:                                                `omega`
-/
-- MILESTONE (optional: change or delete)
theorem service_le_released {n : ℕ} {C T : Fin n → ℕ} (hT : ∀ i, 0 < T i)
    {sched : ℕ → Option (Fin n)} (hFP : IsFP C T sched) (j : Fin n) (t : ℕ) :
    service sched j t ≤ ceilDiv t (T j) * C j := by
  induction t with
  | zero => simp [service]
  | succ t ih =>
    have hc : ceilDiv (t + 1) (T j) = t / T j + 1 := by
      unfold ceilDiv
      rw [show t + 1 + T j - 1 = t + T j by omega]
      exact Nat.add_div_right t (hT j)
    rw [service_succ]
    split_ifs with h
    · have h1 := ((hFP t).1 j h).1
      unfold pending at h1
      rw [hc]
      omega
    · have h1 : ceilDiv t (T j) * C j ≤ ceilDiv (t + 1) (T j) * C j := by
        unfold ceilDiv
        gcongr
        omega
      omega

/- SKELETON · busy_until   (milestone 3: used by `first_job_done_by`)
  While the first job of `k` is unfinished, only `k` and tasks above it run.
  1. Take a slot `s < R`. First show that `k` is waiting for the processor:
       hk : pending C T sched k s
     a. Service only grows with time:                                          R1, R11
          hmono : service sched k s ≤ service sched k R
     b. Open `pending`. State now:                                             R1
          ⊢ service sched k s < (s / T k + 1) * C k
        The product is at least one job. State that and combine:               R11, R6, `omega`
          h1 : 1 * C k ≤ (s / T k + 1) * C k
  2. What does `sched` do in slot `s`?                                         R12
     `none`: the policy says nothing is pending, against `hk`:                 R10, R13
     `some i`: the goal is now `∃ i_1 ≤ k, some i = some i_1`. Offer `i`: the
     equation is `rfl` (not `hc`), and only `i ≤ k` is left:                   R15, second table
       Suppose not. State after R14:
         hi : k < i
         ⊢ False
       The policy says something about tasks above a running one:              R10, `hk`
-/
-- MILESTONE (optional: change or delete)
theorem busy_until {n : ℕ} {C T : Fin n → ℕ} {sched : ℕ → Option (Fin n)}
    (hFP : IsFP C T sched) {k : Fin n} {R : ℕ} (hlate : service sched k R < C k) :
    ∀ s < R, ∃ i ≤ k, sched s = some i := by
  intro s hs
  have hk : pending C T sched k s := by
    have hmono : service sched k s ≤ service sched k R := by
      unfold service
      gcongr
    unfold pending
    have h1 : 1 * C k ≤ (s / T k + 1) * C k := by
      gcongr
      simp
    -- WHY: `omega` treats `s / T k` as an unknown that might be negative, so it cannot find `h1` by itself.
    omega
  cases hc : sched s with
  | none => exact absurd hk ((hFP s).2 hc k)
  | some i =>
    refine ⟨i, ?_, rfl⟩
    by_contra hi
    rw [not_le] at hi
    exact ((hFP s).1 i hc).2 k hi hk

/- SKELETON · slots_le_sum_service   (milestone 4: used by `first_job_done_by`)
  If every slot before `R` goes to some task of `S`, these tasks share `R` slots.
  1. Induction on `R`; for `R = 0` there is nothing to show:                   R7, `omega`
  2. `R + 1`: `h` speaks about `R`, so `ih` now has a condition:               R7, second table
       checkpoint: ih : (∀ s < R, ∃ i ∈ S, sched s = some i) → R ≤ ∑ i ∈ S, service sched i R
                   h : ∀ s < R + 1, ∃ i ∈ S, sched s = some i
     Use `h` for the slots below `R` to meet it, then for slot `R` itself:     `have`, R15
       h1 : R ≤ ∑ i ∈ S, service sched i R
       hi : i ∈ S    hr : sched R = some i
  3. Milestone 1 under the sum, then split the sum:                            `simp only`, R16
       checkpoint: ⊢ R + 1 ≤ ∑ x ∈ S, service sched x R + ∑ x ∈ S, if sched R = some x then 1 else 0
  4. The second sum counts one task, the one that runs:                        `simp only [hr]`, R17, R18
       checkpoint: ⊢ R + 1 ≤ ∑ x ∈ S, service sched x R + if i ∈ S then 1 else 0
     remove the `if` and finish:                                               R19, `omega`
-/
-- MILESTONE (optional: change or delete)
theorem slots_le_sum_service {n : ℕ} {sched : ℕ → Option (Fin n)} (S : Finset (Fin n)) (R : ℕ)
    (h : ∀ s < R, ∃ i ∈ S, sched s = some i) : R ≤ ∑ i ∈ S, service sched i R := by
  induction R with
  | zero => omega
  | succ R ih =>
    have h1 := ih (fun s hs => h s (by omega))
    obtain ⟨i, hi, hr⟩ := h R (by omega)
    simp only [service_succ, Finset.sum_add_distrib]
    simp only [hr, Option.some.injEq, Finset.sum_ite_eq]
    rw [if_pos hi]
    omega

/- SKELETON · first_job_done_by   (after milestones 2, 3 and 4)
  Replace the `sorry` by `by` and indented tactics. Put the `by` where the `sorry` is, below the line
  `-- END SPEC`: the statement above that line must stay as it is.
  On paper first: suppose the job is late. Who used the `R` slots, and how many
  slots can each of them have used at most?
  1. Suppose not. State now:                                                   R14
       hlate : service sched k R < C k
       ⊢ False
  2. Milestone 3 says who runs before `R`.                                     `have`
  3. Milestone 4 turns that into an inequality. Which set `S` of tasks do you
     give it? It must hold `k` and the tasks above it, and you will want to
     split off `k`, so build it with `insert`. State the hypothesis of
     milestone 4 for this `S` as a fact, and prove it from step 2:             R15, R20, R6
  4. Apply milestone 4 and split off the term for `k`:                         R21
       hcount : R ≤ service sched k R + ∑ x with x < k, service sched x R
  5. Bound the sum term by term with milestone 2:                              R22
       hint : ∑ j with j < k, service sched j R ≤ ∑ j with j < k, ceilDiv R (T j) * C j
  6. `hlate`, `hcount`, `hint` and `hR` do not fit together:                   `omega`
-/
-- BEGIN SPEC
theorem first_job_done_by {n : ℕ} (C T : Fin n → ℕ) (hT : ∀ i, 0 < T i) (sched : ℕ → Option (Fin n))
    (hFP : IsFP C T sched) (k : Fin n) (R : ℕ)
    (hR : C k + ∑ j ∈ Finset.univ.filter (· < k), ceilDiv R (T j) * C j ≤ R) :
    C k ≤ service sched k R :=
-- END SPEC
  by
    by_contra hlate
    rw [not_le] at hlate
    -- WHY: late at `R` means waiting in every slot before `R`, so all `R` slots go to `k` and the tasks above it.
    have hbusy := busy_until hFP hlate
    have hmem : ∀ s < R, ∃ i ∈ insert k (Finset.univ.filter (· < k)), sched s = some i := by
      intro s hs
      obtain ⟨i, hik, hi⟩ := hbusy s hs
      refine ⟨i, ?_, hi⟩
      rcases hik.eq_or_lt with h | h
      · simp [h]
      · simp [h]
    have hcount := slots_le_sum_service _ R hmem
    rw [Finset.sum_insert (by simp)] at hcount
    have hint : ∑ j ∈ Finset.univ.filter (· < k), service sched j R ≤
        ∑ j ∈ Finset.univ.filter (· < k), ceilDiv R (T j) * C j := by
      apply Finset.sum_le_sum
      intro j hj
      exact service_le_released hT hFP j R
    omega

end H183

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Count the `R` slots twice. If the job of `k` is late, `k` is waiting during all of `[0, R)`, so no slot is idle
    and no slot goes to a task below `k`. All `R` slots went to `k` and the tasks above it. The test says that these
    tasks do not have enough work to fill `R` slots without finishing the job of `k`.
H2. Milestone 1: R1, R2, R3, R4, then R5, R6. Milestone 2: induction (R7); the case where `j` runs is the policy itself
    (R10), the other case is `ih` and a monotone product (R11). Milestone 3: prove `pending C T sched k s`, then split
    on `sched s` (R12); each case contradicts one half of the policy (R10). Milestone 4: induction (R7; here `ih` has a
    condition, see its second table) and milestone 1 under the sum (R16 → R17 → R18 → R19, see W4). Main theorem:
    contradiction (R14), milestone 4 for `k` and the tasks above it, split off `k` (R21), bound the rest with
    milestone 2 (R22, see W5), `omega`.
H3. Milestone 2, `j` runs: `have h1 := ((hFP t).1 j h).1`, `unfold pending at h1`, `rw [hc]`, `omega`.
    Milestone 3, the two cases: `exact absurd hk ((hFP s).2 hc k)` and `exact ((hFP s).1 i hc).2 k hi hk`.
    In the case `some i`, `refine ⟨i, ?_, rfl⟩` comes first.
    Milestone 4, step 2: `have h1 := ih (fun s hs => h s (by omega))`, then `obtain ⟨i, hi, hr⟩ := h R (by omega)`.
    Main theorem, step 3: `have hmem : ∀ s < R, ∃ i ∈ insert k (Finset.univ.filter (· < k)), sched s = some i`; after
    `refine ⟨i, ?_, hi⟩` and `rcases hik.eq_or_lt with h | h`, each case is `simp [h]`.
    Step 4: `have hcount := slots_le_sum_service _ R hmem`, `rw [Finset.sum_insert (by simp)] at hcount`.
-/
