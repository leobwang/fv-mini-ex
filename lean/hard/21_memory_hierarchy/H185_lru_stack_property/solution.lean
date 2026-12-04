/- H185 | LRU is a stack algorithm: no Belady anomaly | 40-60 min | LRU, paging, stack algorithm, inclusion property, simulation invariant, List.take, List.erase, induction generalizing, by_cases, split_ifs, omega, mathlib [R39]
GOAL
  A fully associative cache holds `k` pages; pages are values of a type `α` with decidable
  equality. LRU (least recently used) keeps a recency list `c`, most recent first. `lruStep k c x` serves the
  request `x`: `c.erase x` removes the first copy of `x` from `c` (if there is one), `x` goes to the
  front, and `l.take k` keeps the first `k` entries of the result (all of it if shorter).
  `lruMisses k c σ` serves the request list `σ` head first from `c` and counts the misses (a request
  not in the current list costs 1, a hit 0); `lruState k c σ` is the recency list it ends with.
  Prove that LRU is a stack algorithm: on every request list `σ`, from the empty list, the state with
  `k` frames is the first `k` entries of the state with `k + 1` frames (the inclusion property), and
  hence `k + 1` frames never miss more often than `k` frames. Unlike FIFO (E168), LRU has no Belady
  anomaly.

GUIDE
  Entries R1–R18: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace H185

-- BEGIN SPEC
/-- One LRU step: `x` to the front, then keep the `k` most recent pages. -/
def lruStep {α : Type} [DecidableEq α] (k : ℕ) (c : List α) (x : α) : List α :=
  (x :: c.erase x).take k

/-- Misses of LRU with `k` frames on `σ`, starting from the recency list `c`. -/
def lruMisses {α : Type} [DecidableEq α] (k : ℕ) : List α → List α → ℕ
  | _, [] => 0
  | c, x :: σ => (if x ∈ c then 0 else 1) + lruMisses k (lruStep k c x) σ

/-- The recency list of LRU with `k` frames after serving `σ`, starting from `c`. -/
def lruState {α : Type} [DecidableEq α] (k : ℕ) : List α → List α → List α
  | c, [] => c
  | c, x :: σ => lruState k (lruStep k c x) σ
-- END SPEC

/- SKELETON · take_lruStep_succ   (milestone 1: used by lruStep_take)
  Cutting the (k + 1)-frame step down to k entries is the same as cutting the unbounded step.
  1. Unfold `lruStep` on the left:                                                           R1
       checkpoint   ⊢ List.take k (List.take (k + 1) (x :: d.erase x)) = List.take k (x :: d.erase x)
  2. Two cuts are one cut, at the smaller length:                                            R3
       checkpoint   ⊢ List.take (min k (k + 1)) (x :: d.erase x) = List.take k (x :: d.erase x)
  3. min k (k + 1) = k; the rewrite then closes the goal:                                    R4
-/
-- MILESTONE (optional: change or delete)
theorem take_lruStep_succ {α : Type} [DecidableEq α] (k : ℕ) (d : List α) (x : α) :
    (lruStep (k + 1) d x).take k = (x :: d.erase x).take k := by
  -- WHY: `take_take` leaves `min k (k + 1)`, which `rw` cannot see is `k` without a lemma.
  rw [lruStep, List.take_take, Nat.min_eq_left (Nat.le_succ k)]

/- SKELETON · take_erase_take   (milestone 2: used by lruStep_take)
  The key list fact, and the hard step. On paper, with d = [1, 2, 3, 4] and k = 1, d.take 2 = [1, 2].
  Erasing 3 gives [1, 2] and [1, 2, 4], both cut to [1]; erasing 1 gives [2] and [2, 3, 4], both cut
  to [2]. No Nodup is needed: with the repeat d = [1, 2, 1], d.take 2 = [1, 2]; erasing 1 gives [2]
  and [2, 1], both cut to [2]. `erase` removes only the first copy, and when the two results differ
  only past the cut, the cut hides the difference.
  1. Induction on d, with k free in the hypothesis (the cons case needs ih at k - 1):       R6
       nil: `List.take (k + 1) []` and `[].erase x` reduce to [], so both sides are
            `List.take k []` (not [] itself: k is a variable); they are the same term    rfl
  2. cons y d: on the left, cut `(y :: d).take (k + 1)` to `y :: d.take k`:                 R7
       checkpoint   ⊢ List.take k ((y :: List.take k d).erase x) = List.take k ((y :: d).erase x)
  3. Split on whether the head is the erased page:                                           R8
  4. y = x: replace x by y everywhere; then erase the head, twice (once on each side):  R9, R10
       checkpoint   ⊢ List.take k (List.take k d) = List.take k d
     two cuts at k are one; the rewrite then closes the goal:                               R3, R5
  5. y ≠ x: the head stays; rewrite it out of `erase`, twice: the first rewrite hits the
     left side only, the second the right side:                                            R11
       checkpoint   ⊢ List.take k (y :: (List.take k d).erase x) = List.take k (y :: d.erase x)
     split k:                                                                               R12
       zero: both sides are []                                                             rfl
       succ k: W1's succ step, with `erase x` in place of `map f`: R7 on each side, then ih
               at the new k closes the goal
-/
-- MILESTONE (optional: change or delete)
theorem take_erase_take {α : Type} [DecidableEq α] (x : α) (d : List α) (k : ℕ) :
    ((d.take (k + 1)).erase x).take k = (d.erase x).take k := by
  -- WHY: generalize k: the cons case needs the hypothesis at the smaller length.
  induction d generalizing k with
  | nil => rfl
  | cons y d ih =>
    rw [List.take_succ_cons]
    by_cases hy : y = x
    · subst hy
      rw [List.erase_cons_head, List.erase_cons_head, List.take_take, Nat.min_self]
    · -- WHY: `erase_cons_tail` asks for `¬(y == x) = true`; `simpa` turns `hy` into that.
      rw [List.erase_cons_tail (by simpa using hy), List.erase_cons_tail (by simpa using hy)]
      cases k with
      | zero => rfl
      | succ k => rw [List.take_succ_cons, List.take_succ_cons, ih]

/- SKELETON · lruStep_take   (milestone 3: used by lruState_take and lruMisses_take)
  Prove milestones 1 and 2 first. One request keeps the inclusion: the k-frame step from the cut
  state is the cut of the (k + 1)-frame step.
  1. Milestone 1 on the right (`rw [take_lruStep_succ]`), then unfold `lruStep` on the left: R1
       checkpoint   ⊢ List.take k (x :: (List.take k d).erase x) = List.take k (x :: d.erase x)
  2. Split k:                                                                               R12
       zero: both sides are []                                                             rfl
  3. succ k: cut the head x off on both sides (R7, twice):                                  R7
       checkpoint   ⊢ x :: List.take k ((List.take (k + 1) d).erase x) = x :: List.take k (d.erase x)
     milestone 2 closes it:                                                 rw [take_erase_take]
-/
-- MILESTONE (optional: change or delete)
theorem lruStep_take {α : Type} [DecidableEq α] (k : ℕ) (d : List α) (x : α) :
    lruStep k (d.take k) x = (lruStep (k + 1) d x).take k := by
  rw [take_lruStep_succ, lruStep]
  cases k with
  | zero => rfl
  | succ k => rw [List.take_succ_cons, List.take_succ_cons, take_erase_take]

/- SKELETON · lruState_take   (milestone 4: used by lru_inclusion)
  Prove milestone 3 first. The inclusion from ANY start d, so that the induction hypothesis can be
  used at the state after the first request.
  1. Induction on σ, with d free in the hypothesis:                                          R6
       nil: `lruState` on [] returns its start, so both sides reduce to `List.take k d`;
            no unfolding needed                                                         rfl
  2. cons x σ: one request on each side (unfold `lruState` twice):                           R2
       checkpoint   ⊢ lruState k (lruStep k (List.take k d) x) σ =
                        List.take k (lruState (k + 1) (lruStep (k + 1) d x) σ)
  3. The k-frame step from the cut state is the cut step:                    rw [lruStep_take]
       checkpoint   ⊢ lruState k (List.take k (lruStep (k + 1) d x)) σ =
                        List.take k (lruState (k + 1) (lruStep (k + 1) d x) σ)
  4. That is ih at d := lruStep (k + 1) d x; the rewrite closes the goal:              rw [ih]
-/
-- MILESTONE (optional: change or delete)
theorem lruState_take {α : Type} [DecidableEq α] (k : ℕ) (d σ : List α) :
    lruState k (d.take k) σ = (lruState (k + 1) d σ).take k := by
  -- WHY: generalize d: after one request the start state is `lruStep (k + 1) d x`, not `d`.
  induction σ generalizing d with
  | nil => rfl
  | cons x σ ih => rw [lruState, lruState, lruStep_take, ih]

/- SKELETON · lruMisses_take   (milestone 5: used by lru_no_belady_anomaly)
  Prove milestone 3 first. The miss bound from ANY start d.
  1. Induction on σ, with d free in the hypothesis:                                          R6
       nil: unfold both sides (R2, twice); `0 ≤ 0` closes by itself
  2. cons x σ: one request on each side, then milestone 3 on the right:     R2, rw [lruStep_take]
       checkpoint   ⊢ (if x ∈ d then 0 else 1) + lruMisses (k + 1) (lruStep (k + 1) d x) σ ≤
                        (if x ∈ List.take k d then 0 else 1) + lruMisses k (List.take k (lruStep (k + 1) d x)) σ
  3. The rest of the requests: ih at the next state of the big cache:                        R13
       h1 : lruMisses (k + 1) (lruStep (k + 1) d x) σ ≤ lruMisses k (List.take k (lruStep (k + 1) d x)) σ
  4. The first request: a hit for k frames is a hit for k + 1 frames. Split on
     `x ∈ List.take k d`:                                                                    R8
       x ∈ List.take k d: both `if`s are 0; the second needs `x ∈ d`, from R15 on hx:  R14, R15
         checkpoint   ⊢ 0 + lruMisses (k + 1) (lruStep (k + 1) d x) σ ≤
                          0 + lruMisses k (List.take k (lruStep (k + 1) d x)) σ
         then h1 and arithmetic, with the two `lruMisses` terms as atoms:                    R17
       x ∉ List.take k d: the right `if` is 1 (R14); split the left `if`, then R17 on
       both goals:                                                                    R14, R16, R17
-/
-- MILESTONE (optional: change or delete)
theorem lruMisses_take {α : Type} [DecidableEq α] (k : ℕ) (d σ : List α) :
    lruMisses (k + 1) d σ ≤ lruMisses k (d.take k) σ := by
  induction σ generalizing d with
  | nil => rw [lruMisses, lruMisses]
  | cons x σ ih =>
    rw [lruMisses, lruMisses, lruStep_take]
    have h1 := ih (lruStep (k + 1) d x)
    by_cases hx : x ∈ d.take k
    · -- WHY: a hit with k frames is a hit with k + 1 frames: the k-frame list is a prefix.
      rw [if_pos hx, if_pos (List.mem_of_mem_take hx)]
      omega
    · rw [if_neg hx]
      split_ifs <;> omega

/- SKELETON · lru_inclusion
  Prove milestone 4 first.
  1. On paper: Belady's sequence [1, 2, 3, 4, 1, 2, 5, …], the recency lists after each request:
       request   1     2       3          4             1             2             5
       k = 3     [1]   [2, 1]  [3, 2, 1]  [4, 3, 2]     [1, 4, 3]     [2, 1, 4]     [5, 2, 1]
       k = 4     [1]   [2, 1]  [3, 2, 1]  [4, 3, 2, 1]  [1, 4, 3, 2]  [2, 1, 4, 3]  [5, 2, 1, 4]
     Each 3-frame list is the first 3 entries of the 4-frame list below it. Induction on σ straight
     from [] fails: after the first request the start is no longer [], and the hypothesis is only
     about []. Milestone 4 proves it from every start d; here d = [].
  2. Add milestone 4 at d = [] to the context:                                               R13
       checkpoint   h : lruState k (List.take k []) σ = List.take k (lruState (k + 1) [] σ)
  3. Cut the empty list in h:                                                                R18
  4. h is the goal:                                                                     exact h
-/
-- BEGIN SPEC
theorem lru_inclusion {α : Type} [DecidableEq α] (k : ℕ) (σ : List α) :
    lruState k [] σ = (lruState (k + 1) [] σ).take k :=
-- END SPEC
  by
    have h := lruState_take k [] σ
    rw [List.take_nil] at h
    exact h

/- SKELETON · lru_no_belady_anomaly
  Prove milestone 5 first.
  1. On paper: on Belady's sequence the inclusion means every 3-frame hit is a 4-frame hit, so
     the misses after each request are never more with 4 frames:
       requests served   1  2  3  4  5  6  7  8  9  10  11  12
       misses, k = 3     1  2  3  4  5  6  7  7  7   8   9  10
       misses, k = 4     1  2  3  4  4  4  5  5  5   6   7   8
     As in lru_inclusion, induction from [] fails; milestone 5 holds from every start d.
  2. Add milestone 5 at d = [] to the context:                                               R13
       checkpoint   h : lruMisses (k + 1) [] σ ≤ lruMisses k (List.take k []) σ
  3. Cut the empty list in h:                                                                R18
  4. h is the goal:                                                                     exact h
-/
-- BEGIN SPEC
theorem lru_no_belady_anomaly {α : Type} [DecidableEq α] (k : ℕ) (σ : List α) :
    lruMisses (k + 1) [] σ ≤ lruMisses k [] σ :=
-- END SPEC
  by
    have h := lruMisses_take k [] σ
    rw [List.take_nil] at h
    exact h

end H185

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Neither theorem goes through by induction from `[]`: after one request the state is no longer
    `[]`. Generalize the start: prove `lruState k (d.take k) σ = (lruState (k + 1) d σ).take k` and
    `lruMisses (k + 1) d σ ≤ lruMisses k (d.take k) σ` for every `d` (`induction σ generalizing d`),
    then use them at `d = []` with `List.take_nil`.
H2. Both inductions rest on one step fact (milestone 3): `lruStep k (d.take k) x =
    (lruStep (k + 1) d x).take k`. After `List.take_take` and `cases k`, it comes down to milestone 2,
    `((d.take (k + 1)).erase x).take k = (d.erase x).take k`, by `induction d generalizing k` and
    `by_cases hy : y = x`. For the misses, a hit with k frames is a hit with k + 1 frames:
    `List.mem_of_mem_take`.
H3. Milestone 2, cons case: `rw [List.take_succ_cons]; by_cases hy : y = x`; then
      `subst hy; rw [List.erase_cons_head, List.erase_cons_head, List.take_take, Nat.min_self]`, or
      `rw [List.erase_cons_tail (by simpa using hy), List.erase_cons_tail (by simpa using hy)]`,
      `cases k`, `rfl` and `rw [List.take_succ_cons, List.take_succ_cons, ih]`.
    Milestone 5, cons case: `rw [lruMisses, lruMisses, lruStep_take]`,
      `have h1 := ih (lruStep (k + 1) d x)`, `by_cases hx : x ∈ d.take k`, then
      `rw [if_pos hx, if_pos (List.mem_of_mem_take hx)]; omega` or `rw [if_neg hx]; split_ifs <;> omega`.
-/
