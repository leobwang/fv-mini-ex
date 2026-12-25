/- M317 | LRU thrashes on a loop one page too big | 15-20 min | LRU, paging, Run, induction, generalizing the start state, block lemmas, decide, convert, List.replicate, mathlib
GOAL
  A fully associative cache holds `k = 3` pages. The loop `cyc n` is `n` passes over the four pages
  `0, 1, 2, 3`: one page too many. LRU keeps a recency list `r`, most recent first: `lruStep k r x`
  moves `x` to the front and keeps the first `k`; `lruMisses k r σ` serves the requests `σ` head first
  and counts the misses (a request not in `r` costs 1, a hit 0). (The spec names the list `c`.)
  `Run k C σ c` is E167's demand paging: from the cache contents `C` (a `Finset`), `σ` can be served
  with `c` misses (here `c` is a count), by the moves `nil`, `hit`, `load` (a miss with room) and
  `evict` (a miss with a full cache, victim `v` freely chosen). The topic assumes, without proof, that
  demand paging loses nothing against prefetching (loading a page before it is requested). This
  problem does not depend on that: a `Run` is one offline schedule, so its count bounds the optimum
  from above either way. Prove: (1) LRU misses all `4 * n` requests, both from the list `[3, 2, 1]`,
  which it holds after every pass, and from the empty list; (2) from the same pages `{1, 2, 3}` an
  offline run serves `cyc (3 * m)` with `4 * m` misses. So from the same start LRU has `12 * m` misses
  and this run `4 * m`: LRU is at least a factor `k = 3` worse than the optimum on this loop. That no run
  has fewer than `4 * m` misses, so that the factor is exactly 3, is true but not claimed.

GUIDE
  Entries R1–R15: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M317

-- BEGIN SPEC
-- Demand paging with capacity `k`: from cache `C`, the requests can be served with that many misses.
inductive Run {α : Type} [DecidableEq α] (k : ℕ) : Finset α → List α → ℕ → Prop where
  | nil (C : Finset α) : Run k C [] 0
  | hit {C : Finset α} {x : α} {σ : List α} {c : ℕ}
      (hx : x ∈ C) (rest : Run k C σ c) : Run k C (x :: σ) c
  | load {C : Finset α} {x : α} {σ : List α} {c : ℕ}
      (hx : x ∉ C) (hroom : C.card < k) (rest : Run k (insert x C) σ c) :
      Run k C (x :: σ) (c + 1)
  | evict {C : Finset α} {x v : α} {σ : List α} {c : ℕ}
      (hx : x ∉ C) (hv : v ∈ C) (hfull : C.card = k)
      (rest : Run k (insert x (C.erase v)) σ c) : Run k C (x :: σ) (c + 1)

/-- One LRU step: `x` to the front, then keep the `k` most recent pages. -/
def lruStep {α : Type} [DecidableEq α] (k : ℕ) (c : List α) (x : α) : List α :=
  (x :: c.erase x).take k

/-- Misses of LRU with `k` frames on `σ`, starting from the recency list `c`. -/
def lruMisses {α : Type} [DecidableEq α] (k : ℕ) : List α → List α → ℕ
  | _, [] => 0
  | c, x :: σ => (if x ∈ c then 0 else 1) + lruMisses k (lruStep k c x) σ

-- The loop: `n` passes over the four pages 0, 1, 2, 3.
def cyc (n : ℕ) : List ℕ := (List.replicate n [0, 1, 2, 3]).flatten
-- END SPEC

-- Peel one pass off the loop.
theorem cyc_succ (n : ℕ) : cyc (n + 1) = [0, 1, 2, 3] ++ cyc n := by
  simp only [cyc, List.replicate_succ, List.flatten_cons]

/- SKELETON · lru_from_321
  1. On paper: LRU's recency list after each request of one pass
       request            0           1           2           3
       from []            [0]         [1, 0]      [2, 1, 0]   [3, 2, 1]     4 misses
       from [3, 2, 1]     [0, 3, 2]   [1, 0, 3]   [2, 1, 0]   [3, 2, 1]     4 misses
     After the first pass each request is the page LRU dropped one step before, so every request
     misses, and every pass ends at [3, 2, 1].
  2. Helper `cyc_succ (n) : cyc (n + 1) = [0, 1, 2, 3] ++ cyc n`:     simp only [cyc, R1, R2]
  3. The theorem, by induction on `n`:                                                      R4
       zero: both sides compute to 0                                                     rfl
       succ: peel one pass off the goal                                        rw [cyc_succ]
             serve its four requests (name `lruMisses` and `lruStep`)                       R3
             checkpoint   ⊢ 1 + (1 + (1 + (1 + lruMisses 3 [3, 2, 1] (cyc n)))) = 4 * (n + 1)
             use the induction hypothesis, then finish                           rw [ih], R6
-/
-- BEGIN SPEC
theorem lru_from_321 (n : ℕ) : lruMisses 3 [3, 2, 1] (cyc n) = 4 * n :=
-- END SPEC
  by
    induction n with | zero => ?_ | succ n ih => ?_
    · rfl
    rw [cyc_succ]
    simp [lruMisses, lruStep]
    rw [ih]
    omega

/- SKELETON · lru_misses_every_request
  Induction straight from [] fails: its `ih` is about [], while the second pass starts at [3, 2, 1].
  1. Split `n`, since only the first pass starts at []:                                    R5
       zero: rfl
       succ: rw [cyc_succ], then R3; the goal is now the checkpoint of `lru_from_321`
             rw with that theorem, then finish                                              R6
-/
-- BEGIN SPEC
theorem lru_misses_every_request (n : ℕ) : lruMisses 3 [] (cyc n) = 4 * n :=
-- END SPEC
  by
    rcases n with _ | n
    · rfl
    -- WHY: the first pass from [] also ends at [3, 2, 1], so the helper takes over.
    rw [cyc_succ]
    simp [lruMisses, lruStep]
    rw [lru_from_321]
    omega

-- WHY: `Run` exposes no final cache, so the block goes in front of an arbitrary rest `h`.
theorem block (σ : List ℕ) (c : ℕ) (h : Run 3 {1, 2, 3} σ c) :
    Run 3 {1, 2, 3} (cyc 3 ++ σ) (c + 4) := by
  simp [cyc]
  apply Run.evict (v := 3) (by decide) (by decide) (by decide)
  apply Run.hit (by decide)
  apply Run.hit (by decide)
  apply Run.evict (v := 2) (by decide) (by decide) (by decide)
  apply Run.hit (by decide)
  apply Run.hit (by decide)
  apply Run.evict (v := 1) (by decide) (by decide) (by decide)
  apply Run.hit (by decide)
  apply Run.hit (by decide)
  apply Run.evict (v := 0) (by decide) (by decide) (by decide)
  apply Run.hit (by decide)
  apply Run.hit (by decide)
  -- WHY: the cache equals {1, 2, 3} only after evaluation; `decide` compares the two as sets.
  convert h using 1
  decide

theorem cyc_add (a b : ℕ) : cyc (a + b) = cyc a ++ cyc b := by
  simp only [cyc, List.replicate_add, List.flatten_append]

/- SKELETON · offline_run_on_loop
  1. On paper: Belady's rule (on a full miss, evict the page requested again farthest in the
     future) on the 12 requests of `cyc 3`; h = hit, eK = evict page K:
       request          0    1    2    3    0    1    2    3    0    1    2    3
       from {1, 2, 3}   e3   h    h    e2   h    h    e1   h    h    e0   h    h     4 misses
     The row ends with the cache {1, 2, 3} again, so every 3 passes cost 4 misses: 4 * m in all.
  2. `Run` names no final cache, so a block of requests goes IN FRONT of an arbitrary rest
     `h : Run 3 {1, 2, 3} σ c`. Helper
       block (σ c) (h) : Run 3 {1, 2, 3} (cyc 3 ++ σ) (c + 4)
     unfold the 12 requests into `0 :: 1 :: … :: σ`                                          R7
     one constructor per request, as in the table: victims named,
     side conditions inline                                                              R8, R9
     checkpoint   ⊢ Run 3 (insert 1 ((insert 2 ((insert 3 ((insert 0 ({1, 2, 3}.erase 3)).erase 2)).erase 1)).erase 0)) σ c
     that cache is {1, 2, 3} written differently: hand over to `h`                     R10, R11
  3. Helper `cyc_add (a b) : cyc (a + b) = cyc a ++ cyc b`:          simp only [cyc, R12, R13]
  4. The theorem, by induction on `m`:                                                       R4
       zero: no requests                                                                   R15
       succ: put one block in front                     R14 (`3 * (m + 1) = 3 + 3 * m`), step 3
             checkpoint   ⊢ Run 3 {1, 2, 3} (cyc 3 ++ cyc (3 * m)) (4 * (m + 1))
             step 2 applied to `ih`
-/
-- BEGIN SPEC
theorem offline_run_on_loop (m : ℕ) :
    Run 3 ({1, 2, 3} : Finset ℕ) (cyc (3 * m)) (4 * m) :=
-- END SPEC
  by
    induction m with | zero => ?_ | succ m ih => ?_
    · exact Run.nil _
    -- WHY: `3 + 3 * m`, not `3 * m + 3`: the block must come FIRST in the list.
    rw [show 3 * (m + 1) = 3 + 3 * m by omega, cyc_add]
    exact block _ _ ih

end M317

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Both parts need a statement about a state the loop RETURNS to. For LRU it is `lru_from_321` (W1); the
    run from [] reaches that state after one pass (W2). For the offline run: `Run` has no final cache, so
    prove a block lemma with an arbitrary rest:
    `Run 3 {1, 2, 3} σ c → Run 3 {1, 2, 3} (cyc 3 ++ σ) (c + 4)` (W3).
H2. One pass: `rw [cyc_succ]; simp [lruMisses, lruStep]`, then `rw [ih]; omega`. The block: `simp [cyc]`,
    then one `apply Run.hit (by decide)` or `apply Run.evict (v := K) (by decide) (by decide)
    (by decide)` per request (R8), with the victims K = 3, 2, 1, 0 in that order. End with
    `convert h using 1` and `decide` (R10, R11).
H3. Blocks by induction (W4): `zero` is `exact Run.nil _`; `succ` is
    `rw [show 3 * (m + 1) = 3 + 3 * m by omega, cyc_add]; exact block _ _ ih`.
-/
