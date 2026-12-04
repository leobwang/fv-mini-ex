/- E167 | A paging run by hand | 2-3 min | inductive relations, constructors, apply, named arguments, decide, Finset, paging, mathlib
GOAL
  Demand paging with a fully associative cache of `k` pages. `Run k C σ c` says: from the cache
  contents `C` (a `Finset` of pages), the request list `σ` (served head first) can be served with
  `c` misses. Its four constructors are the only moves: `nil` (no requests left: 0 misses); `hit`
  (the page is in `C`: no cost); `load` (a miss with room, `C.card < k`: insert the page, cost 1);
  `evict` (a miss with a full cache, `C.card = k`: erase one victim `v ∈ C`, insert the page, cost 1).
  A page enters only on its own miss (no prefetch); that demand paging loses nothing against
  prefetching is a standard fact this topic assumes and does not prove. Prove that the requests
  `[1, 2, 1, 3, 1]` can be served from an empty 2-page cache with 3 misses.

GUIDE
  Entries R1–R7: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace E167

-- BEGIN SPEC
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
-- END SPEC

/- SKELETON · paging_run_three_misses
  1. On paper: the first request of the list picks the constructor, one request per step:
       1: miss, room     2: miss, room     1: hit     3: miss, full     1: hit     []: done
     At the request for 3 the cache {1, 2} is full and you choose the victim: pick the one that
     keeps the last request a hit, or the count comes out 4, not 3.
  2. Requests 1 and 2 (miss, room): apply `load`, its two side conditions proved inline        R1, R4, R5, R6
     Checkpoint: the goal is then `Run 2 (insert 2 (insert 1 ∅)) [1, 3, 1] 1`.
  3. Request 1 (hit): apply `hit`, its side condition inline                                   R1, R4, R5
  4. Request 3 (miss, full): apply `evict` with the victim named, three side conditions
     inline (without the name, `?v` appears and `decide` fails)                               R2, R3, R4, R5, R6
     Checkpoint: the goal is then `Run 2 (insert 3 ((insert 2 (insert 1 ∅)).erase 2)) [1] 0`.
  5. Request 1 (hit) as in step 3; then no requests and 0 misses are left                     R7
-/
-- BEGIN SPEC
theorem paging_run_three_misses : Run 2 (∅ : Finset ℕ) [1, 2, 1, 3, 1] 3 :=
-- END SPEC
  by
    apply Run.load (by decide) (by decide)
    apply Run.load (by decide) (by decide)
    apply Run.hit (by decide)
    -- WHY: `v` is not in the goal, so Lean cannot infer it; evicting 1 instead strands the last request.
    apply Run.evict (v := 2) (by decide) (by decide) (by decide)
    apply Run.hit (by decide)
    exact Run.nil _

end E167

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. `Run` is an inductive relation, so a proof of it is built from its constructors, one per request.
    `apply Run.load` turns the goal into the constructor's premises (R1), and the miss count `3` is
    matched against `c + 1`, so the remaining run must have 2 misses.
H2. Pass the side conditions as `(by decide)` arguments so only the `rest` goal is left (R4); `decide`
    evaluates `∈`, `∉` and `card` on the concrete cache (R5, R6). The victim `v` of `evict` appears
    only in the premises, so name it: `apply Run.evict (v := …)` (R2).
H3. Evict 2 (the next request after 3 is 1). The fourth step is
    `apply Run.evict (v := 2) (by decide) (by decide) (by decide)`, and the proof ends with
    `exact Run.nil _`.
-/
