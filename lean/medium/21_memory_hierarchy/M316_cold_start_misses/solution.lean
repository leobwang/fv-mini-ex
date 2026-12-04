/- M316 | Cold-start misses: every new page costs a miss | 15-20 min | rule induction, induction with, named case arguments, Finset sdiff, Finset.card_le_card, Finset.card_insert_le, List.toFinset, tauto, omega, paging, mathlib
GOAL
  `Run k C σ c` (E167): from cache `C` (room for `k` pages), the requests `σ` are served with `c` misses;
  that demand paging loses nothing to prefetching is assumed, not proved. Prove (1) each distinct page
  of `σ` not in `C` costs a miss, `(σ.toFinset \ C).card ≤ c`; (2) from `∅`, `σ.toFinset.card ≤ c`, any `k`.

GUIDE
  Entries R1–R14: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M316

-- BEGIN SPEC
-- Demand paging with k frames: from cache C, the requests σ can be served with c misses.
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

/- SKELETON · new_pages_cost_misses
  1. On paper, one constructor at a time. The new pages of `x :: σ` are `insert x σ.toFinset \ C`,
     and `ih` counts the new pages of `σ` against the cache AFTER the step:
       nil     no requests, no new pages                                  0 ≤ 0
       hit     `x ∈ C`, so `x` is not new: the same set as for `σ`       ih as it is
       load    a new page is `x`, or new against `insert x C`            at most ih + 1
       evict   a new page is `x`, or new against `insert x (C.erase v)`  at most ih + 1
     `hroom`, `hfull` and `hv` play no part: the bound holds for every `k`.
  2. Rule induction on `h`, one goal per constructor; name the implicit
     arguments `@hit C x σ c …` (and so on), since steps 4–6 write them                R1, R2
  3. nil: the empty list has no pages                                                 R13
  4. hit: rewrite the goal, R3 then R4 with `hx`, and finish with `ih`                R3, R4
     checkpoint   ⊢ (σ.toFinset \ C).card ≤ c
  5. load: rewrite the goal with R3, then
       hsub : insert x σ.toFinset \ C ⊆ insert x (σ.toFinset \ insert x C)
         proof: R5, then simp only [R6, R7] at `hy` and the goal, then R9
       R10 on `hsub`, R11 on `x` and `σ.toFinset \ insert x C`                         R10, R11
     checkpoint   h2 : (insert x (σ.toFinset \ insert x C)).card ≤ (σ.toFinset \ insert x C).card + 1
       finish from `h1`, `h2` and `ih`                                                R12
  6. evict: as step 5 with `insert x (C.erase v)` in place of `insert x C`;
     the simp only also needs R8 for the `erase`                                      R3, R5–R12
-/
-- BEGIN SPEC
theorem new_pages_cost_misses {α : Type} [DecidableEq α] (k : ℕ) (C : Finset α) (σ : List α)
    (c : ℕ) (h : Run k C σ c) : (σ.toFinset \ C).card ≤ c :=
-- END SPEC
  by
    -- WHY: name the implicit arguments with `@`; unnamed, they print as `C✝ x✝ σ✝`, while the
    -- signature's own `C σ c` stay in the context as different, unused variables.
    induction h with
    | nil C => simp
    | @hit C x σ c hx rest ih =>
        rw [List.toFinset_cons, Finset.insert_sdiff_of_mem _ hx]
        exact ih
    | @load C x σ c hx hroom rest ih =>
        rw [List.toFinset_cons]
        -- WHY: `ih` counts against the NEW cache `insert x C`, so the superset must use it too.
        have hsub : insert x σ.toFinset \ C ⊆ insert x (σ.toFinset \ insert x C) := by
          intro y hy
          simp only [Finset.mem_sdiff, Finset.mem_insert] at hy ⊢
          tauto
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_insert_le x (σ.toFinset \ insert x C)
        omega
    | @evict C x v σ c hx hv hfull rest ih =>
        rw [List.toFinset_cons]
        have hsub : insert x σ.toFinset \ C ⊆ insert x (σ.toFinset \ insert x (C.erase v)) := by
          intro y hy
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase] at hy ⊢
          tauto
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_insert_le x (σ.toFinset \ insert x (C.erase v))
        omega

/- SKELETON · cold_start_misses
  1. Do not start a new induction: `induction h` stops at once, because the
     cache `∅` in `h` is not a variable. Part 1 holds for every start cache:
     use it on `h`, at the cache `∅` (W3 makes the same move with `hgen`)
     checkpoint   h1 : (σ.toFinset \ ∅).card ≤ c
  2. Remove `\ ∅` from `h1`, then close the goal with it                               R14
-/
-- BEGIN SPEC
theorem cold_start_misses {α : Type} [DecidableEq α] (k : ℕ) (σ : List α) (c : ℕ)
    (h : Run k ∅ σ c) : σ.toFinset.card ≤ c :=
-- END SPEC
  by
    -- WHY: `induction h` fails here (the index `∅` is not a variable); Part 1 is the general form.
    have h1 := new_pages_cost_misses k ∅ σ c h
    rw [Finset.sdiff_empty] at h1
    exact h1

end M316

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Part 1 is rule induction on `h` (R1): one goal per constructor, and in `hit`, `load` and
    `evict` an `ih` about the rest of the run, counted against the cache after the step. Part 2 is
    Part 1 at `C = ∅`.
H2. `rw [List.toFinset_cons]` turns the new pages of `x :: σ` into `insert x σ.toFinset \ C` (R3).
    On a hit, `rw [Finset.insert_sdiff_of_mem _ hx]` drops `x` (R4). On a miss, show that set is a
    subset of `insert x (σ.toFinset \ C')`, `C'` being the cache after the step; then
    `Finset.card_le_card` and `Finset.card_insert_le` (R10, R11) bound it by ih's count plus 1.
H3. In each miss case the key line is the subset, with the cache that `ih` mentions on the right:
      load   `insert x σ.toFinset \ C ⊆ insert x (σ.toFinset \ insert x C)`
      evict  `insert x σ.toFinset \ C ⊆ insert x (σ.toFinset \ insert x (C.erase v))`
    Prove it pointwise as in W2 (R5, R6–R8 at `hy` and the goal, R9), then R10 on it and R11 on `x`
    and the set inside the `insert` give `omega` its bounds. Part 2: `Finset.sdiff_empty` (R14).
-/
