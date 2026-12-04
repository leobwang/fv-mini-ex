/- M315 | Any window with k new pages forces a miss | 10-15 min | inductive relations, induction, generalize, rcases, Finset.erase, Finset.card, List.toFinset, omega, paging, mathlib
GOAL
  `Run k C σ c` is E167's demand paging: from cache `C` (room for `k` pages) the requests `σ` can be
  served with `c` misses (moves `nil`, `hit`, `load`, `evict`; that demand paging loses nothing
  against prefetching is assumed, not proved). `σ.toFinset` is the set of pages `σ` requests,
  `s.erase p` is `s` without `p`, `s.card` its size. Prove: (1) a 0-miss run requests only pages in
  `C`; (2) if `D` holds `p` and at most `k` pages and the window `w` requests at least `k` pages other
  than `p`, every way of serving `w` misses at least once (the lower-bound step behind OPT's cost).

GUIDE
  Entries R1–R11: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M315

-- BEGIN SPEC
-- Demand paging with a k-page cache: serve the requests from cache `C` with the given miss count.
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

/- SKELETON · zero_miss_run_cached
  1. On paper: with 0 misses every request is a `hit`, so it is in `C`, and a hit leaves `C` as it
     is; `load` and `evict` cost 1, so they cannot occur. Induction on the run `h` follows this.
  2. `induction h` refuses: the miss count `0` of `h` is not a variable. Make it one on `h`:      R1
       checkpoint   hc : 0 = c, h : Run k C σ c
  3. Induction on `h`, one goal per constructor; `hc` goes into every case
     and into the IH of `rest`:                                                                   R2
  4. Case `load`, case `evict`: the context has `hc : 0 = c✝ + 1`, impossible:                    R3
  5. Case `nil`: the empty request list asks for nothing:                                         R5
  6. Case `hit`: split off the head of the request list on the goal:                              R6
       checkpoint   ⊢ insert x✝ σ✝.toFinset ⊆ C✝
     prove it from the head (`hx`) and the tail (the IH applied to `hc`):                     R7, R4
-/
-- BEGIN SPEC
theorem zero_miss_run_cached {α : Type} [DecidableEq α] {k : ℕ} {C : Finset α} {σ : List α}
    (h : Run k C σ 0) : σ.toFinset ⊆ C :=
-- END SPEC
  by
    -- WHY: `induction h` needs every index of `h` to be a variable, and the miss count is `0`.
    generalize hc : 0 = c at h
    induction h with
    | nil C => simp
    | hit hx rest ih =>
      rw [List.toFinset_cons]
      exact Finset.insert_subset hx (ih hc)
    -- WHY: a miss costs 1, so these cases carry `hc : 0 = c✝ + 1`.
    | load => omega
    | evict => omega

/- SKELETON · full_window_forces_miss
  1. On paper: if `c = 0`, Part 1 puts every page of `w` in `D`, so the pages of `w` other than `p`
     are at most `D.card - 1 < D.card ≤ k` many (`p ∈ D` is the page that does not count),
     against `k ≤ (w.toFinset.erase p).card`.
  2. Split the miss count `c` on the goal list: `0` or `c + 1`:                                   R8
  3. Case `c + 1`: `1 ≤ c + 1` is arithmetic:                                                     R3
  4. Case `0` (there `h : Run k D w 0`): Part 1 on `h`:          have hsub := zero_miss_run_cached h
       checkpoint   hsub : w.toFinset ⊆ D
       checkpoint   ⊢ 1 ≤ 0
     remove `p` from both sides of that inclusion, then count both sides:                    R9, R10
     removing `p ∈ D` makes `D` strictly smaller (on `hp`):                                      R11
     the four `card` facts (with `hD`, `hw`) contradict each other:                               R3
-/
-- BEGIN SPEC
theorem full_window_forces_miss {α : Type} [DecidableEq α] {k c : ℕ} {D : Finset α}
    {w : List α} {p : α} (h : Run k D w c) (hp : p ∈ D) (hD : D.card ≤ k)
    (hw : k ≤ (w.toFinset.erase p).card) : 1 ≤ c :=
-- END SPEC
  by
    rcases c with _ | c
    · have hsub := zero_miss_run_cached h
      have h1 := Finset.card_le_card (Finset.erase_subset_erase p hsub)
      -- WHY: `card_erase_lt_of_mem` avoids `D.card - 1`, which needs `0 < D.card` on ℕ.
      have h2 := Finset.card_erase_lt_of_mem hp
      omega
    · omega

end M315

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Part 1 is an induction on the run `h`, but `induction` wants the miss count to be a variable.
    `generalize hc : 0 = c at h` (R1) fixes that; then `load` and `evict` are impossible cases.
    Part 2: do not induct again; split `c` (R8) and use Part 1 when `c = 0`.
H2. Part 1, case `hit`: `rw [List.toFinset_cons]` (R6), then `Finset.insert_subset` (R7) needs the
    head in `C` and the tail's pages in `C`; the IH gives the tail once you feed it `hc` (R4).
    Part 2: `Finset.erase_subset_erase p` and `Finset.card_le_card` (R9, R10) turn the inclusion into
    `(w.toFinset.erase p).card ≤ (D.erase p).card`.
H3. Part 1: `generalize hc : 0 = c at h; induction h with | nil C => simp | hit hx rest ih => …
    | load => omega | evict => omega`. Part 2, case `0`: with
    `Finset.card_le_card (Finset.erase_subset_erase p (zero_miss_run_cached h))` and
    `Finset.card_erase_lt_of_mem hp` in the context, `omega` closes `1 ≤ 0`.
-/
