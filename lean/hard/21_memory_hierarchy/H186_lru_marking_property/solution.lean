/- H186 | LRU keeps every page of a phase | 1-1.5 h | LRU, paging, marking property, prefix invariant, induction generalizing, List.take_append, List.erase_append_left, List.Perm, List.Nodup, List.toFinset, Finset.card, Finset.union_insert, Finset sdiff, mathlib
GOAL
  A fully associative cache holds at most `k` pages; a page is any type `α` with decidable
  equality. LRU keeps a recency list `c`, most recent first: `lruStep k c x` moves `x` to the front
  and keeps the first `k`; `lruMisses k c σ` serves the requests `σ` head first and counts the
  misses (a request not in `c` costs 1, a hit 0). `σ.toFinset` is the set of distinct pages of `σ`,
  `insert p s` is `s ∪ {p}`, `s.erase p` is `s` without `p`, and `.card` counts elements.
  Prove: (1) the phase lemma: from a list `p :: ℓ` (`p` most recent, `ℓ` anything), on a window `φ`
  whose pages together with `p` number at most `k`, LRU misses at most once per page of `φ` other
  than `p` (LRU is a marking algorithm); (2) if `σ` has at most `k` distinct pages, LRU from the empty
  list misses exactly once per distinct page (only compulsory misses).

GUIDE
  Entries R1–R39: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace H186

-- BEGIN SPEC
/-- One LRU step: `x` to the front, then keep the `k` most recent pages. -/
def lruStep {α : Type} [DecidableEq α] (k : ℕ) (c : List α) (x : α) : List α :=
  (x :: c.erase x).take k

/-- Misses of LRU with `k` frames on `σ`, starting from the recency list `c`. -/
def lruMisses {α : Type} [DecidableEq α] (k : ℕ) : List α → List α → ℕ
  | _, [] => 0
  | c, x :: σ => (if x ∈ c then 0 else 1) + lruMisses k (lruStep k c x) σ
-- END SPEC

/- SKELETON · take_fit   (milestone 1: used by step_hit and step_miss)
  A prefix `A` that fits in `k` survives `take k` whole; only the tail `R` is cut.
  1. Split the `take` over `++`:                                                        R1
     checkpoint   ⊢ List.take k A ++ List.take (k - A.length) R = A ++ List.take (k - A.length) R
  2. `take k A` → `A`, giving R2 the fact `h`; the two sides then agree:                R2
-/
-- MILESTONE (optional: change or delete)
theorem take_fit {α : Type} (k : ℕ) (A R : List α) (h : A.length ≤ k) :
    (A ++ R).take k = A ++ R.take (k - A.length) := by
  rw [List.take_append, List.take_of_length_le h]

/- SKELETON · step_hit   (milestone 2: used by phase_gen)
  Prove milestone 1 first. A hit on a page `x` of the prefix: `x` moves to the front of the
  prefix, the prefix keeps its length, and only the tail is cut.
  1. The witness is the cut tail that milestone 1 produces:
       refine ⟨R.take (k - (x :: A.erase x).length), ?_⟩
  2. Unfold `lruStep`; then, since `x ∈ A`, the erase acts on `A` only:                 R3, R4
  3. Regroup `x :: (A.erase x ++ R)` as `(x :: A.erase x) ++ R`:                        R5
  4. Milestone 1: `rw [take_fit]` rewrites the goal (closed by `rfl`) and, like R2
     without its fact, leaves its premise for the NEW prefix:                           rw [take_fit]
     checkpoint   ⊢ (x :: A.erase x).length ≤ k
  5. That prefix is a permutation of `A` (R6, on `hx`), so it has A's length (R7,
     right to left); then `hk`                                                          R6, R7
-/
-- MILESTONE (optional: change or delete)
theorem step_hit {α : Type} [DecidableEq α] (k : ℕ) (A R : List α) (x : α) (hx : x ∈ A)
    (hk : A.length ≤ k) : ∃ R', lruStep k (A ++ R) x = (x :: A.erase x) ++ R' := by
  refine ⟨R.take (k - (x :: A.erase x).length), ?_⟩
  rw [lruStep, List.erase_append_left _ hx, ← List.cons_append, take_fit]
  -- WHY: `take_fit` needs the NEW prefix to fit; it has A's length because it is a permutation of A.
  rw [← (List.perm_cons_erase hx).length_eq]
  exact hk

/- SKELETON · step_miss   (milestone 3: used by phase_gen)
  Prove milestone 1 first. A request `x` outside the prefix: whether or not `x` sits in the
  tail, the erase acts on the tail only, and `x` lands in front of the prefix.
  1. The witness: refine ⟨(R.erase x).take (k - (x :: A).length), ?_⟩
  2. Unfold `lruStep`; since `x ∉ A`, the erase acts on `R` only:                       R3, R8
  3. Regroup, then milestone 1, as in milestone 2:                                      R5, rw [take_fit]
     checkpoint   ⊢ (x :: A).length ≤ k
  4. That is `hk`                                                                       exact hk
-/
-- MILESTONE (optional: change or delete)
theorem step_miss {α : Type} [DecidableEq α] (k : ℕ) (A R : List α) (x : α) (hx : x ∉ A)
    (hk : (x :: A).length ≤ k) : ∃ R', lruStep k (A ++ R) x = (x :: A) ++ R' := by
  refine ⟨(R.erase x).take (k - (x :: A).length), ?_⟩
  rw [lruStep, List.erase_append_right _ hx, ← List.cons_append, take_fit]
  exact hk

/- SKELETON · phase_gen   (milestone 4: used by both spec theorems)
  Prove milestones 2 and 3 first.
  1. On paper: k = 3, start [1, 8, 9], window [2, 3, 2, 1]. The state is always A ++ R, where the
     prefix A holds, without repeats, page 1 and the window's pages served so far:
       request    state         A            R         miss
       start      [1, 8, 9]     [1]          [8, 9]
       2          [2, 1, 8]     [2, 1]       [8]       1     milestone 3
       3          [3, 2, 1]     [3, 2, 1]    []        1     milestone 3
       2          [2, 3, 1]     [2, 3, 1]    []        0     milestone 2
       1          [1, 2, 3]     [1, 2, 3]    []        0     milestone 2
     A never outgrows (A's pages ∪ the window's pages).card ≤ k, so `take k` never cuts into A
     (milestone 1). The count: misses still to come + A.length ≤ that card (here 2 + 1 ≤ 3).
  2. The statement starts with `∀ A R`, so the induction hypothesis holds for EVERY prefix
     and tail: induction on φ, then `intro A R hA hk` in each case                      R9, R10
  3. nil: `simp`, given `lruMisses` (no misses on []) and R11 on `hA` (A.toFinset.card = A.length)
  4. cons x φ:
       hlen : A.length ≤ k
         R11 on `hA` right to left, then card A's pages ≤ card of the union ≤ k:
         R12 with `hk`, then R13 on R14                                                 R11–R14
       move `insert x` outside the union, in `hk` and in the goal:                      R15, R16
     checkpoint   ⊢ lruMisses k (A ++ R) (x :: φ) + A.length ≤ (insert x (A.toFinset ∪ φ.toFinset)).card
     split on `x ∈ A`                                                                   R17
  5. Hit (`hx : x ∈ A`): milestone 2 on `hlen`, opened into `R'` and `hR'`              R18
       hp : A.Perm (x :: A.erase x)                                                    R6
       hset : (x :: A.erase x).toFinset = A.toFinset                    R19 on hp, then .symm
       `x` is already in the union: drop the `insert x` in `hk` and the goal            R20
       the induction hypothesis at the prefix `x :: A.erase x` and the tail R':
         no repeats by R21 on `hp` and `hA`; card premise: `hk` after rw [hset]
       goal: serve the request (R22), it is a hit (R23, `x ∈ A ++ R` by simp [hx]),
         and the state is `hR'`                                                         R22, R23, rw [hR']
       hypothesis: rw [hset, ← hp.length_eq] at it                                      R7
     checkpoint   this : lruMisses k (x :: A.erase x ++ R') φ + A.length ≤ (A.toFinset ∪ φ.toFinset).card
       finish                                                                          R27
  6. Miss (`hx : x ∉ A`): the new prefix is `x :: A`.
       hk' : ((x :: A).toFinset ∪ φ.toFinset).card ≤ k        R15, then R24, then `hk`
       hlen' : (x :: A).length ≤ k        as `hlen`, from hk', with R25 (`hA.cons hx`)
       milestone 3 on `hlen'`, then the induction hypothesis at `x :: A` and R'         R18, R25
       hypothesis: R15, R24 and `List.length_cons`; goal: R22, rw [hR']
       the cost is still an `if` (x may sit in R): split it, both cases arithmetic       R26, R27
-/
-- MILESTONE (optional: change or delete)
theorem phase_gen {α : Type} [DecidableEq α] (k : ℕ) (φ : List α) : ∀ (A R : List α), A.Nodup →
    (A.toFinset ∪ φ.toFinset).card ≤ k →
    lruMisses k (A ++ R) φ + A.length ≤ (A.toFinset ∪ φ.toFinset).card := by
  induction φ with
  | nil =>
    intro A R hA hk
    simp [lruMisses, List.toFinset_card_of_nodup hA]
  | cons x φ ih =>
    intro A R hA hk
    have hlen : A.length ≤ k := by
      rw [← List.toFinset_card_of_nodup hA]
      exact le_trans (Finset.card_le_card Finset.subset_union_left) hk
    rw [List.toFinset_cons, Finset.union_insert] at hk ⊢
    by_cases hx : x ∈ A
    · obtain ⟨R', hR'⟩ := step_hit k A R x hx hlen
      have hp := List.perm_cons_erase hx
      have hset : (x :: A.erase x).toFinset = A.toFinset := (List.toFinset_eq_of_perm _ _ hp).symm
      -- WHY: a hit adds no new page: `x` is already one of A's pages.
      rw [Finset.insert_eq_of_mem (by simp [hx])] at hk ⊢
      have := ih (x :: A.erase x) R' (hp.nodup hA) (by rw [hset]; exact hk)
      rw [lruMisses, if_pos (by simp [hx]), hR']
      rw [hset, ← hp.length_eq] at this
      omega
    · have hk' : ((x :: A).toFinset ∪ φ.toFinset).card ≤ k := by
        rw [List.toFinset_cons, Finset.insert_union]
        exact hk
      have hlen' : (x :: A).length ≤ k := by
        rw [← List.toFinset_card_of_nodup (hA.cons hx)]
        exact le_trans (Finset.card_le_card Finset.subset_union_left) hk'
      obtain ⟨R', hR'⟩ := step_miss k A R x hx hlen'
      have := ih (x :: A) R' (hA.cons hx) hk'
      rw [List.toFinset_cons, Finset.insert_union, List.length_cons] at this
      rw [lruMisses, hR']
      -- WHY: `x` may still sit in the tail R (a hit, cost 0); the bound pays 1 either way.
      split_ifs <;> omega

/- SKELETON · new_pages   (milestone 5: used by lru_compulsory_only)
  The lower bound, M316's argument for LRU: a page of σ that is not in the list costs a miss.
  1. The statement starts with `∀ c`: induction on σ, then `intro c`                    R9, R10
  2. nil: nothing to count                                                              simp
  3. cons x σ: first, LRU only brings in the requested page:
       hC : (lruStep k c x).toFinset ⊆ insert x c.toFinset
       proof: intro y hy, R28 at hy; R29 on hy puts y in `x :: c.erase x`; split that
              with R30; close the cases by `simp [h]` and `simp [R31 on h]`             R28–R31
     the induction hypothesis at `lruStep k c x`; serve the request (R22) and
     rewrite the new set (R15)                                                          R22, R15
     checkpoint   ⊢ (insert x σ.toFinset \ c.toFinset).card ≤ (if x ∈ c then 0 else 1) + lruMisses k (lruStep k c x) σ
     split on `x ∈ c`                                                                   R17
  4. Hit: `hxC : x ∈ c.toFinset` (R28); cost 0 (R23); x is not new (R32 with hxC);
     `insert x` disappears in hC (R20 with hxC); then σ's new pages against c lie
     among those against the new list (R33 with `Finset.Subset.refl _` and hC),
     R13 on that, and omega                                                             R28, R23, R32, R20, R33, R13, R27
  5. Miss: cost 1 (R23); the new pages of x :: σ lie in
       insert x (σ.toFinset \ (lruStep k c x).toFinset)
     (R34, with `have h := @hC y` and `List.mem_toFinset` added to the simp only);
     R13 on it, R35, then omega                                                         R23, R34, R13, R35, R27
-/
-- MILESTONE (optional: change or delete)
theorem new_pages {α : Type} [DecidableEq α] (k : ℕ) (σ : List α) : ∀ c : List α,
    (σ.toFinset \ c.toFinset).card ≤ lruMisses k c σ := by
  induction σ with
  | nil => intro c; simp
  | cons x σ ih =>
    intro c
    -- WHY: the new list holds `x` and pages of `c`, never anything else (no prefetch).
    have hC : (lruStep k c x).toFinset ⊆ insert x c.toFinset := by
      intro y hy
      rw [List.mem_toFinset] at hy
      rcases List.mem_cons.1 (List.mem_of_mem_take hy) with h | h
      · simp [h]
      · simp [List.mem_of_mem_erase h]
    have hih := ih (lruStep k c x)
    rw [lruMisses, List.toFinset_cons]
    by_cases hx : x ∈ c
    · have hxC : x ∈ c.toFinset := List.mem_toFinset.2 hx
      rw [if_pos hx, Finset.insert_sdiff_of_mem _ hxC]
      rw [Finset.insert_eq_of_mem hxC] at hC
      have h1 := Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl σ.toFinset) hC)
      omega
    · rw [if_neg hx]
      have hsub : insert x σ.toFinset \ c.toFinset ⊆
          insert x (σ.toFinset \ (lruStep k c x).toFinset) := by
        intro y hy
        have h := @hC y
        simp only [Finset.mem_sdiff, Finset.mem_insert, List.mem_toFinset] at hy h ⊢
        tauto
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_insert_le x (σ.toFinset \ (lruStep k c x).toFinset)
      omega

/- SKELETON · lru_phase_bound
  Prove milestone 4 first. (Start the proof with `by` after `-- END SPEC`.)
  1. Do not induct here: after one request the list is no longer `p :: ℓ`. Use milestone 4
     with the prefix [p] and the tail ℓ; both premises by simp (the card one with `h`):  R36
       have h1 := phase_gen k φ [p] ℓ (by simp) (by simpa using h)
  2. Clean up `h1` (`[p] ++ ℓ` is `p :: ℓ`, `[p].toFinset ∪ s` is `insert p s`):         R36
     checkpoint   h1 : lruMisses k (p :: ℓ) φ < (insert p φ.toFinset).card
  3. Inserting p, then erasing it, loses exactly p, whether or not p ∈ φ:
       h2 by R38 on R37 (`p ∈ insert p φ.toFinset`), then R39 at h2                     R37, R38, R39
     checkpoint   h2 : (φ.toFinset.erase p).card + 1 = (insert p φ.toFinset).card
  4. Arithmetic                                                                         R27
-/
-- BEGIN SPEC
theorem lru_phase_bound {α : Type} [DecidableEq α] (k : ℕ) (p : α) (ℓ φ : List α)
    (h : (insert p φ.toFinset).card ≤ k) :
    lruMisses k (p :: ℓ) φ ≤ (φ.toFinset.erase p).card :=
-- END SPEC
  by
    have h1 := phase_gen k φ [p] ℓ (by simp) (by simpa using h)
    simp at h1
    -- WHY: card (insert p s) = card (s.erase p) + 1 whether or not p ∈ s; go through erase.
    have h2 := Finset.card_erase_add_one (Finset.mem_insert_self p φ.toFinset)
    rw [Finset.erase_insert_eq_erase] at h2
    omega

/- SKELETON · lru_compulsory_only
  Prove milestones 4 and 5 first. (Start the proof with `by` after `-- END SPEC`.)
  1. Upper bound: milestone 4 with the empty prefix and the empty tail:
       have h1 := phase_gen k σ [] [] (by simp) (by simpa using h)                      R36
  2. Lower bound: milestone 5 from the empty list:        have h2 := new_pages k σ []
  3. Clean both up (`[] ++ []`, `[].length`, `∅ ∪ s`, `s \ ∅`):   simp at h1 h2           R36
     checkpoint   h1 : lruMisses k [] σ ≤ σ.toFinset.card
     checkpoint   h2 : σ.toFinset.card ≤ lruMisses k [] σ
  4. Two inequalities give the equation                                                 R27
-/
-- BEGIN SPEC
theorem lru_compulsory_only {α : Type} [DecidableEq α] (k : ℕ) (σ : List α)
    (h : σ.toFinset.card ≤ k) : lruMisses k [] σ = σ.toFinset.card :=
-- END SPEC
  by
    have h1 := phase_gen k σ [] [] (by simp) (by simpa using h)
    have h2 := new_pages k σ []
    simp at h1 h2
    omega

end H186

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Do not induct on the spec statements: after one request the list is no longer `p :: ℓ`, and
    the window has lost a page. Track the state as `A ++ R`: the prefix `A` (no repeats) holds `p`
    and the window's pages served so far; while `A` fits in `k`, `take k` only cuts `R`. Count
    `misses + A.length ≤ (A.toFinset ∪ φ.toFinset).card` (milestone 4; W3 shows the `∀`-induction).
H2. Milestone 1: R1, R2. Milestones 2 and 3: `List.erase_append_left`/`_right`, `← List.cons_append`,
    `take_fit`, and on a hit `List.perm_cons_erase` (W4). Milestone 4: induction on φ with `∀ A R` in
    the statement; the new prefix is `x :: A.erase x` (a permutation of `A`) on a hit and `x :: A`
    (`List.Nodup.cons`) on a miss. Milestone 5 is M316's argument, with
    `hC : (lruStep k c x).toFinset ⊆ insert x c.toFinset`.
H3. Milestone 4, cons case: `rw [List.toFinset_cons, Finset.union_insert] at hk ⊢`, then
    `by_cases hx : x ∈ A`. Hit: `rw [Finset.insert_eq_of_mem (by simp [hx])] at hk ⊢`,
    `have := ih (x :: A.erase x) R' (hp.nodup hA) (by rw [hset]; exact hk)`,
    `rw [lruMisses, if_pos (by simp [hx]), hR']`, `rw [hset, ← hp.length_eq] at this`, `omega`.
    Spec (1): `have h1 := phase_gen k φ [p] ℓ (by simp) (by simpa using h)`, `simp at h1`, then
    `Finset.card_erase_add_one (Finset.mem_insert_self p φ.toFinset)` and `Finset.erase_insert_eq_erase`.
-/
