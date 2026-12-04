/- H190 | Cache-oblivious transpose needs only compulsory misses | 2 h | ideal cache, cache-oblivious, tall cache, demand paging, induction generalizing, List.flatten, List.toFinset, Finset.image, Finset.card, pigeonhole, Nat division, divisibility, mathlib
GOAL
  An n × n matrix A with n = 2 ^ k is stored row-major at word address 0 (entry (i, l) at
  i * n + l); its transpose Aᵀ is written row-major at n * n. `trace n j r c` lists the word
  addresses the recursive transpose touches at level j, on the 2 ^ j × 2 ^ j block whose top-left
  entry is (row r, column c): level 0 reads A(r, c) and writes Aᵀ(c, r); level j + 1 does the four
  quadrants in turn. It never mentions the line or cache size (it is cache-oblivious). A line holds
  B = 2 ^ β words and word x lies in line x / B, so `.map (· / 2 ^ β)` gives the line requests.
  `Run M C σ m` (frozen as in E167 and M316; the k in its comment is the frame count, here M lines)
  says the requests σ can be served from the cache contents C with m misses by demand paging (a
  line enters only on its own miss; that this loses nothing against prefetching is assumed, not
  proved). The ideal cache evicts knowing the whole trace, so it incurs at most m misses when such
  a `Run` exists. Assume β ≤ k and the tall cache 2 * B ≤ M: M counts lines, so the cache holds
  M * B ≥ 2 * B² words (Frigo et al.'s M = Ω(B²)), enough for one aligned B × B block, which touches
  B lines of A and B lines of Aᵀ. Prove that some `Run` from the empty cache has a miss count (the
  theorem's `∃ c`, not trace's column c) with c * B ≤ 2 * 4 ^ k, i.e. at most 2n²/B misses. That
  is the number of lines A and Aᵀ occupy; with M316's lower bound and the fact that the trace
  touches them all (neither is proved here), every miss is compulsory.

GUIDE
  Entries R1–R49: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace H190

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

-- Word addresses the recursive transpose touches on the 2 ^ j × 2 ^ j block at (r, c) of an
-- n × n matrix: A row-major at 0, Aᵀ row-major at n * n.
def trace (n : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, r, c => [r * n + c, n * n + c * n + r]
  | j + 1, r, c =>
      trace n j r c ++ trace n j r (c + 2 ^ j) ++ trace n j (r + 2 ^ j) c ++
        trace n j (r + 2 ^ j) (c + 2 ^ j)
-- END SPEC

/- SKELETON · run_block   (milestone 1: used by run_blocks)
  The ideal cache inside one block: never evict a line the rest of the block still needs.
  1. On paper: M = 2, start C = {5}, block b = [1, 2, 1], then the rest σ.
       request   cache before   move                                           misses
       1         {5}            load (room: 1 < 2)                             1
       2         {5, 1}         evict 5: it is not in {2, 1}, the rest of b    2
       1         {1, 2}         hit                                            2
     Two misses = the pages of b not in C, ({1, 2} \ {5}).card. Evicting 1 at request 2 would cost
     a third. Such a victim always exists when the cache is full: insert x C has M + 1 pages, while
     insert x b.toFinset (the rest of the block) has at most M, so a cached page lies outside it.
  2. Induction on b with C free; `hb` mentions b, so `ih` takes it as an argument:           R1
       nil: `simpa using hσ C hC`                                                           R2
  3. cons x b: R3 at hb and the goal:                                                         R3
       checkpoint   ⊢ ∃ c, Run M C (x :: b ++ σ) c ∧ c ≤ (insert x b.toFinset \ C).card + K
     hb' : b.toFinset.card ≤ M: R5 on R4 at x and b.toFinset, then R19                R4, R5, R19
  4. Split on `hx : x ∈ C`:                                                                   R6
     hit: ih at hb' and C (R7), then `refine ⟨c, Run.hit hx hrun, ?_⟩`                    R7, R8
       checkpoint   ⊢ c ≤ (insert x b.toFinset \ C).card + K
       R9 with hx, then `exact hc`                                                            R9
  5. x ∉ C: split on `hroom : C.card < M`                                                     R6
     load: hC' : (insert x C).card ≤ M (R10 at x and C, then R19); ih at hb' and
       insert x C (R7); `refine ⟨c + 1, Run.load hx hroom hrun, ?_⟩`                 R10, R7, R8
       checkpoint   ⊢ c + 1 ≤ (insert x b.toFinset \ C).card + K
       hsub : insert x (b.toFinset \ insert x C) ⊆ insert x b.toFinset \ C
         proof: intro y hy, R11 at hy ⊢, then R12                                        R11, R12
       hnot : x ∉ b.toFinset \ insert x C                                                    R13
       R5 on hsub, then R14 with hnot at h1:                                             R5, R14
       checkpoint   h1 : (b.toFinset \ insert x C).card + 1 ≤ (insert x b.toFinset \ C).card
       finish from h1 and hc                                                                 R19
  6. evict: hfull : C.card = M (R19). The victim, by counting:
       hlt : (insert x b.toFinset).card < (insert x C).card: R14 with hx, then R19       R14, R19
       R15 on hlt (obtain ⟨v, hvC, hvb⟩), then R16 at hvC and hvb:                     R15, R16
       checkpoint   hvb : ¬v = x ∧ v ∉ b.toFinset
       hv : v ∈ C                                                                            R17
       hC' : (insert x (C.erase v)).card ≤ M: R10 at x and C.erase v, R18 on hv, R19
                                                                                    R10, R18, R19
       ih at insert x (C.erase v), then `refine ⟨c + 1, Run.evict hx hv hfull hrun, ?_⟩`  R7, R8
       the rest as in step 5 with insert x (C.erase v) in place of insert x C; R11 also
       needs `Finset.mem_erase`                                                    R11–R14, R19
-/
-- MILESTONE (optional: change or delete)
theorem run_block {α : Type} [DecidableEq α] (M K : ℕ) (σ : List α)
    (hσ : ∀ D : Finset α, D.card ≤ M → ∃ c, Run M D σ c ∧ c ≤ K) (b : List α)
    (hb : b.toFinset.card ≤ M) (C : Finset α) (hC : C.card ≤ M) :
    ∃ c, Run M C (b ++ σ) c ∧ c ≤ (b.toFinset \ C).card + K := by
  -- WHY: C must stay free: after a load or an eviction, the rest of the block starts from a new cache.
  induction b generalizing C with
  | nil => simpa using hσ C hC
  | cons x b ih =>
      rw [List.toFinset_cons] at hb ⊢
      have hb' : b.toFinset.card ≤ M := by
        have h1 := Finset.card_le_card (Finset.subset_insert x b.toFinset)
        omega
      by_cases hx : x ∈ C
      · obtain ⟨c, hrun, hc⟩ := ih hb' C hC
        refine ⟨c, Run.hit hx hrun, ?_⟩
        rw [Finset.insert_sdiff_of_mem _ hx]
        exact hc
      · by_cases hroom : C.card < M
        · have hC' : (insert x C).card ≤ M := by
            have h1 := Finset.card_insert_le x C
            omega
          obtain ⟨c, hrun, hc⟩ := ih hb' (insert x C) hC'
          refine ⟨c + 1, Run.load hx hroom hrun, ?_⟩
          -- WHY: `hc` counts against the NEW cache `insert x C`, so the subset must use it too.
          have hsub : insert x (b.toFinset \ insert x C) ⊆ insert x b.toFinset \ C := by
            intro y hy
            simp only [Finset.mem_sdiff, Finset.mem_insert] at hy ⊢
            grind
          have hnot : x ∉ b.toFinset \ insert x C := by simp
          have h1 := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hnot] at h1
          omega
        · have hfull : C.card = M := by omega
          have hlt : (insert x b.toFinset).card < (insert x C).card := by
            rw [Finset.card_insert_of_notMem hx]
            omega
          -- WHY: the victim must lie outside the rest of the block, or that block misses on it again.
          obtain ⟨v, hvC, hvb⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
          simp only [Finset.mem_insert, not_or] at hvC hvb
          have hv : v ∈ C := by tauto
          have hC' : (insert x (C.erase v)).card ≤ M := by
            have h1 := Finset.card_insert_le x (C.erase v)
            have h2 := Finset.card_erase_add_one hv
            omega
          obtain ⟨c, hrun, hc⟩ := ih hb' (insert x (C.erase v)) hC'
          refine ⟨c + 1, Run.evict hx hv hfull hrun, ?_⟩
          have hsub : insert x (b.toFinset \ insert x (C.erase v)) ⊆ insert x b.toFinset \ C := by
            intro y hy
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase] at hy ⊢
            grind
          have hnot : x ∉ b.toFinset \ insert x (C.erase v) := by simp
          have h1 := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hnot] at h1
          omega

/- SKELETON · run_blocks   (milestone 2: used by transpose_compulsory)
  Prove milestone 1 first. Blocks one after another, each with at most m pages.
  1. On paper: blocks [[1, 2, 1], [3, 1], [4]] with m = 2. Milestone 1 serves each block for at
     most its own pages, 2 + 2 + 1 ≤ 3 * 2, and its hypothesis hσ (any start D with D.card ≤ M can
     serve the rest) is exactly the induction hypothesis for the later blocks.
  2. Induction on bs with C free:                                                             R1
       nil: `exact ⟨0, Run.nil C, by simp⟩`                                                  R8
  3. cons b bs: hb : b.toFinset.card ≤ m is hbs at b (`by simp` proves b ∈ b :: bs);
     hrest : ∀ b' ∈ bs, b'.toFinset.card ≤ m likewise (`by simp [hb']`)
     milestone 1 with K := bs.length * m, σ := bs.flatten, hσ := ih hrest, hb by R19        R7
       checkpoint   hc : c ≤ (b.toFinset \ C).card + bs.length * m
     h1 : (b.toFinset \ C).card ≤ b.toFinset.card                                       R20, R5
  4. `refine ⟨c, ?_, ?_⟩`: the run by R21, then `exact hrun`                                  R21
     the count: R22                                                                          R22
       checkpoint   ⊢ c ≤ bs.length * m + m
     finish from hc, h1, hb                                                                  R19
-/
-- MILESTONE (optional: change or delete)
theorem run_blocks {α : Type} [DecidableEq α] (M m : ℕ) (hm : m ≤ M) (bs : List (List α))
    (hbs : ∀ b ∈ bs, b.toFinset.card ≤ m) (C : Finset α) (hC : C.card ≤ M) :
    ∃ c, Run M C bs.flatten c ∧ c ≤ bs.length * m := by
  induction bs generalizing C with
  | nil => exact ⟨0, Run.nil C, by simp⟩
  | cons b bs ih =>
      have hb : b.toFinset.card ≤ m := hbs b (by simp)
      have hrest : ∀ b' ∈ bs, b'.toFinset.card ≤ m := fun b' hb' => hbs b' (by simp [hb'])
      -- WHY: milestone 1's `hσ` is exactly the induction hypothesis: the later blocks can start
      -- from any cache with at most M lines.
      obtain ⟨c, hrun, hc⟩ :=
        run_block M (bs.length * m) bs.flatten (ih hrest) b (by omega) C hC
      have h1 := Finset.card_le_card (Finset.sdiff_subset (s := b.toFinset) (t := C))
      refine ⟨c, ?_, ?_⟩
      · rw [List.flatten_cons]
        exact hrun
      · rw [List.length_cons, Nat.add_one_mul]
        omega

/- SKELETON · trace_mem   (milestone 3: used by block_lines)
  Every word of a level-j block is entry (r + i, c + l) of A or entry (c + l, r + i) of Aᵀ,
  with i, l < 2 ^ j.
  1. On paper: trace 4 1 0 2, the 2 × 2 block at row 0, column 2 of a 4 × 4 matrix, is
       [2, 24, 3, 28, 6, 25, 7, 29]
     reads (0 + i) * 4 + (2 + l) = 2, 3, 6, 7 and writes 16 + (2 + l) * 4 + (0 + i) = 24, 28, 25, 29.
  2. Induction on j with r c free:                                                            R1
  3. zero: R23 at hx                                                                         R23
       checkpoint   hx : x = r * n + c ∨ x = n * n + c * n + r
     witnesses 0 and 0, the last component `by simpa using hx`                          R27, R2
  4. succ j: R24 at hx (four parts), R26 on the goal                                    R24, R26
       checkpoint   ⊢ ∃ i < 2 ^ j * 2, ∃ l < 2 ^ j * 2, x = (r + i) * n + (c + l) ∨ x = n * n + (c + l) * n + (r + i)
     R25: one goal per quadrant; in each, ih at that quadrant's corner (R7). Second quadrant,
     ih at r and c + 2 ^ j:                                                              R25, R7
       checkpoint   h : x = (r + i) * n + (c + 2 ^ j + l) ∨ x = n * n + (c + 2 ^ j + l) * n + (r + i)
     witnesses i and 2 ^ j + l (shift by 2 ^ j where the quadrant is shifted), bounds by
     omega, the last component by R28                                                  R27, R28
-/
-- MILESTONE (optional: change or delete)
theorem trace_mem (n j r c x : ℕ) (hx : x ∈ trace n j r c) :
    ∃ i < 2 ^ j, ∃ l < 2 ^ j, x = (r + i) * n + (c + l) ∨ x = n * n + (c + l) * n + (r + i) := by
  induction j generalizing r c with
  | zero =>
      simp only [trace, List.mem_cons, List.not_mem_nil, or_false] at hx
      exact ⟨0, by norm_num, 0, by norm_num, by simpa using hx⟩
  | succ j ih =>
      simp only [trace, List.mem_append] at hx
      rw [pow_succ]
      rcases hx with ((h | h) | h) | h
      · obtain ⟨i, hi, l, hl, h⟩ := ih r c h
        exact ⟨i, by omega, l, by omega, h⟩
      · obtain ⟨i, hi, l, hl, h⟩ := ih r (c + 2 ^ j) h
        exact ⟨i, by omega, 2 ^ j + l, by omega, by simpa only [add_assoc] using h⟩
      · obtain ⟨i, hi, l, hl, h⟩ := ih (r + 2 ^ j) c h
        exact ⟨2 ^ j + i, by omega, l, by omega, by simpa only [add_assoc] using h⟩
      · obtain ⟨i, hi, l, hl, h⟩ := ih (r + 2 ^ j) (c + 2 ^ j) h
        exact ⟨2 ^ j + i, by omega, 2 ^ j + l, by omega, by simpa only [add_assoc] using h⟩

/- SKELETON · block_lines   (milestone 4: used by trace_blocks)
  Prove milestone 3 first. An aligned B × B block (B = 2 ^ β) touches at most 2 * B lines.
  1. On paper: n = 4, B = 2, the block at (0, 2). Words 2, 3, 6, 7 of A lie in lines 1, 1, 3, 3:
     row r + i of the block is the one line ((r + i) * n + c) / B. Words 24, 28, 25, 29 of Aᵀ lie
     in lines 12, 14, 12, 14: column c + l becomes row c + l of Aᵀ, the line
     (n * n + (c + l) * n + r) / B. So 2 + 2 = 2 * B lines.
  2. hsub : the block's lines ⊆
       (range B).image (fun i => ((r + i) * n + c) / B) ∪ (range B).image (fun l => (n * n + (c + l) * n + r) / B)
     intro y hy, R29 at hy, then R30                                                    R29, R30
     R31 on the goal:                                                                        R31
       checkpoint   ⊢ (∃ a < 2 ^ β, ((r + a) * n + c) / 2 ^ β = x / 2 ^ β) ∨ ∃ a < 2 ^ β, (n * n + (c + a) * n + r) / 2 ^ β = x / 2 ^ β
     milestone 3 on hx: obtain ⟨i, hi, l, hl, h | h⟩                                        R7
     A: `left`, `refine ⟨i, hi, ?_⟩`, hd : 2 ^ β ∣ (r + i) * n + c                    R32, R33
       checkpoint   ⊢ ((r + i) * n + c) / 2 ^ β = x / 2 ^ β
       rw [h, ← add_assoc], R34 with hd, R35 with hl, then rw [Nat.add_zero]           R34, R35
     Aᵀ: `right`, witness l, hd : 2 ^ β ∣ n * n + (c + l) * n + r (R33, `Dvd.dvd.add`
       twice), the same rewrites with hi                                       R32–R35
  3. Count: R5 on hsub, R36, R37 twice (once per row-line function), R38 at h3 h4  R5, R36–R38
       checkpoint   h3 : (Finset.image (fun i => ((r + i) * n + c) / 2 ^ β) (Finset.range (2 ^ β))).card ≤ 2 ^ β
     finish                                                                                  R19
-/
-- MILESTONE (optional: change or delete)
theorem block_lines (n β r c : ℕ) (hn : 2 ^ β ∣ n) (hr : 2 ^ β ∣ r) (hc : 2 ^ β ∣ c) :
    ((trace n β r c).map (· / 2 ^ β)).toFinset.card ≤ 2 * 2 ^ β := by
  have hsub : ((trace n β r c).map (· / 2 ^ β)).toFinset ⊆
      (Finset.range (2 ^ β)).image (fun i => ((r + i) * n + c) / 2 ^ β) ∪
        (Finset.range (2 ^ β)).image (fun l => (n * n + (c + l) * n + r) / 2 ^ β) := by
    intro y hy
    simp only [List.mem_toFinset, List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range]
    obtain ⟨i, hi, l, hl, h | h⟩ := trace_mem n β r c x hx
    · left
      refine ⟨i, hi, ?_⟩
      have hd : 2 ^ β ∣ (r + i) * n + c := Dvd.dvd.add (Dvd.dvd.mul_left hn _) hc
      rw [h, ← add_assoc, Nat.add_div_of_dvd_right hd, Nat.div_eq_of_lt hl, Nat.add_zero]
    · right
      refine ⟨l, hl, ?_⟩
      have hd : 2 ^ β ∣ n * n + (c + l) * n + r :=
        Dvd.dvd.add (Dvd.dvd.add (Dvd.dvd.mul_left hn _) (Dvd.dvd.mul_left hn _)) hr
      rw [h, ← add_assoc, Nat.add_div_of_dvd_right hd, Nat.div_eq_of_lt hi, Nat.add_zero]
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le ((Finset.range (2 ^ β)).image (fun i => ((r + i) * n + c) / 2 ^ β))
    ((Finset.range (2 ^ β)).image (fun l => (n * n + (c + l) * n + r) / 2 ^ β))
  have h3 := Finset.card_image_le (s := Finset.range (2 ^ β)) (f := fun i => ((r + i) * n + c) / 2 ^ β)
  have h4 := Finset.card_image_le (s := Finset.range (2 ^ β)) (f := fun l => (n * n + (c + l) * n + r) / 2 ^ β)
  rw [Finset.card_range] at h3 h4
  omega

/- SKELETON · trace_blocks   (milestone 5: used by transpose_compulsory)
  Prove milestone 4 first. The line trace of level β + j is 4 ^ j aligned B × B blocks in a row.
  1. On paper: n = 4, β = 1, j = 1. trace 4 2 0 0 is the blocks at (0, 0), (0, 2), (2, 0), (2, 2)
     in that order; their line lists are
       [0, 8, 0, 10, 2, 8, 2, 10], [1, 12, 1, 14, 3, 12, 3, 14], [4, 9, …], [5, 13, …]
     4 = 4 ^ 1 blocks, each with 4 = 2 * B lines.
  2. Induction on j with r c free:                                                            R1
  3. zero: the one block, `refine ⟨[(trace n β r c).map (· / 2 ^ β)], by simp, by simp, ?_⟩`
     (β + 0 is β)                                                                             R2
       checkpoint   ⊢ ∀ b ∈ [List.map (fun x => x / 2 ^ β) (trace n β r c)], b.toFinset.card ≤ 2 * 2 ^ β
     intro b hb, R39, rw [hb], milestone 4                                                    R39
  4. succ j: hd : 2 ^ β ∣ 2 ^ (β + j)                                                        R40
     ih at the four corners (r, c), (r, c + 2 ^ (β + j)), (r + 2 ^ (β + j), c),
     (r + 2 ^ (β + j), c + 2 ^ (β + j)), with `Dvd.dvd.add hr hd` (and hc hd) for the
     shifted ones; obtain ⟨b1, e1, l1, h1⟩, … ⟨b4, e4, l4, h4⟩                         R33, R7
     `refine ⟨b1 ++ b2 ++ b3 ++ b4, ?_, ?_, ?_⟩`
       checkpoint   ⊢ List.map (fun x => x / 2 ^ β) (trace n (β + (j + 1)) r c) = (b1 ++ b2 ++ b3 ++ b4).flatten
     equation: R41 (unfold `trace`), then R42 with e1–e4                                R41, R42
     length: R43 with l1–l4 and `pow_succ`                                              R43, R26
       checkpoint   ⊢ 4 ^ j + 4 ^ j + 4 ^ j + 4 ^ j = 4 ^ j * 4
       finish                                                                                R19
     bound: intro b hb, `simp only [List.mem_append] at hb`, R25, then
       `exacts [h1 b hb, h2 b hb, h3 b hb, h4 b hb]`                                         R25
-/
-- MILESTONE (optional: change or delete)
theorem trace_blocks (n β : ℕ) (hn : 2 ^ β ∣ n) (j r c : ℕ) (hr : 2 ^ β ∣ r) (hc : 2 ^ β ∣ c) :
    ∃ bs : List (List ℕ), (trace n (β + j) r c).map (· / 2 ^ β) = bs.flatten ∧
      bs.length = 4 ^ j ∧ ∀ b ∈ bs, b.toFinset.card ≤ 2 * 2 ^ β := by
  induction j generalizing r c with
  | zero =>
      refine ⟨[(trace n β r c).map (· / 2 ^ β)], by simp, by simp, ?_⟩
      intro b hb
      rw [List.mem_singleton] at hb
      rw [hb]
      exact block_lines n β r c hn hr hc
  | succ j ih =>
      have hd : 2 ^ β ∣ 2 ^ (β + j) := pow_dvd_pow 2 (Nat.le_add_right β j)
      obtain ⟨b1, e1, l1, h1⟩ := ih r c hr hc
      obtain ⟨b2, e2, l2, h2⟩ := ih r (c + 2 ^ (β + j)) hr (Dvd.dvd.add hc hd)
      obtain ⟨b3, e3, l3, h3⟩ := ih (r + 2 ^ (β + j)) c (Dvd.dvd.add hr hd) hc
      obtain ⟨b4, e4, l4, h4⟩ :=
        ih (r + 2 ^ (β + j)) (c + 2 ^ (β + j)) (Dvd.dvd.add hr hd) (Dvd.dvd.add hc hd)
      refine ⟨b1 ++ b2 ++ b3 ++ b4, ?_, ?_, ?_⟩
      -- WHY: the equation of `trace` needs the level as `_ + 1`; `β + (j + 1)` is not written so.
      · rw [← Nat.add_assoc, trace]
        simp only [List.map_append, List.flatten_append, e1, e2, e3, e4]
      · simp only [List.length_append, l1, l2, l3, l4, pow_succ]
        omega
      · intro b hb
        simp only [List.mem_append] at hb
        rcases hb with ((hb | hb) | hb) | hb
        exacts [h1 b hb, h2 b hb, h3 b hb, h4 b hb]

/- SKELETON · transpose_compulsory
  Prove milestones 2 and 5 first.
  1. On paper: n = 4 (k = 2), B = 2 (β = 1), M = 4 lines. The trace is 4 blocks of at most 4 lines
     each, so the ideal cache misses at most 16 times, and 16 * 2 = 32 = 2 * 4 ^ 2. The trace
     touches 16 distinct lines (`decide` checks it), and from an empty cache every distinct line
     costs a miss (M316), so all 16 misses are compulsory.
  2. Write k as β + j:                                                                       R44
  3. milestone 5 at n := 2 ^ (β + j), j, r = c = 0; divisibility by R40 (`pow_dvd_pow 2 hβ`)
     and R45; obtain ⟨bs, hbs, hlen, hcard⟩                                        R40, R45, R7
  4. milestone 2 with m := 2 * 2 ^ β, hm := htall, C := ∅ (its card by `simp`);
     obtain ⟨c, hrun, hc⟩                                                                    R7
       checkpoint   ⊢ ∃ c, Run M ∅ (List.map (fun x => x / 2 ^ β) (trace (2 ^ (β + j)) (β + j) 0 0)) c ∧ c * 2 ^ β ≤ 2 * 4 ^ (β + j)
  5. `refine ⟨c, ?_, ?_⟩`; the run: rw [hbs], then `exact hrun`
  6. the count: rw [hlen] at hc, R46 on hc with the factor 2 ^ β                             R46
     h2 : (4 : ℕ) ^ β = 2 ^ β * 2 ^ β                                                        R47
     R48 on the goal:                                                                        R48
       checkpoint   ⊢ c * 2 ^ β ≤ 2 * (2 ^ β * 2 ^ β * 4 ^ j)
     finish                                                                                  R49
-/
-- BEGIN SPEC
theorem transpose_compulsory (k β M : ℕ) (hβ : β ≤ k) (htall : 2 * 2 ^ β ≤ M) :
    ∃ c, Run M ∅ ((trace (2 ^ k) k 0 0).map (· / 2 ^ β)) c ∧ c * 2 ^ β ≤ 2 * 4 ^ k :=
-- END SPEC
  by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hβ
    obtain ⟨bs, hbs, hlen, hcard⟩ :=
      trace_blocks (2 ^ (β + j)) β (pow_dvd_pow 2 hβ) j 0 0 (dvd_zero _) (dvd_zero _)
    obtain ⟨c, hrun, hc⟩ := run_blocks M (2 * 2 ^ β) htall bs hcard ∅ (by simp)
    refine ⟨c, ?_, ?_⟩
    · rw [hbs]
      exact hrun
    · rw [hlen] at hc
      -- WHY: `omega` cannot multiply `hc` by `2 ^ β`; scale it first (the factor comes first).
      have h1 := Nat.mul_le_mul_right (2 ^ β) hc
      have h2 : (4 : ℕ) ^ β = 2 ^ β * 2 ^ β := by
        rw [← mul_pow]
        norm_num
      rw [pow_add, h2]
      linarith

end H190

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Split the proof in two halves that never meet: paging (milestones 1, 2) knows nothing about
    matrices, layout (milestones 3, 4, 5) knows nothing about caches. The level-β blocks of the
    trace are B × B, touch at most 2 * B ≤ M lines each, and there are 4 ^ (k - β) of them.
H2. Milestone 1 is `induction b generalizing C` with three cases (hit, load, evict) and the count
    (b.toFinset \ C).card. On a full cache, the victim comes from
    `Finset.exists_mem_notMem_of_card_lt_card` on (insert x b.toFinset).card < (insert x C).card.
    Milestone 4: every line of the block is ((r + i) * n + c) / B or (n * n + (c + l) * n + r) / B
    (`Nat.add_div_of_dvd_right`, `Nat.div_eq_of_lt`), so the lines lie in a union of two images of
    `Finset.range B`.
H3. Milestone 1, load case: ih at `insert x C`, `refine ⟨c + 1, Run.load hx hroom hrun, ?_⟩`, then
    `hsub : insert x (b.toFinset \ insert x C) ⊆ insert x b.toFinset \ C` (by `intro y hy`,
    `simp only [Finset.mem_sdiff, Finset.mem_insert] at hy ⊢`, `grind`), `Finset.card_le_card hsub`,
    `rw [Finset.card_insert_of_notMem (by simp)] at h1` and `omega`. Main theorem:
    `obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hβ`, milestone 5 at `0 0`, milestone 2 at `∅` with
    `m := 2 * 2 ^ β`, then `Nat.mul_le_mul_right (2 ^ β) hc`, `rw [pow_add, h2]` and `linarith`.
-/
