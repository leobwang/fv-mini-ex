/- H188 | Sleator-Tarjan: LRU is k-competitive | 1.5-2 h | LRU, paging, competitive analysis, phases, Run, cases on a relation, induction generalizing, List.take, List.erase, List.Nodup, Finset.card, omega, mathlib
GOAL
  A fully associative cache holds `k` pages; a page is any type `α` with decidable equality.
  `Run k C σ c` is E167's demand paging: from the cache contents `C` (a `Finset`), the request list
  `σ` (served head first) can be served with `c` misses by the moves `nil`, `hit`, `load` (a miss
  with room) and `evict` (a miss with a full cache, victim `v ∈ C` freely chosen). Every offline
  algorithm, the optimal one (OPT) included, is such a run; that demand paging loses nothing against
  prefetching is assumed, not proved. LRU keeps a recency list, most recent first: `lruStep k c x`
  moves `x` to the front of `c` and keeps the first `k` entries; `lruMisses k c σ` counts LRU's
  misses on `σ` from `c` (a request not in the list costs 1, a hit 0). Prove Sleator and Tarjan's
  theorem that LRU is k-competitive: from the empty cache, LRU misses at most `k` times as often as
  any run, `lruMisses k [] σ ≤ k * c` whenever `Run k ∅ σ c`.

GUIDE
  Entries R1–R54: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace H188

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
-- END SPEC

/- SKELETON · lruStep_prefix   (milestone 1: used twice by lru_phase_bound)
  If the recency list is `A ++ R` and `x :: A.erase x` fits in `k` frames, one LRU step keeps
  `x :: A.erase x` as a prefix: the pages of `A` survive, whatever happens to `R`.
  1. On paper, k = 3, A = [3, 1], R = [4, 2]:
       x = 1 (in A):   (A ++ R).erase 1 = [3, 4, 2] = A.erase 1 ++ R,  step = [1, 3, 4] = [1, 3] ++ [4]
       x = 5 (not):    (A ++ R).erase 5 = [3, 1, 4, 2] = A ++ R.erase 5, step = [5, 3, 1] = [5, 3, 1] ++ []
     Either way the erase is `A.erase x ++ (something)`; prove that first.
  2. State it and prove it by a split on `x ∈ A`:                                  R3, R4, R5, R6
       checkpoint   hR₂ : (A ++ R).erase x = A.erase x ++ R₂
  3. Split k on the goal list; case zero: `hk : (A.erase x).length < 0`:            R7, R8
  4. Case succ k: give the witness `R₂.take (k - (A.erase x).length)`:                         R16
     unfold `lruStep`, use hR₂, cut the head `x` off:                                   R1, R9
       checkpoint   ⊢ x :: List.take k (A.erase x ++ R₂) = x :: A.erase x ++ List.take (k - (A.erase x).length) R₂
  5. Cut the append, and `A.erase x` (which fits, by hk) is kept whole:     R10, R11 with R8
       checkpoint   ⊢ x :: (A.erase x ++ List.take (k - (A.erase x).length) R₂) = x :: A.erase x ++ List.take (k - (A.erase x).length) R₂
     the right side is `(x :: A.erase x) ++ …`, which computes to the left side:            rfl
-/
-- MILESTONE (optional: change or delete)
theorem lruStep_prefix {α : Type} [DecidableEq α] {k : ℕ} (A R : List α) (x : α)
    (hk : (A.erase x).length < k) :
    ∃ R', lruStep k (A ++ R) x = (x :: A.erase x) ++ R' := by
  -- WHY: whether the erased copy sits in `A` or in `R`, what follows `A.erase x` is some list.
  obtain ⟨R₂, hR₂⟩ : ∃ R₂, (A ++ R).erase x = A.erase x ++ R₂ := by
    by_cases hx : x ∈ A
    · exact ⟨R, List.erase_append_left R hx⟩
    · refine ⟨R.erase x, ?_⟩
      rw [List.erase_append_right R hx, List.erase_of_not_mem hx]
  cases k with
  | zero => omega
  | succ k =>
    refine ⟨R₂.take (k - (A.erase x).length), ?_⟩
    rw [lruStep, hR₂, List.take_succ_cons, List.take_append, List.take_of_length_le (by omega)]
    rfl

/- SKELETON · run_split   (milestone 2: used at each phase boundary of lru_phase_bound)
  A run over `w ++ x :: σ` splits into a run over the window `w ++ [x]` and a run over `σ` from the
  cache `D` it leaves; `D` holds `x` (its last request) and at most `k` pages.
  1. On paper: a `Run` has no final state, so the cut is made by walking along `w`: the first
     request picks the constructor, the rest of the run is the induction hypothesis.
  2. Induction on w, with C and r free in the hypothesis (h and hC come along):            R12
  3. Case nil: `h : Run k C ([] ++ x :: σ) r`. Split h by its move for x (the window's only,
     hence last, request), naming the implicit victim of `evict`:                         R13, R14
       hit:   D = C, r₁ = 0; build the one-request run from constructors:               R15, R16
       load:  D = insert x C, r₁ = 1; `x ∈ D` by R18; the card from R19 and hroom, by R8
       evict: D = insert x (C.erase v), r₁ = 1; after the tuple:                       R16, R18
         checkpoint   ⊢ (insert x (C.erase v)).card ≤ k
       R20 on `x` and `C.erase v`, R21 on `hv`, then R8
  4. Case cons y w: split h by its move for y (R13, R14), and in each case use ih on `rest`
     (it reads `Run k _ (w.append (x :: σ)) _`, the same as `w ++ x :: σ`):                R17
       checkpoint   h1 : Run k C (w ++ [x]) r₁
     the card bound ih needs is R19 (load) or R20 + R21 (evict), by R8;
     rebuild: put the y-move in front of h1, add 1 to r₁ for load/evict:         R15, R16 with R8
-/
-- MILESTONE (optional: change or delete)
theorem run_split {α : Type} [DecidableEq α] {k : ℕ} {C : Finset α} {r : ℕ} (w : List α) (x : α)
    (σ : List α) (h : Run k C (w ++ x :: σ) r) (hC : C.card ≤ k) :
    ∃ D r₁ r₂, Run k C (w ++ [x]) r₁ ∧ Run k D σ r₂ ∧ r = r₁ + r₂ ∧ x ∈ D ∧ D.card ≤ k := by
  -- WHY: `C` and `r` change along the run, so the IH must hold for every cache and count.
  induction w generalizing C r with
  | nil =>
    cases h with
    | hit hx rest => exact ⟨C, 0, _, .hit hx (.nil C), rest, by omega, hx, hC⟩
    | load hx hroom rest =>
      refine ⟨insert x C, 1, _, .load hx hroom (.nil _), rest, by omega,
        Finset.mem_insert_self x C, ?_⟩
      have h1 := Finset.card_insert_of_notMem hx
      omega
    -- WHY: `@` names the implicit victim `v`, which the card bound mentions.
    | @evict _ _ v _ _ hx hv hfull rest =>
      refine ⟨_, 1, _, .evict hx hv hfull (.nil _), rest, by omega, Finset.mem_insert_self _ _, ?_⟩
      have h1 := Finset.card_insert_le x (C.erase v)
      have h2 := Finset.card_erase_lt_of_mem hv
      omega
  | cons y w ih =>
    cases h with
    | hit hy rest =>
      obtain ⟨D, r₁, r₂, h1, h2, hr, hxD, hD⟩ := ih rest hC
      exact ⟨D, r₁, r₂, .hit hy h1, h2, hr, hxD, hD⟩
    | load hy hroom rest =>
      have h3 := Finset.card_insert_of_notMem hy
      obtain ⟨D, r₁, r₂, h1, h2, hr, hxD, hD⟩ := ih rest (by omega)
      exact ⟨D, r₁ + 1, r₂, .load hy hroom h1, h2, by omega, hxD, hD⟩
    | @evict _ _ v _ _ hy hv hfull rest =>
      have h3 := Finset.card_insert_le y (C.erase v)
      have h4 := Finset.card_erase_lt_of_mem hv
      obtain ⟨D, r₁, r₂, h1, h2, hr, hxD, hD⟩ := ih rest (by omega)
      exact ⟨D, r₁ + 1, r₂, .evict hy hv hfull h1, h2, by omega, hxD, hD⟩

/- SKELETON · zero_miss_run_cached   (milestone 3; used by milestone 4)
  M315 proves the same theorem: if you did it, paste your proof. Its entries are repeated here.
  1. On paper: with 0 misses every request is a hit, so it is in C, and a hit leaves C as it is.
  2. Make the miss count in h a variable (`induction h` needs that):                         R22
       checkpoint   hc : 0 = c, h : Run k C σ c
  3. Induction on h, naming the cases `| nil C`, `| hit hx rest ih`, `| load`, `| evict`:      R23
       load, evict: `hc : 0 = c✝ + 1` is impossible:                                         R8
       nil: the empty list requests nothing:                                                R24
       hit: rewrite the cons in the goal:                                                   R25
         checkpoint   ⊢ insert x✝ σ✝.toFinset ⊆ C✝
       then the insert is a subset by hx and `ih hc`:                                       R26
-/
-- MILESTONE (optional: change or delete)
theorem zero_miss_run_cached {α : Type} [DecidableEq α] {k : ℕ} {C : Finset α} {σ : List α}
    (h : Run k C σ 0) : σ.toFinset ⊆ C := by
  -- WHY: `induction h` needs every index of `h` to be a variable, and the miss count is `0`.
  generalize hc : 0 = c at h
  induction h with
  | nil C => simp
  | hit hx rest ih =>
    rw [List.toFinset_cons]
    exact Finset.insert_subset hx (ih hc)
  | load => omega
  | evict => omega

/- SKELETON · full_window_forces_miss   (milestone 4; OPT's cost per phase)
  M315 proves the same theorem: if you did it, paste your proof. Its entries are repeated here.
  1. On paper: with 0 misses, milestone 3 puts the window's pages in D, so the pages other than p
     are fewer than D.card ≤ k, against hw.
  2. Split c:                                                                               R27
  3. Case 0: milestone 3 on h gives `w.toFinset ⊆ D`; erase p on both sides (R28 on that fact,
     element p) and compare cards (R29 on the result):
       checkpoint   h1 : (w.toFinset.erase p).card ≤ (D.erase p).card
     D loses a page when p is erased (R21 on hp); with hw and hD, then                       R8
  4. Case c + 1: the goal `1 ≤ c + 1` is linear:                                              R8
-/
-- MILESTONE (optional: change or delete)
theorem full_window_forces_miss {α : Type} [DecidableEq α] {k c : ℕ} {D : Finset α}
    {w : List α} {p : α} (h : Run k D w c) (hp : p ∈ D) (hD : D.card ≤ k)
    (hw : k ≤ (w.toFinset.erase p).card) : 1 ≤ c := by
  rcases c with _ | c
  · have hsub := zero_miss_run_cached h
    have h1 := Finset.card_le_card (Finset.erase_subset_erase p hsub)
    have h2 := Finset.card_erase_lt_of_mem hp
    omega
  · omega

/- SKELETON · lru_phase_bound   (milestone 5, the heart: used by lru_is_k_competitive)
  Prove milestones 1, 2 and 4 first. A phase starts at a page p that OPT's cache D holds; φ is the
  part of the phase served so far, and the LRU list is A ++ R, where A lists the phase's pages most
  recent first (every page of A is p or was requested in φ). Then OPT's run over φ ++ τ pays r, and
  LRU pays on τ at most k * r + k minus what the phase has already used, A.length.
  1. On paper, k = 2, after the first request p = 1 (list [1], A = [1], OPT holds {1}):
       request       2         1         3 (new phase)    2
       LRU list      [2, 1]    [1, 2]    [3, 1]           [2, 3]
       A             [2, 1]    [1, 2]    [3]              [2, 3]
       LRU misses    1         0         1                1
     At 3 the window φ ++ [3] = [2, 1, 3] has k = 2 pages other than p = 1, so OPT, which holds
     only k pages, misses inside it (milestone 4). The phase paid A.length = k, the new phase
     starts at p = 3 with A = [3].
  2. Induction on τ, with A R φ p D r free in the hypothesis:                                R12
       nil: unfold `lruMisses`, then hlen closes it:                                       R2, R8
  3. cons x τ: unfold one request:                                                           R2
       checkpoint   ⊢ A.length + ((if x ∈ A ++ R then 0 else 1) + lruMisses k (lruStep k (A ++ R) x) τ) ≤ k * r + k
     split on the phase boundary, `x ∉ A ∧ k ≤ A.length`:                                  R4
  4. Boundary (x is a new page and A is full). Milestone 2 on hrun at the window φ ++ [x]:   R17
       checkpoint   h1 : Run k D (φ ++ [x]) r₁, h2 : Run k D' τ r₂, hr : r = r₁ + r₂
     OPT pays in the window (milestone 4 on h1). Its last premise says the window has k pages
     other than p, hw : k ≤ ((φ ++ [x]).toFinset.erase p).card. Prove it from three facts:
       e1 : (x :: A).toFinset.card = k + 1          (A is Nodup and x ∉ A)    R30, R31, R51, R8
       e2 : (x :: A).toFinset ⊆ insert p (φ ++ [x]).toFinset    (by hsub)          R32, R33
       e4 : erasing p from the insert costs one page:                            R18, R34, R35
         checkpoint   e4 : ((φ ++ [x]).toFinset.erase p).card + 1 = (insert p (φ ++ [x]).toFinset).card
       then R29 on e2, and R8
     LRU's step at a boundary is milestone 1 with an empty A. Its premise
     `([].erase x).length < k` is `0 < k` after simp (R40), and 0 < k holds as D holds p (R36, R8);
     milestone 1 speaks about `[] ++ (A ++ R)`, so clean that up in its result:                  R37
       checkpoint   hR' : lruStep k (A ++ R) x = x :: [].erase x ++ R'
     rewrite the goal with hR'. Use ih at the new phase: it starts at x, A = [x], nothing
     served yet, OPT's cache D' (R38). Its premises, in order: R41; `[x].length ≤ k` by R40;
     `∀ y ∈ [x], y = x ∨ y ∈ []` by simp; hxD, hD' from milestone 2; and the run, which ih
     wants as `Run k D' ([] ++ τ) r₂`: h2 up to simp (R39):
       checkpoint   hih : [x].length + lruMisses k ([x] ++ R') τ ≤ k * r₂ + k
     tidy hih and the goal (R42); omega cannot relate k * r₂ to k * r, so prove
     k * (r₂ + 1) ≤ k * r (R43) and multiply it out (R44):
       checkpoint   ⊢ A.length + ((if x ∈ A ++ R then 0 else 1) + lruMisses k (x :: R') τ) ≤ k * r + k
     both branches of the `if`:                                                       R45, R8
  5. Inside the phase (x ∈ A, or A has room). Prove hk : (A.erase x).length < k by a split
     on x ∈ A (R47, or R6 and R46 against the negated boundary), then milestone 1 and rewrite the
     goal. The phase grows to φ ++ [x] and its pages are x :: A.erase x. Prove the subset fact
     for them first, as its own `have` (R49 on hy, then hsub; `simp` closes `x ∈ φ ++ [x]` and,
     given `h : y ∈ φ`, `simp [h]` closes `y = p ∨ y ∈ φ ++ [x]`):
       checkpoint   hsub' : ∀ y ∈ x :: A.erase x, y = p ∨ y ∈ φ ++ [x]
     Use ih with the same p, D and run (R38). Its premises, in order: Nodup by R31 and R48;
     the length `(x :: A.erase x).length ≤ k` by R40 (with hk); hsub'; hp, hD; and the run, which
     ih wants as `Run k D (φ ++ [x] ++ τ) r` while hrun reads `Run k D (φ ++ x :: τ) r`: they
     differ only in how the appends are grouped (R39):
       checkpoint   hih : (x :: A.erase x).length + lruMisses k (x :: A.erase x ++ R') τ ≤ k * r + k
     split on x ∈ A (R4):
       x ∈ A: the `if` is 0 (R50), and hih's length is A.length (R51, R47)             R8
       x ∉ A: the erase disappears in hih and in the goal (R51, R6)                   R45, R8
-/
-- MILESTONE (optional: change or delete)
theorem lru_phase_bound {α : Type} [DecidableEq α] {k : ℕ} {A R φ : List α} {p : α}
    {D : Finset α} {r : ℕ} (τ : List α) (hA : A.Nodup) (hlen : A.length ≤ k)
    (hsub : ∀ y ∈ A, y = p ∨ y ∈ φ) (hp : p ∈ D) (hD : D.card ≤ k)
    (hrun : Run k D (φ ++ τ) r) : A.length + lruMisses k (A ++ R) τ ≤ k * r + k := by
  -- WHY: at a phase boundary the IH is used at a new phase (other A, R, φ, p, D, r).
  induction τ generalizing A R φ p D r with
  | nil =>
    rw [lruMisses]
    omega
  | cons x τ ih =>
    rw [lruMisses]
    by_cases hb : x ∉ A ∧ k ≤ A.length
    · -- A phase boundary: x is a new page and the phase already has k pages.
      obtain ⟨hxA, hk⟩ := hb
      obtain ⟨D', r₁, r₂, h1, h2, hr, hxD, hD'⟩ := run_split φ x τ hrun hD
      -- WHY: the window φ ++ [x] requests x and all of A, so k pages other than p.
      have hw : k ≤ ((φ ++ [x]).toFinset.erase p).card := by
        have e1 : (x :: A).toFinset.card = k + 1 := by
          rw [List.toFinset_card_of_nodup (List.nodup_cons.mpr ⟨hxA, hA⟩), List.length_cons]
          omega
        have e2 : (x :: A).toFinset ⊆ insert p (φ ++ [x]).toFinset := by
          intro y hy
          simp only [List.mem_toFinset, List.mem_cons] at hy
          rcases hy with rfl | hy
          · simp
          · rcases hsub y hy with rfl | hy'
            · simp
            · simp [hy']
        have e3 := Finset.card_le_card e2
        have e4 := Finset.card_erase_add_one (Finset.mem_insert_self p (φ ++ [x]).toFinset)
        rw [Finset.erase_insert_eq_erase] at e4
        omega
      have hr₁ := full_window_forces_miss h1 hp hD hw
      have hpos : 0 < k := by
        have hDpos := Finset.card_pos.mpr ⟨p, hp⟩
        omega
      obtain ⟨R', hR'⟩ := lruStep_prefix [] (A ++ R) x (by simp; omega)
      rw [List.nil_append] at hR'
      rw [hR']
      have hih := ih (A := [x]) (R := R') (φ := []) (p := x) (List.nodup_singleton x)
        (by simp; omega) (by simp) hxD hD' (by simpa using h2)
      simp only [List.erase_nil, List.length_singleton, List.singleton_append] at hih ⊢
      -- WHY: `omega` sees `k * r` and `k * r₂` as unrelated atoms; relate them by hand.
      have hm : k * (r₂ + 1) ≤ k * r := Nat.mul_le_mul_left k (by omega)
      rw [Nat.mul_add, Nat.mul_one] at hm
      split_ifs <;> omega
    · -- Inside the phase: x is one of its pages, or there is room for one more.
      have hk : (A.erase x).length < k := by
        by_cases hxA : x ∈ A
        · rw [List.length_erase_of_mem hxA]
          have := List.length_pos_of_mem hxA
          omega
        · rw [List.erase_of_not_mem hxA]
          by_contra hc
          exact hb ⟨hxA, by omega⟩
      obtain ⟨R', hR'⟩ := lruStep_prefix A R x hk
      rw [hR']
      have hsub' : ∀ y ∈ x :: A.erase x, y = p ∨ y ∈ φ ++ [x] := by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · simp
        · rcases hsub y (List.mem_of_mem_erase hy) with h | h
          · exact Or.inl h
          · simp [h]
      -- WHY: ih wants the run over `φ ++ [x] ++ τ`; `simpa` regroups `φ ++ x :: τ` into it.
      have hih := ih (A := x :: A.erase x) (R := R') (φ := φ ++ [x]) (p := p)
        (List.nodup_cons.mpr ⟨hA.not_mem_erase, hA.erase x⟩) (by simp; omega) hsub' hp hD
        (by simpa using hrun)
      by_cases hxA : x ∈ A
      · rw [if_pos (List.mem_append_left R hxA)]
        rw [List.length_cons, List.length_erase_of_mem hxA] at hih
        have := List.length_pos_of_mem hxA
        omega
      · rw [List.length_cons, List.erase_of_not_mem hxA] at hih
        rw [List.erase_of_not_mem hxA]
        split_ifs <;> omega

/- SKELETON · lru_is_k_competitive
  Prove milestone 5 first.
  1. On paper: the first request p misses for LRU and for every run (the cache is empty), so the
     run is `load` with c = r + 1, and LRU's list becomes [p]. The rest is one phase started at p:
     milestone 5 with A = [p] gives 1 + (rest) ≤ k * r + k = k * (r + 1).
  2. Split σ on the goal list:                                                                R52
       nil: unfold, then close:                                                           R2, R8
  3. cons p τ:
       checkpoint   h : Run k ∅ (p :: τ) c
     split h by its first move (R13); hit and evict need a page in the empty cache
     (`hx : p ∈ ∅`, `hv : v✝ ∈ ∅`):                                                         R53
  4. load: rewrite the empty card in hroom:                                                    R54
       checkpoint   hroom : 0 < k
  5. Milestone 5 at the phase that starts at p: A = [p], R = [], φ = [], OPT's run `rest`
     (R38). Its premises, in order: R41; `[p].length ≤ k` by R40 with hroom; `∀ y ∈ [p], …` by
     simp; R18; `(insert p ∅).card ≤ k` by R40; and `rest` as a run over `[] ++ τ` (R39).
     Trap: name `k` too. It occurs only in the conclusion, so without it the length premise
     carries a `?k` and R40's omega fails:
       checkpoint   h : [p].length + lruMisses k ([p] ++ []) τ ≤ k * c✝ + k
  6. Serve p in the goal: a miss, and the list becomes [p] (R2, R50, R1, R11, the last with
     `(by simp; omega)`); tidy h with `List.length_singleton` and `List.append_nil` (R42, its
     second example):
       checkpoint   h : 1 + lruMisses k [p] τ ≤ k * c✝ + k
       checkpoint   ⊢ 1 + lruMisses k [p] τ ≤ k * (c✝ + 1)
  7. Multiply out the goal, then close:                                                  R44, R8
-/
-- BEGIN SPEC
theorem lru_is_k_competitive {α : Type} [DecidableEq α] {k c : ℕ} {σ : List α}
    (h : Run k ∅ σ c) : lruMisses k [] σ ≤ k * c :=
-- END SPEC
  by
    cases σ with
    | nil => rw [lruMisses]; omega
    | cons p τ =>
      cases h with
      | hit hx rest => simp at hx
      | evict hx hv => simp at hv
      | load hx hroom rest =>
        rw [Finset.card_empty] at hroom
        -- WHY: name `k`: it appears only in the conclusion, so `omega` would meet a `?k`.
        have h := lru_phase_bound (k := k) τ (A := [p]) (R := []) (φ := []) (p := p)
          (List.nodup_singleton p) (by simp; omega) (by simp) (Finset.mem_insert_self p ∅)
          (by simp; omega) (by simpa using rest)
        rw [lruMisses, if_neg List.not_mem_nil, lruStep, List.erase_nil,
          List.take_of_length_le (by simp; omega)]
        simp only [List.length_singleton, List.append_nil] at h
        rw [Nat.mul_add, Nat.mul_one]
        omega

end H188

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Count in phases. A phase starts at a page p that OPT holds, and ends just before the request
    that would make k + 1 distinct pages (p included). LRU misses at most k times per phase (each
    new page once, since the phase's pages are the most recent ones and fit), and OPT misses at
    least once in each window "phase ++ next request" (M315). Prove it as one induction on the
    remaining requests that carries the phase so far: milestone 5.
H2. Milestone 5 keeps LRU's list as A ++ R with A the phase's pages (Nodup, most recent first):
    milestone 1 says one step keeps x :: A.erase x in front. At a boundary (x ∉ A, A.length = k),
    milestone 2 cuts OPT's run after φ ++ [x], and milestone 4 makes it pay 1 there; the new phase
    starts with A = [x]. The bound `A.length + lruMisses k (A ++ R) τ ≤ k * r + k` absorbs the
    phase's past misses into A.length.
H3. Milestone 5, cons case: `rw [lruMisses]; by_cases hb : x ∉ A ∧ k ≤ A.length`.
      Boundary: `obtain ⟨D', r₁, r₂, h1, h2, hr, hxD, hD'⟩ := run_split φ x τ hrun hD`,
      `obtain ⟨R', hR'⟩ := lruStep_prefix [] (A ++ R) x (by simp; omega)`,
      `have hih := ih (A := [x]) (R := R') (φ := []) (p := x) …`,
      `have hm : k * (r₂ + 1) ≤ k * r := Nat.mul_le_mul_left k (by omega)`, `split_ifs <;> omega`.
      Inside: `obtain ⟨R', hR'⟩ := lruStep_prefix A R x hk`,
      `have hih := ih (A := x :: A.erase x) (R := R') (φ := φ ++ [x]) (p := p)
        (List.nodup_cons.mpr ⟨hA.not_mem_erase, hA.erase x⟩) …`.
    Main: `cases σ`, `cases h`, and in `load`
      `lru_phase_bound (k := k) τ (A := [p]) (R := []) (φ := []) (p := p) …`.
-/
