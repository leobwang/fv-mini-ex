/- H187 | Belady's farthest-in-future is optimal | 1.5-2 h | rule induction, cases inversion, induction generalizing, coupling, exchange argument, rcases rfl, Finset insert/erase, grind, List.idxOf, Finset.exists_max_image, paging, mathlib
GOAL
  Demand paging as in E167: `Run k C σ c` says the requests `σ` (a `List`, served head first) can be
  served from the cache contents `C` (a `Finset` of pages, room for `k`) with `c` misses, by the moves
  `nil`, `hit`, `load` (miss with room) and `evict` (miss with a full cache, any victim `v ∈ C`). That
  demand paging loses nothing against prefetching is assumed, not proved. `nextUse σ p` is the
  position of the first `p` in `σ` (`σ.length` if `p` never comes). `FFRun` is `Run` with Belady's
  farthest-in-future victim: `nextUse σ u ≤ nextUse σ v` for every `u ∈ C`, where `σ` is the requests
  after the current one. Start from a full cache, `C.card = k` (so `load` never fires), and prove:
  (1) FF misses no more than any run, offline ones included: `FFRun k C σ c → Run k C σ c' → c ≤ c'`;
  (2) for `0 < k` an FF run exists, so (1) is not vacuous.

GUIDE
  Entries R1–R20: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace H187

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

-- Next use of page p in the requests still to come: its first position in σ (σ.length if never).
def nextUse {α : Type} [DecidableEq α] (σ : List α) (p : α) : ℕ := σ.idxOf p

-- Belady's farthest-in-future paging: a Run whose victim's next use, after the current request, is latest.
inductive FFRun {α : Type} [DecidableEq α] (k : ℕ) : Finset α → List α → ℕ → Prop where
  | nil (C : Finset α) : FFRun k C [] 0
  | hit {C : Finset α} {x : α} {σ : List α} {c : ℕ}
      (hx : x ∈ C) (rest : FFRun k C σ c) : FFRun k C (x :: σ) c
  | load {C : Finset α} {x : α} {σ : List α} {c : ℕ}
      (hx : x ∉ C) (hroom : C.card < k) (rest : FFRun k (insert x C) σ c) :
      FFRun k C (x :: σ) (c + 1)
  | evict {C : Finset α} {x v : α} {σ : List α} {c : ℕ}
      (hx : x ∉ C) (hv : v ∈ C) (hfull : C.card = k)
      (hfar : ∀ u ∈ C, nextUse σ u ≤ nextUse σ v)
      (rest : FFRun k (insert x (C.erase v)) σ c) : FFRun k C (x :: σ) (c + 1)
-- END SPEC

-- MILESTONE (optional: change or delete)
/- SKELETON · card_insert_erase
  1. On paper: `C.erase v` has one page fewer than `C` (as `v ∈ C`), and `x` is new to it (as
     `x ∉ C`), so inserting `x` brings the count back: a full cache stays full after `evict`.
  2. Count the insert; its side fact `x ∉ C.erase v` is closed on the spot by `(by grind)`:  R1, R2
       checkpoint   ⊢ (C.erase v).card + 1 = C.card
  3. R3 on `hv` turns the goal into `C.card = C.card`, which `rw` closes:                   R3
-/
theorem card_insert_erase {α : Type} [DecidableEq α] {C : Finset α} {x v : α}
    (hx : x ∉ C) (hv : v ∈ C) : (insert x (C.erase v)).card = C.card := by
  -- WHY: `x ∉ C.erase v` is the side fact of R1; `grind` derives it from `hx`.
  rw [Finset.card_insert_of_notMem (by grind), Finset.card_erase_add_one hv]

-- MILESTONE (optional: change or delete)
/- SKELETON · nextUse_cons
  1. On paper: the search for `p` in `y :: σ` looks at `y` first: position 0 if `y = p`, else one
     more than the position of `p` in `σ`.
  2. Unfold `nextUse` on the goal:                                                          R4
       checkpoint   ⊢ List.idxOf p (y :: σ) = if y = p then 0 else List.idxOf p σ + 1
  3. Split on `y = p`:                                                                      R5
  4. Case `h : y = p`: `subst h` (now `p` is `y`), then `simp`:                             R6, R7
  5. Case `h : ¬y = p`: `simp [h]`:                                                         R7
-/
theorem nextUse_cons {α : Type} [DecidableEq α] (σ : List α) (y p : α) :
    nextUse (y :: σ) p = if y = p then 0 else nextUse σ p + 1 := by
  unfold nextUse
  by_cases h : y = p
  · subst h
    simp
  · simp [h]

-- MILESTONE (optional: change or delete)
/- SKELETON · swap_costs_one
  1. On paper (the coupling). A run R serves `σ` from `insert b X`; build a run from `insert a X`
     (`a, b ∉ X`) that copies R and pays at most one extra miss. Cases of R at the request `x`:
       R does                 we do                               afterwards
       hit, x = b             miss, evict a: our cache is R's     equal caches: copy R, +1 miss
       hit, x ∈ X             hit                                 same a, b, X (IH)
       evict b, x = a         hit: our cache is R's               equal caches, we saved 1
       evict b, x ≠ a         miss, evict a: our cache is R's     equal caches
       evict v ∈ X, x = a     hit                                 a' = v, b, X' = insert a (X.erase v)
                                                                  (IH; R paid 1 here, so the +1 is free)
       evict v ∈ X, x ≠ a     miss, evict v                       same a, b, X' = insert x (X.erase v)
       load                   impossible: R's cache is full (hk)
  2. Induction on the list, generalizing X a b c (the pair changes at each step):           R8
       | nil => …   | cons x σ ih => …
     nil: R9 on `h` (only `nil` fits), then R14 with the witness 0. The bound is
       `0 ≤ 0 + 1`, not `n ≤ n`, so it is `by omega` (`le_rfl` fails here):                 R9, R14
  3. cons: R5 on `a = b`; if so, R6 (`subst hab` keeps the left name: `b` becomes `a`), and
     `h` itself is the run (witness `c`, bound by omega):                                   R5, R6, R14
  4. Our cache is full too:  hka : (insert a X).card = k   R1 on `ha` in the goal, R1 on `hb` at `hk`
  5. Cases on R's first move, naming the victim and the count of `evict`:                   R9
       | hit hx rest => …   | load hx hroom rest => …   | @evict _ _ v _ c hx hv hfull rest => …
  6. hit: R10 on `hx`.
     `x = b`: after `rfl`, `b` is gone and `x` takes its place:
       checkpoint   rest : Run k (insert x X) σ c
       R14: witness `c + 1`, and a miss on `x` that evicts `a` (name the victim; our cache is
       full by `hka`), with R's rest left open. R11 on `ha` in that open goal gives `rest`'s
       type:                                                                                R14, R2, R11
     `x ∈ X`: R13 on the IH (same `X a b c`, with `rest`); our run hits `x`, then follows
       the IH's run:                                                                        R13, R14
  7. load: `hroom` and `hk` contradict:                                                     R15
  8. evict:
       checkpoint   rest : Run k (insert x ((insert b X).erase v)) σ c
       checkpoint   ⊢ ∃ c' ≤ c + 1 + 1, Run k (insert a X) (x :: σ) c'
     R's next cache is full:  hk' : (insert x ((insert b X).erase v)).card = k
       from milestone 1 and `hk`. Then R10 on `hv`.
     `v = b` (after `rfl`, `b` is gone and `v` takes its place): R11 on `hb` at `rest`:     R11
       checkpoint   rest : Run k (insert x X) σ c
       R5 on `x = a`. If so: R6 (`subst hxa` keeps `x`: `a` becomes `x`, so `ha : x ∉ X`); our
       run hits `x` and follows `rest` (witness `c`, bound by omega).
       If not: the miss that evicts `a`, as in step 6; the bound now needs `by omega`.
     `v ∈ X`: R12 on `rest` and `hk'` with the equation
         insert x ((insert b X).erase v) = insert b (insert x (X.erase v))
       checkpoint   rest : Run k (insert b (insert x (X.erase v))) σ c
       R5 on `x = a`.
       x = a: R6 (`a` becomes `x`), then R13 on the IH with the pair `(v, b)` and
         `X' = insert x (X.erase v)`;
         R12 on its run with  insert v (insert x (X.erase v)) = insert x X;  then hit, as in 6.
       x ≠ a: R13 on the IH with the pair `(a, b)` and the same `X'`; R14 with a miss that
         evicts `v`; R12 on the open goal with
           insert x ((insert a X).erase v) = insert a (insert x (X.erase v)).
-/
theorem swap_costs_one {α : Type} [DecidableEq α] {k : ℕ} (σ : List α) (X : Finset α) (a b : α)
    (c : ℕ) (ha : a ∉ X) (hb : b ∉ X) (hk : (insert b X).card = k)
    (h : Run k (insert b X) σ c) : ∃ c', c' ≤ c + 1 ∧ Run k (insert a X) σ c' := by
  -- WHY: the pair (a, b, X) changes from one request to the next, so the IH must be free in it.
  induction σ generalizing X a b c with
  | nil =>
    cases h
    exact ⟨0, by omega, Run.nil _⟩
  | cons x σ ih =>
    by_cases hab : a = b
    · subst hab
      exact ⟨c, by omega, h⟩
    have hka : (insert a X).card = k := by
      rw [Finset.card_insert_of_notMem ha]
      rw [Finset.card_insert_of_notMem hb] at hk
      exact hk
    cases h with
    | hit hx rest =>
      rcases Finset.mem_insert.1 hx with rfl | hxX
      · -- WHY: R hits `b`; we miss it and evict `a`, after which both caches are `insert x X`.
        refine ⟨c + 1, le_rfl, Run.evict (v := a) (by grind) (by grind) hka ?_⟩
        rw [Finset.erase_insert ha]
        exact rest
      · obtain ⟨c', hle, r⟩ := ih X a b c ha hb hk rest
        exact ⟨c', hle, Run.hit (by grind) r⟩
    | load hx hroom rest => omega
    | @evict _ _ v _ c hx hv hfull rest =>
      have hk' : (insert x ((insert b X).erase v)).card = k := by
        rw [card_insert_erase hx hv, hk]
      rcases Finset.mem_insert.1 hv with rfl | hvX
      · rw [Finset.erase_insert hb] at rest
        by_cases hxa : x = a
        · subst hxa
          exact ⟨c, by omega, Run.hit (by grind) rest⟩
        · refine ⟨c + 1, by omega, Run.evict (v := a) (by grind) (by grind) hka ?_⟩
          rw [Finset.erase_insert ha]
          exact rest
      · -- WHY: R's new cache must be written `insert b X'` before the IH can take it.
        rw [show insert x ((insert b X).erase v) = insert b (insert x (X.erase v)) by grind]
          at rest hk'
        by_cases hxa : x = a
        · subst hxa
          obtain ⟨c', hle, r⟩ := ih (insert x (X.erase v)) v b c (by grind) (by grind) hk' rest
          rw [show insert v (insert x (X.erase v)) = insert x X by grind] at r
          exact ⟨c', by omega, Run.hit (by grind) r⟩
        · obtain ⟨c', hle, r⟩ := ih (insert x (X.erase v)) a b c (by grind) (by grind) hk' rest
          refine ⟨c' + 1, by omega, Run.evict (v := v) (by grind) (by grind) hka ?_⟩
          rw [show insert x ((insert a X).erase v) = insert a (insert x (X.erase v)) by grind]
          exact r

-- MILESTONE (optional: change or delete)
/- SKELETON · exchange_no_worse
  1. On paper: as swap_costs_one, but `a` is needed no later than `b` (`hsoon`), and the bound is
     `c' ≤ c`. Two rows of its table change, and the IH needs one more fact:
       hit, x = b             impossible: `b` comes now, so `a` would have to be `b`
       evict v ∈ X, x = a     R paid 1 at this request: use swap_costs_one (milestone 3), not ih
     The rows that call the IH (hit with x ∈ X; evict v ∈ X with x ≠ a) have x ≠ a and x ≠ b,
     so the next uses after `x` keep their order: that is `hsoon` for the tail.
  2. Copy swap_costs_one's proof (steps 2–8), and change these places:
     nil: the bound is now `0 ≤ 0`; `le_rfl` and `by omega` both close it.
     hit, `x = b`: `hsoon` is false; R16 on it with milestone 2 and `Ne.symm hab`:          R16
       checkpoint   hsoon : nextUse (x :: σ) a ≤ nextUse (x :: σ) x
     hit, `x ∈ X`: `have hxa : x ≠ a` and `have hxb : x ≠ b`, both `by grind`; then R16 on  R2, R16
       `hsoon` with milestone 2, `hxa` and `hxb`:
       checkpoint   hsoon : nextUse σ a ≤ nextUse σ b
       and pass `hsoon` to the IH before `rest`.
     evict, `v ∈ X`, `x = a`: R13 on milestone 3 (not the IH), with the pair `(v, b)` and
       `X' = insert x (X.erase v)`; its `+ 1` is R's miss here, so the bound is `c' ≤ c + 1`:
                                                                                            R13
     evict, `v ∈ X`, `x ≠ a`: `hxb` and R16 on `hsoon` as in the hit case, then the IH.
-/
theorem exchange_no_worse {α : Type} [DecidableEq α] {k : ℕ} (σ : List α) (X : Finset α)
    (a b : α) (c : ℕ) (ha : a ∉ X) (hb : b ∉ X) (hk : (insert b X).card = k)
    (hsoon : nextUse σ a ≤ nextUse σ b)
    (h : Run k (insert b X) σ c) : ∃ c', c' ≤ c ∧ Run k (insert a X) σ c' := by
  induction σ generalizing X a b c with
  | nil =>
    cases h
    exact ⟨0, le_rfl, Run.nil _⟩
  | cons x σ ih =>
    by_cases hab : a = b
    · subst hab
      exact ⟨c, le_rfl, h⟩
    have hka : (insert a X).card = k := by
      rw [Finset.card_insert_of_notMem ha]
      rw [Finset.card_insert_of_notMem hb] at hk
      exact hk
    cases h with
    | hit hx rest =>
      rcases Finset.mem_insert.1 hx with rfl | hxX
      · -- WHY: `x = b` is requested now, so `nextUse` of `b` is 0 and `a` could only be `b`.
        simp [nextUse_cons, Ne.symm hab] at hsoon
      · have hxa : x ≠ a := by grind
        have hxb : x ≠ b := by grind
        simp [nextUse_cons, hxa, hxb] at hsoon
        obtain ⟨c', hle, r⟩ := ih X a b c ha hb hk hsoon rest
        exact ⟨c', hle, Run.hit (by grind) r⟩
    | load hx hroom rest => omega
    | @evict _ _ v _ c hx hv hfull rest =>
      have hk' : (insert x ((insert b X).erase v)).card = k := by
        rw [card_insert_erase hx hv, hk]
      rcases Finset.mem_insert.1 hv with rfl | hvX
      · rw [Finset.erase_insert hb] at rest
        by_cases hxa : x = a
        · subst hxa
          exact ⟨c, by omega, Run.hit (by grind) rest⟩
        · refine ⟨c + 1, le_rfl, Run.evict (v := a) (by grind) (by grind) hka ?_⟩
          rw [Finset.erase_insert ha]
          exact rest
      · rw [show insert x ((insert b X).erase v) = insert b (insert x (X.erase v)) by grind]
          at rest hk'
        by_cases hxa : x = a
        · subst hxa
          -- WHY: no order between `v` and `b` is known, but R just paid a miss: the swap's +1 fits.
          obtain ⟨c', hle, r⟩ :=
            swap_costs_one σ (insert x (X.erase v)) v b c (by grind) (by grind) hk' rest
          rw [show insert v (insert x (X.erase v)) = insert x X by grind] at r
          exact ⟨c', hle, Run.hit (by grind) r⟩
        · have hxb : x ≠ b := by grind
          simp [nextUse_cons, hxa, hxb] at hsoon
          obtain ⟨c', hle, r⟩ :=
            ih (insert x (X.erase v)) a b c (by grind) (by grind) hk' hsoon rest
          refine ⟨c' + 1, by omega, Run.evict (v := v) (by grind) (by grind) hka ?_⟩
          rw [show insert x ((insert a X).erase v) = insert a (insert x (X.erase v)) by grind]
          exact r

/- SKELETON · belady_is_optimal
  Prove the four milestones first; this proof uses 1 and 4.
  1. On paper: walk the FF run and the other run R side by side. Both see the same cache `C` and
     the same request `x`, so they both hit or both miss:
       FF \ R      hit         load                         evict v
       hit         IH          impossible (x ∈ C)           impossible (x ∈ C)
       load        impossible: C is full (hC)
       evict w     impossible  impossible (C is full)       v = w: IH;   v ≠ w: exchange, then IH
     For `v ≠ w`, with  Y = insert x ((C.erase w).erase v):  R's cache is `insert w Y`, FF's is
     `insert v Y`, and FF's choice (`hfar v hv`) says `v` is needed no later than `w`. The exchange
     lemma turns R's rest into a run from FF's cache that costs no more; then the IH applies.
  2. Rule induction on `hff`, freeing the other run's count:                                R17
       | nil C => …   | @hit C x σ c hx rest ih => …   | load hx hroom rest ih => …
       | @evict C x w σ c hx hw hfull hfar rest ih => …
     checkpoint (hit)   ih : ∀ {c' : ℕ}, C.card = k → Run k C σ c' → c ≤ c'
  3. nil: R9 on `h`, then `exact le_rfl`.
  4. hit: R9 on `h`. R's `hit`: the IH on R's rest. R's `load`/`evict` carry `x ∉ C`
     against `hx`:                                                                          R9, R18
  5. load: `hroom` and `hC` contradict:                                                     R15
  6. evict: FF's next cache is full:  hk' : (insert x (C.erase w)).card = k  (milestone 1, hC).
     R9 on `h`: `hit` contradicts `hx` (R18), `load` contradicts `hC` (R15), and
       | @evict _ _ v _ c' _ hv _ r => …
     checkpoint   r : Run k (insert x (C.erase v)) σ c'
     checkpoint   ⊢ c + 1 ≤ c' + 1
     R5 on `v = w`; if so R6 (`subst hvw` keeps `v`: `w` becomes `v`, so `hk'`, `rest` and
     `ih` now say `v`), the IH on `r` (with `hk'`), then `omega`.
     If not: R's next cache is full too,  hkv : (insert x (C.erase v)).card = k;
       R12 on `r` and `hkv` with  insert x (C.erase v) = insert w (insert x ((C.erase w).erase v))
       checkpoint   r : Run k (insert w (insert x ((C.erase w).erase v))) σ c'
       R13 on milestone 4 with `X := Y`, the pair `a := v`, `b := w`, FF's order fact
       `hfar v hv`, and `r`; call its run `r'`.
       R12 on `r'` with  insert v (insert x ((C.erase w).erase v)) = insert x (C.erase w)
       Then the IH on `r'` (with `hk'`), and `omega`.
-/
-- BEGIN SPEC
theorem belady_is_optimal {α : Type} [DecidableEq α] {k : ℕ} {C : Finset α} {σ : List α}
    {c c' : ℕ} (hC : C.card = k) (hff : FFRun k C σ c) (h : Run k C σ c') : c ≤ c' :=
-- END SPEC
  by
    -- WHY: without `generalizing c'`, the IH would speak about the old count `c'` only.
    induction hff generalizing c' with
    | nil C =>
      cases h
      exact le_rfl
    | @hit C x σ c hx rest ih =>
      cases h with
      | hit _ r => exact ih hC r
      | load hx' => exact absurd hx hx'
      | evict hx' => exact absurd hx hx'
    | load hx hroom rest ih => omega
    | @evict C x w σ c hx hw hfull hfar rest ih =>
      have hk' : (insert x (C.erase w)).card = k := by rw [card_insert_erase hx hw, hC]
      cases h with
      | hit hx' => exact absurd hx' hx
      | load _ hroom => omega
      | @evict _ _ v _ c' _ hv _ r =>
        by_cases hvw : v = w
        · subst hvw
          have := ih hk' r
          omega
        · have hkv : (insert x (C.erase v)).card = k := by rw [card_insert_erase hx hv, hC]
          rw [show insert x (C.erase v) = insert w (insert x ((C.erase w).erase v)) by grind]
            at r hkv
          obtain ⟨c'', hle, r'⟩ := exchange_no_worse σ (insert x ((C.erase w).erase v)) v w c'
            (by grind) (by grind) hkv (hfar v hv) r
          rw [show insert v (insert x ((C.erase w).erase v)) = insert x (C.erase w) by grind] at r'
          have := ih hk' r'
          omega

/- SKELETON · belady_run_exists
  1. On paper: serve the requests one by one. A hit is free; on a miss the full cache is not
     empty (`0 < k`), so some page `w` of `C` has the largest next use; evict it. The cache stays
     full (milestone 1), so the same argument works at the next request.
  2. Induction on the list, generalizing `C`:                                               R8
       | nil => …   | cons x σ ih => …
     nil: the witness 0 and the `nil` run.
  3. R5 on `x ∈ C`.
     hit: R13 on the IH at the same `C`, then FF hits `x`:                                  R13, R14
     miss: R20 on `C` and the function `nextUse σ`; its nonempty fact is R19, whose
       `0 < C.card` comes from `hC` and `hk` by `omega`:                                    R19, R20
       checkpoint   hmax : ∀ x' ∈ C, nextUse σ x' ≤ nextUse σ w
     R13 on the IH at FF's next cache `insert x (C.erase w)` (its card from milestone 1 and
     `hC`), then FF evicts `w`, with `hmax` as the farthest-in-future fact:                 R13, R14
-/
-- BEGIN SPEC
theorem belady_run_exists {α : Type} [DecidableEq α] {k : ℕ} (C : Finset α) (σ : List α)
    (hk : 0 < k) (hC : C.card = k) : ∃ c, FFRun k C σ c :=
-- END SPEC
  by
    induction σ generalizing C with
    | nil => exact ⟨0, FFRun.nil C⟩
    | cons x σ ih =>
      by_cases hx : x ∈ C
      · obtain ⟨c, hc⟩ := ih C hC
        exact ⟨c, FFRun.hit hx hc⟩
      · -- WHY: `0 < k = C.card` makes `C` nonempty, so a farthest page exists.
        obtain ⟨w, hw, hmax⟩ :=
          Finset.exists_max_image C (nextUse σ) (Finset.card_pos.1 (by omega))
        obtain ⟨c, hc⟩ := ih (insert x (C.erase w)) (by rw [card_insert_erase hx hw, hC])
        exact ⟨c + 1, FFRun.evict hx hw hC hmax hc⟩

end H187

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Induct on the FF run, generalizing the other run's count. At a miss where FF evicts `w` and the
    other run `v ≠ w`, the two caches differ in one page: the other run holds `w`, FF holds `v`,
    and FF's choice says `v` is needed no later than `w`. Milestone 4 (exchange) says holding the
    sooner page never costs more. It needs milestone 3 (swap): holding any other page costs at most
    one extra miss, because the first time the pages matter the caches can be made equal.
H2. Milestones 3 and 4: `induction σ generalizing X a b c`, then `cases h with` on the other run,
    and `rcases Finset.mem_insert.1 hx with rfl | hxX` (also on `hv`). Copy the other run's move
    inside `X`; where it touches `b`, evict `a` and the caches become equal; where `x = a`, hit and
    continue with the pair `(v, b)`. Bring each cache into the shape `insert b X'` with
    `rw [show … = … by grind] at rest hk'`. In milestone 4, `simp [nextUse_cons, …] at hsoon`.
H3. Main proof, `evict`/`evict`, `v ≠ w`: rewrite `r` and `hkv` with
    `show insert x (C.erase v) = insert w (insert x ((C.erase w).erase v)) by grind`, apply
    `exchange_no_worse` to the pair `v w`, `hkv`, `hfar v hv` and `r` (the two `∉` facts by
    `grind`), rewrite its run with `insert v (insert x ((C.erase w).erase v)) = insert x (C.erase w)`,
    and finish with the IH and `omega`. Existence: `Finset.exists_max_image C (nextUse σ) _` with
    `Finset.card_pos.1`, then `FFRun.evict hx hw hC hmax _`.
-/
