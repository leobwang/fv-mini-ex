/- H189 | No deterministic paging policy beats ratio k (k = 2) | 60-90 min | paging, online vs offline, competitive analysis, adversary argument, structure, recursion on fuel, structural recursion, induction on a ∀ goal, rcases, by_cases, obtain, if_neg, List.IsChain, Finset.card, decide, omega, mathlib
GOAL
  Demand paging as in E167: `Run k C σ c` says the requests `σ` (a `List`, served head first) can be
  served from the cache contents `C` (a `Finset` of pages, room for `k`) with `c` misses, using only
  the moves `nil`, `hit`, `load` (miss with room) and `evict` (miss with a full cache, one victim).
  A `Run` may choose its victims knowing all of `σ`: it is an offline algorithm. That demand paging
  loses nothing against prefetching is assumed, not proved. A deterministic online policy
  `P : Policy α` chooses the victim `P.victim h C x` from the history `h` (the requests served so far,
  most recent first), the cache `C` and the current request `x` only, and `P.victim h C x ∈ C`
  whenever `C` is nonempty. `onlineMisses k P h C σ` is the number of misses `P` has on `σ`.
  Prove, for the pages `Fin 3 = {0, 1, 2}`, a 2-page cache and the start cache `{0, 1}`: for every
  policy `P` and every `n` there is a request list `σ` of length `n` on which `P` misses all `n`
  requests, while some offline run misses `c` times with `2 * c ≤ n + 1`. So no deterministic policy
  has competitive ratio below 2 = k: ratio `α` means that, for a constant `b`, on every `σ` the online
  misses are at most `α * OPT + b`, where `OPT` is the fewest misses of any `Run` on `σ`; here
  `n ≤ α * (n + 1) / 2 + b` for every `n`, which forces `α ≥ 2`. (General k, on k + 1 pages, is not
  part of this problem.)

GUIDE
  Entries R1–R21: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace H189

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

-- A deterministic online policy: the victim depends on the history (most recent first), the cache
-- and the current request only, and lies in the cache whenever the cache is nonempty.
structure Policy (α : Type) where
  victim : List α → Finset α → α → α
  victim_mem : ∀ (h : List α) (C : Finset α) (x : α), C.Nonempty → victim h C x ∈ C

-- Misses of the online policy `P` with a k-page cache on the requests, from history `h` and cache `C`:
-- a hit costs 0; a miss costs 1 and loads if there is room, else evicts `P.victim h C x`.
def onlineMisses {α : Type} [DecidableEq α] (k : ℕ) (P : Policy α) :
    List α → Finset α → List α → ℕ
  | _, _, [] => 0
  | h, C, x :: σ =>
    if x ∈ C then onlineMisses k P (x :: h) C σ
    else if C.card < k then 1 + onlineMisses k P (x :: h) (insert x C) σ
    else 1 + onlineMisses k P (x :: h) (insert x (C.erase (P.victim h C x))) σ
-- END SPEC

-- The page of `Fin 3` that is not in `C` (when `C` has two pages).
def outside (C : Finset (Fin 3)) : Fin 3 :=
  if 0 ∉ C then 0 else if 1 ∉ C then 1 else 2

-- WHY: one `decide` over all 8 subsets of `Fin 3`; every name is bound by `∀`, so nothing to revert.
theorem outside_spec : ∀ C : Finset (Fin 3), C.card = 2 →
    outside C ∉ C ∧ ∀ v ∈ C, (insert (outside C) (C.erase v)).card = 2 := by
  decide

/- SKELETON · adv   (milestone 1: the adversary; replace `sorry` by its definition)
  On paper: the adversary keeps its own copy of the online cache `C`. Each request is the one page
  of `Fin 3` that is NOT in `C`, so `P` misses; then the copy is updated exactly as `onlineMisses`
  does on that miss (a full cache: evict `P.victim h C x`, load `x`), and `x` joins the history.
  1. Write a helper `outside C : Fin 3` first, an `if` chain over 0, 1, 2 (`if 0 ∉ C then 0 else …`),
     and prove what the milestones need about it, by one `decide` over all `C`:              R2
       outside_spec : ∀ C : Finset (Fin 3), C.card = 2 →
                        outside C ∉ C ∧ ∀ v ∈ C, (insert (outside C) (C.erase v)).card = 2
  2. Define `adv` by recursion on the fuel `m` (the number of requests still to make):       R1
       0       → no requests
       m + 1   → the request `x := outside C`, followed by `adv` at the history `x :: h`, the
                 cache `insert x (C.erase (P.victim h C x))` and the fuel `m`
     Write the new cache with exactly the text `onlineMisses` uses, so the rewrites match.
-/
-- MILESTONE (optional: change or delete; adv_online and adv_chain use adv)
def adv (P : Policy (Fin 3)) : List (Fin 3) → Finset (Fin 3) → ℕ → List (Fin 3)
  | _, _, 0 => []
  | h, C, m + 1 =>
    outside C :: adv P (outside C :: h) (insert (outside C) (C.erase (P.victim h C (outside C)))) m

/- SKELETON · adv_online   (milestone 2: used by det_lower_bound_k2)
  On paper: one request `x = outside C` with `C.card = 2`: `x ∉ C` (a miss) and `¬ C.card < 2`, so
  `onlineMisses` takes its third branch, pays 1 and moves to the cache the adversary also moved to,
  which again has two pages.
  1. Induction on the fuel `m`; the goal still starts with `∀ h C`, so the IH holds
     at every history and cache:                                                               R3
     zero: intro, unfold `adv` and `onlineMisses` (R1), then `simp`.
  2. succ: intro h C hC, then three facts:
       the cache is nonempty (from hC):           hne : C.Nonempty                             R4
       the victim is cached (field of P):         hv : P.victim h C (outside C) ∈ C            R5
       the new cache has two pages:               hD := (outside_spec C hC).2 _ hv
     and the IH at the new history and cache, split into ih1 (length) and ih2 (misses):        R6
       obtain ⟨ih1, ih2⟩ := ih (outside C :: h) _ hD
     Write the history out: `hD` fixes only the cache, and `ih _ _ hD` cannot infer the first `_`.
  3. Unfold one step of `adv` on the goal, then the head of the list in `length` and one
     step of `onlineMisses`:                                                              R1, R7, R1
       checkpoint   ⊢ (adv P (outside C :: h) (insert (outside C) (C.erase (P.victim h C (outside C)))) m).length + 1 = m + 1 ∧
                        (if outside C ∈ C then … else if C.card < 2 then … else …) = m + 1
  4. Take the two `else` branches (the first with `(outside_spec C hC).1`, the second
     `by omega` from hC), then `rw [ih1, ih2]`:                                                 R8
       checkpoint   ⊢ m + 1 = m + 1 ∧ 1 + m = m + 1
  5. Both sides are linear arithmetic:                                                         R9
-/
-- MILESTONE (optional: change or delete)
theorem adv_online (P : Policy (Fin 3)) (m : ℕ) : ∀ (h : List (Fin 3)) (C : Finset (Fin 3)),
    C.card = 2 → (adv P h C m).length = m ∧ onlineMisses 2 P h C (adv P h C m) = m := by
  induction m with
  | zero =>
    intro h C _
    rw [adv, onlineMisses]
    simp
  | succ m ih =>
    intro h C hC
    have hne : C.Nonempty := Finset.card_pos.mp (by omega)
    have hv := P.victim_mem h C (outside C) hne
    have hD := (outside_spec C hC).2 _ hv
    obtain ⟨ih1, ih2⟩ := ih (outside C :: h) _ hD
    rw [adv, List.length_cons, onlineMisses]
    -- WHY: the adversary's page is a miss and the cache is full, so only the `evict` branch is left.
    rw [if_neg (outside_spec C hC).1, if_neg (by omega), ih1, ih2]
    omega

/- SKELETON · adv_chain   (milestone 3: used by det_lower_bound_k2)
  On paper: two requests in a row are `outside C` and `outside D`, where `D` is the cache right after
  the first one. `D` contains `outside C` (it was just loaded) and does not contain `outside D`
  (outside_spec at D), so the two pages differ.
  1. Induction on the fuel `m`, as in adv_online:                                              R3
     zero: unfold `adv`; the empty list is a chain:                                        R1, R10
  2. succ: intro h C hC; the facts hv and hD as in adv_online (R4, R5); then the IH at the new
     history and cache, with the history written out (R6):
       have ihD := ih (outside C :: h) _ hD
     (`have ihD := ih _ _ hD` fails: "don't know how to synthesize placeholder for argument `h`".)
  3. Split the fuel left over after the first request:                                         R11
     zero: unfold `adv` twice: a one-request list is a chain:                              R1, R10
  4. succ: unfold `adv` once in ihD and the goal, then once more in the goal (R1):
       checkpoint   ⊢ List.IsChain (fun x1 x2 => x1 ≠ x2)
                        (outside C :: outside (insert (outside C) (C.erase (P.victim h C (outside C)))) :: …)
  5. The chain is "first two differ" plus ihD:                                                 R12
       checkpoint   ⊢ outside C ≠ outside (insert (outside C) (C.erase (P.victim h C (outside C))))
  6. Assume they are equal (R13); `(outside_spec _ hD).1` says `outside D ∉ D`, so it
     reduces `False` to `outside D ∈ D` (R14); `rw [← heq]`, and `outside C` was just loaded:   R15
-/
-- MILESTONE (optional: change or delete)
theorem adv_chain (P : Policy (Fin 3)) (m : ℕ) : ∀ (h : List (Fin 3)) (C : Finset (Fin 3)),
    C.card = 2 → (adv P h C m).IsChain (· ≠ ·) := by
  induction m with
  | zero =>
    intro h C _
    rw [adv]
    exact List.IsChain.nil
  | succ m ih =>
    intro h C hC
    have hv := P.victim_mem h C (outside C) (Finset.card_pos.mp (by omega))
    have hD := (outside_spec C hC).2 _ hv
    have ihD := ih (outside C :: h) _ hD
    rcases m with _ | m
    · rw [adv, adv]
      exact List.IsChain.singleton _
    · -- WHY: `adv` must be unfolded twice in the goal to expose its first two requests.
      rw [adv] at ihD ⊢
      rw [adv]
      refine List.IsChain.cons_cons ?_ ihD
      intro heq
      apply (outside_spec _ hD).1
      rw [← heq]
      exact Finset.mem_insert_self _ _

/- SKELETON · keep_next   (milestone 4: used by offline_half)
  On paper: `C` has two of the three pages and misses `x`, so `C` is exactly the other two; `y ≠ x`
  is one of them. Evict the other one, `v`: the new cache `insert x (C.erase v)` still holds `y`
  and has two pages. This is the offline choice "keep the page requested next".
  1. Every name is bound by `∀`, and `Finset (Fin 3)` has 8 elements: one `decide`:             R2
-/
-- MILESTONE (optional: change or delete)
theorem keep_next : ∀ C : Finset (Fin 3), ∀ x y : Fin 3, C.card = 2 → x ∉ C → y ≠ x →
    ∃ v ∈ C, y ∈ insert x (C.erase v) ∧ (insert x (C.erase v)).card = 2 := by
  decide

/- SKELETON · offline_half   (milestone 5: used by det_lower_bound_k2)
  Prove milestone 4 first. On paper: walk σ two requests at a time.
    | first request x | move                       | then                         | misses |
    | x ∈ C           | hit                        | recurse on y :: τ, same C    | +0     |
    | x ∉ C           | evict v (keep_next), load x | y is now a hit; recurse on τ | +1     |
  A miss is always followed by a hit, so at most one miss per two requests: 2 * c ≤ length + 1.
  1. Prove it by pattern matching on σ: `[]`, `[x]`, `x :: y :: τ`; the recursive calls
     `offline_half (y :: τ) …` and `offline_half τ …` are the induction hypotheses:           R16
  2. `[]`: zero misses, `Run.nil`, and `by simp` for the bound.
  3. `[x]`: split on `x ∈ C` (R17). Hit: c = 0. Miss: a cached page `v` from hC (R4, R18),
     `Run.evict … (Run.nil _)`, c = 1.
  4. `x :: y :: τ`: turn the chain fact into "x ≠ y" and "the tail is a chain":               R19
       checkpoint   hσ : x ≠ y ∧ List.IsChain (fun x1 x2 => x1 ≠ x2) (y :: τ)
     then split on `x ∈ C`:                                                                    R17
  5. Hit: recurse on `y :: τ` with `C`, take its c, hr, hc (R6); give c and `Run.hit hx hr`,
     leaving the bound:
       checkpoint   ⊢ 2 * c ≤ (x :: y :: τ).length + 1
     unfold the lengths in hc and the goal (R7), then:                                          R9
  6. Miss: keep_next with `Ne.symm hσ.1` gives v, hv, hyD, hD (R20, R6); recurse on τ from the
     new cache, with the tail of the tail a chain (R21); give c + 1 and
     `Run.evict hx hv hC (Run.hit hyD hr)`:
       checkpoint   ⊢ 2 * (c + 1) ≤ (x :: y :: τ).length + 1
     then R7 and R9 as in step 5.
-/
-- MILESTONE (optional: change or delete)
theorem offline_half : ∀ (σ : List (Fin 3)) (C : Finset (Fin 3)), C.card = 2 →
    σ.IsChain (· ≠ ·) → ∃ c, Run 2 C σ c ∧ 2 * c ≤ σ.length + 1
  | [], C, _, _ => ⟨0, Run.nil C, by simp⟩
  | [x], C, hC, _ => by
    by_cases hx : x ∈ C
    · exact ⟨0, Run.hit hx (Run.nil C), by simp⟩
    · obtain ⟨v, hv⟩ : C.Nonempty := Finset.card_pos.mp (by omega)
      exact ⟨1, Run.evict hx hv hC (Run.nil _), by simp⟩
  | x :: y :: τ, C, hC, hσ => by
    rw [List.isChain_cons_cons] at hσ
    by_cases hx : x ∈ C
    · obtain ⟨c, hr, hc⟩ := offline_half (y :: τ) C hC hσ.2
      refine ⟨c, Run.hit hx hr, ?_⟩
      simp only [List.length_cons] at hc ⊢
      omega
    · -- WHY: on a miss, keep the page requested next (it is cached, since it differs from x).
      obtain ⟨v, hv, hyD, hD⟩ := keep_next C x y hC hx (Ne.symm hσ.1)
      obtain ⟨c, hr, hc⟩ := offline_half τ _ hD hσ.2.tail
      refine ⟨c + 1, Run.evict hx hv hC (Run.hit hyD hr), ?_⟩
      simp only [List.length_cons] at hc ⊢
      omega

/- SKELETON · det_lower_bound_k2
  Prove milestones 1–5 first. The witness σ is the adversary's list for P, from the empty history
  and the start cache {0, 1}, with fuel n.
  1. The start cache has two pages (a concrete Finset):                                        R2
       h01 : ({0, 1} : Finset (Fin 3)).card = 2
  2. Milestone 2 at n, [], {0, 1} and h01, split into hlen and hon:                            R6
  3. Give the witness and the first two facts:       refine ⟨adv P [] {0, 1} n, hlen, hon, ?_⟩
       checkpoint   ⊢ ∃ c, Run 2 {0, 1} (adv P [] {0, 1} n) c ∧ 2 * c ≤ n + 1
  4. Milestone 5 at that list and {0, 1}, with milestone 3 as its chain fact, gives c, hr, hc:  R6
     hc bounds 2 * c by `(adv P [] {0, 1} n).length + 1`:     rw [hlen] at hc
     then the three parts close the goal:                                    exact ⟨c, hr, hc⟩
-/
-- BEGIN SPEC
theorem det_lower_bound_k2 (P : Policy (Fin 3)) (n : ℕ) :
    ∃ σ : List (Fin 3), σ.length = n ∧ onlineMisses 2 P [] {0, 1} σ = n ∧
      ∃ c, Run 2 {0, 1} σ c ∧ 2 * c ≤ n + 1 :=
-- END SPEC
  by
    have h01 : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
    obtain ⟨hlen, hon⟩ := adv_online P n [] {0, 1} h01
    refine ⟨adv P [] {0, 1} n, hlen, hon, ?_⟩
    obtain ⟨c, hr, hc⟩ := offline_half _ _ h01 (adv_chain P n [] {0, 1} h01)
    rw [hlen] at hc
    exact ⟨c, hr, hc⟩

end H189

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The adversary simulates P: it tracks P's cache and always requests the one page of Fin 3 that is
    not in it, so P misses every time. For the offline side, look at two requests in a row: they are
    never equal, and an offline run that misses on x can evict the page that is NOT requested next
    (keep_next), so the next request hits.
H2. `adv` is a recursion on fuel: `| _, _, 0 => [] | h, C, m + 1 => outside C :: adv P … m`, with the
    cache update copied from `onlineMisses`. adv_online and adv_chain are `induction m` on a goal
    that starts with `∀ h C`; offline_half is a theorem by pattern matching with the three patterns
    `[]`, `[x]`, `x :: y :: τ` and recursive calls on `y :: τ` and `τ`.
H3. adv_online, succ case: `obtain ⟨ih1, ih2⟩ := ih (outside C :: h) _ hD` (the history cannot be
    `_`), `rw [adv, List.length_cons, onlineMisses]`, then
    `rw [if_neg (outside_spec C hC).1, if_neg (by omega), ih1, ih2]; omega`. adv_chain: first
    `have ihD := ih (outside C :: h) _ hD`; in the case with two requests left: `rw [adv] at ihD ⊢; rw [adv]; refine List.IsChain.cons_cons ?_ ihD`,
    then `intro heq; apply (outside_spec _ hD).1; rw [← heq]; exact Finset.mem_insert_self _ _`.
    offline_half, miss case: `obtain ⟨v, hv, hyD, hD⟩ := keep_next C x y hC hx (Ne.symm hσ.1)` and
    the run `Run.evict hx hv hC (Run.hit hyD hr)` with c + 1 misses.
-/
