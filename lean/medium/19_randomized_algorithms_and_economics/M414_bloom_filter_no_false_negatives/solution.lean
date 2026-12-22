/- M414 | A Bloom filter has no false negatives | 15-20 min | List.foldl, generalized accumulator, Function.update, List.all, List.any, Bool.eq_iff_iff, sketch, mathlib [R41]
GOAL
  A Bloom filter stores a set of keys in `m` bits, `B : Fin m → Bool`. It uses `k` hash functions from keys
  to bit positions: `h i x` is the position that hash function `i : Fin k` gives to the key `x`.
  `addKey h B x` writes `true` at the `k` positions of `x`; `build h s` does this for each key of the list
  `s`, from the all-`false` filter `empty`; `query h B x` tests whether all `k` positions of `x` are `true`.
  Prove: (1) `addKey` sets exactly the positions of `x` and clears none; (2) there are no false negatives:
  every key of `s` is reported as present; (3) the filter of a key list is the bitwise OR of the filters of
  its single keys. `query = true` means only "maybe": a key outside `s` can also pass the test.

GUIDE
  Entries R1–R17: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M414

-- BEGIN SPEC
def empty {m : ℕ} : Fin m → Bool := fun _ => false

def addKey {α : Type} {m k : ℕ} (h : Fin k → α → Fin m) (B : Fin m → Bool) (x : α) : Fin m → Bool :=
  (List.finRange k).foldl (fun B i => Function.update B (h i x) true) B

def build {α : Type} {m k : ℕ} (h : Fin k → α → Fin m) (s : List α) : Fin m → Bool :=
  s.foldl (addKey h) empty

def query {α : Type} {m k : ℕ} (h : Fin k → α → Fin m) (B : Fin m → Bool) (x : α) : Bool :=
  (List.finRange k).all fun i => B (h i x)
-- END SPEC

/-- Helper 1: bit `j` after the writes for the hash indices in `l`, from any start filter `B`. -/
theorem foldl_writes {α : Type} {m k : ℕ} (h : Fin k → α → Fin m) (x : α) (j : Fin m)
    (l : List (Fin k)) : ∀ B : Fin m → Bool,
    l.foldl (fun B i => Function.update B (h i x) true) B j = true ↔
      B j = true ∨ ∃ i ∈ l, h i x = j := by
  -- WHY: `∀ B` stays in the goal, because each step of the fold starts from a different filter.
  induction l with
  | nil =>
    intro B
    rw [List.foldl_nil]
    simp
  | cons i l ih =>
    intro B
    rw [List.foldl_cons, ih, List.exists_mem_cons_iff]
    by_cases hj : h i x = j
    · rw [hj, Function.update_self]
      simp
    · rw [Function.update_of_ne (Ne.symm hj)]
      simp [hj]

/- SKELETON · addKey_apply
  1. `addKey` is a fold over ALL hash indices. State and prove a helper theorem above this one, about the
     same fold over ANY list `l` of hash indices and from EVERY start filter `B` (put `∀ B` in the
     statement): bit `j` is `true` afterwards iff it was `true` in `B` or some `i ∈ l` hashes `x` to `j`.
       induction on `l`                                                    R1
       empty list                                                          R2, R9
       `i :: l`: one write, then the induction hypothesis                  R3 → R4
                 split off the first index                                 R5
     The goal is now
       ⊢ (Function.update B (h i x) true j = true ∨ (…)) ↔ B j = true ∨ h i x = j ∨ (…)
                 is `j` the position just written?                         R6
                   yes:                                                    rw [hj], R7, R9
                   no:                                                     R8, R9
  2. The theorem is the helper for the list of all indices:                R10, rw [helper 1]
       ⊢ (B j = true ∨ ∃ i ∈ List.finRange k, h i x = j) ↔ B j = true ∨ ∃ i, h i x = j
     Every index is in that list:                                          R11
-/
-- BEGIN SPEC
theorem addKey_apply {α : Type} {m k : ℕ} (h : Fin k → α → Fin m) (B : Fin m → Bool) (x : α)
    (j : Fin m) : addKey h B x j = true ↔ B j = true ∨ ∃ i, h i x = j :=
-- END SPEC
  by
  unfold addKey
  rw [foldl_writes]
  simp only [List.mem_finRange, true_and]

/-- Helper 2: bit `j` after adding the keys in `s`, from any start filter `B`. -/
theorem foldl_addKey {α : Type} {m k : ℕ} (h : Fin k → α → Fin m) (j : Fin m) (s : List α) :
    ∀ B : Fin m → Bool,
    s.foldl (addKey h) B j = true ↔ B j = true ∨ ∃ x ∈ s, ∃ i, h i x = j := by
  induction s with
  | nil =>
    intro B
    rw [List.foldl_nil]
    simp
  | cons x s ih =>
    intro B
    rw [List.foldl_cons, ih, addKey_apply, List.exists_mem_cons_iff, or_assoc]

/-- Helper 3: bit `j` of the filter built from `empty`. -/
theorem build_apply {α : Type} {m k : ℕ} (h : Fin k → α → Fin m) (s : List α) (j : Fin m) :
    build h s j = true ↔ ∃ x ∈ s, ∃ i, h i x = j := by
  unfold build
  rw [foldl_addKey]
  simp [empty]

/- SKELETON · no_false_negatives
  1. Helper 2, above this theorem: the same idea for the fold of `addKey h` over a list `s` of keys, again
     from EVERY start filter `B`. When is bit `j` `true` afterwards?
       induction on `s`                                                    R1
       empty list                                                          R2, R9
       `x :: s`: the first key, then the induction hypothesis              R3 → R4
                 what the first key does to bit `j`:                       rw [addKey_apply]
                 split off the first key, regroup the `∨`                  R5 → R12
  2. Helper 3: what that says about bit `j` of `build h s`. The start
     filter is `empty`, so its part of the `∨` disappears:                 R10, rw [helper 2], R9
  3. The theorem: `query` tests every hash index:                          R10 → R13
       ⊢ ∀ x_1 ∈ List.finRange k, build h s (h x_1 x) = true
     Take one index, use helper 3, and name the key and the index:         R13, rw [helper 3], R14
-/
-- BEGIN SPEC
theorem no_false_negatives {α : Type} {m k : ℕ} (h : Fin k → α → Fin m) (s : List α) (x : α)
    (hx : x ∈ s) : query h (build h s) x = true :=
-- END SPEC
  by
  unfold query
  rw [List.all_eq_true]
  intro i _
  rw [build_apply]
  exact ⟨x, hx, i, rfl⟩

/- SKELETON · build_eq_union
  1. An equation of Booleans → an `↔`:                                     R15
  2. The right side says that some key of `s` sets the bit:                R16
       ⊢ build h s j = true ↔ ∃ x ∈ s, build h [x] j = true
  3. Use helper 3 for `build h s`:                                         rw [helper 3]
     and for `build h [x]`, which is under `∃ x`, where `rw` fails:        R17
       ⊢ (∃ x ∈ s, ∃ i, h i x = j) ↔ ∃ x ∈ s, ∃ x_1 ∈ [x], ∃ i, h i x_1 = j
  4. The only element of `[x]` is `x`:                                     R17
-/
-- BEGIN SPEC
theorem build_eq_union {α : Type} {m k : ℕ} (h : Fin k → α → Fin m) (s : List α) (j : Fin m) :
    build h s j = s.any fun x => build h [x] j :=
-- END SPEC
  by
  rw [Bool.eq_iff_iff, List.any_eq_true, build_apply]
  -- WHY: `rw` cannot rewrite under `∃ x`, `simp only` can.
  simp only [build_apply]
  simp only [List.mem_singleton, exists_eq_left]

end M414

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Which bits are `true` after a fold? Say it as "it was `true` before, or some item of the list set it",
    and prove that once for the hash indices and once for the keys. Each fold changes its start filter at
    every step, so both statements must hold for every start filter (R1).
H2. Helper 1 by induction with R2–R9; it gives `addKey_apply` with R10, R11. Helper 2 by induction with
    R2–R5, `addKey_apply` and R12. Helper 3 is helper 2 for the start filter `empty`. The last two theorems
    only translate `all` and `any` (R13, R15, R16) and then use helper 3.
H3. Helper 1: `theorem foldl_writes {α : Type} {m k : ℕ} (h : Fin k → α → Fin m) (x : α) (j : Fin m)
      (l : List (Fin k)) : ∀ B : Fin m → Bool, l.foldl (fun B i => Function.update B (h i x) true) B j = true ↔
      B j = true ∨ ∃ i ∈ l, h i x = j`.
      Its cons case: `rw [List.foldl_cons, ih, List.exists_mem_cons_iff]`, then `by_cases hj : h i x = j`.
    Helper 2: `∀ B, s.foldl (addKey h) B j = true ↔ B j = true ∨ ∃ x ∈ s, ∃ i, h i x = j`.
      Its cons case: `rw [List.foldl_cons, ih, addKey_apply, List.exists_mem_cons_iff, or_assoc]`.
    Helper 3: `build h s j = true ↔ ∃ x ∈ s, ∃ i, h i x = j`.
      `no_false_negatives` ends with `exact ⟨x, hx, i, rfl⟩`.
-/
