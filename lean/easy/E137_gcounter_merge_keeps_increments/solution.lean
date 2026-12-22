/- E137 | G-counter merge keeps every increment | 2-3 min | distributed, CRDT, G-counter, Pi lattice, ⊔, unfold, Pi.sup_apply, Finset.sum_le_sum, le_max_left, mathlib
GOAL
  A G-counter (grow-only counter) is replicated on `n` replicas, named by `Fin n = {0, …, n - 1}`. Each
  replica keeps a state `c : GCounter n`: `c i : ℕ` is the number of increments made at replica `i` that
  this state has seen. Two states are merged by `merge a b = a ⊔ b`, their least upper bound, and
  `value c = ∑ i, c i` is the count a replica reports. Prove, for every `n`, that slot `i` of a merge is
  `max (a i) (b i)`, and that `value a ≤ value (merge a b)`: a merge never loses a seen increment.

GUIDE
  Entries R1–R5: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace E137

-- BEGIN SPEC
-- A state holds one slot per replica: the increments made at replica `i` that this state has seen.
abbrev GCounter (n : ℕ) := Fin n → ℕ

-- Merging two states takes their least upper bound in the lattice of functions `Fin n → ℕ`.
def merge {n : ℕ} (a b : GCounter n) : GCounter n := a ⊔ b

-- The count that a replica in state `c` reports.
def value {n : ℕ} (c : GCounter n) : ℕ := ∑ i, c i
-- END SPEC

/- SKELETON · merge_apply
  1. Replace the name `merge` by its body:                                  R1
       ⊢ (a ⊔ b) i = max (a i) (b i)
  2. A `⊔` of functions is computed slot by slot:                           R2
-/
-- BEGIN SPEC
theorem merge_apply {n : ℕ} (a b : GCounter n) (i : Fin n) :
    merge a b i = max (a i) (b i) :=
-- END SPEC
  by
    unfold merge
    rw [Pi.sup_apply]

/- SKELETON · value_le_value_merge
  1. Replace the name `value` by its body, on both sides:                   R1
       ⊢ ∑ i, a i ≤ ∑ i, merge a b i
  2. Compare the two sums slot by slot, then fix one slot `i`:              R3 → R4
       ⊢ a i ≤ merge a b i
  3. The first theorem says what that slot of the merge is:                 rw [merge_apply]
       ⊢ a i ≤ max (a i) (b i)
  4. A maximum is at least its first argument:                              R5
-/
-- BEGIN SPEC
theorem value_le_value_merge {n : ℕ} (a b : GCounter n) : value a ≤ value (merge a b) :=
-- END SPEC
  by
    unfold value
    apply Finset.sum_le_sum
    intro i hi
    rw [merge_apply]
    exact le_max_left (a i) (b i)

end E137

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Both facts are about one slot at a time. Unfold the definitions (R1) and look for the lemma that
    evaluates a `⊔` of functions at one index (R2).
H2. For the second theorem, do not try to compute the sums. If every term of one sum is at most the
    matching term of the other, the sums compare the same way (R3). Then fix a slot (R4), use the
    first theorem on it, and compare one number with a `max` (R5).
H3. First: `unfold merge`, then `rw [Pi.sup_apply]`. Second: `unfold value`, then
    `apply Finset.sum_le_sum` and `intro i hi`; the goal is now `a i ≤ merge a b i`.
-/
