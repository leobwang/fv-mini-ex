/- M293 | Count-min sketch never underestimates | 15-20 min | List.foldl, generalized accumulator, List.countP, List.count, Finset.inf', le_antisymm, sketch, mathlib
GOAL
  A count-min sketch estimates how often each item occurs in a stream, using a small table of counters with
  `d` rows and `w` columns. Row `r` has a hash function `h r : U → Fin w` from items to columns.
  `addItem h C x` adds 1 to the counter in column `h r x` of every row `r` of the table `C`; `build h s`
  does this for each item of the list `s`, from the all-zero table; `estimate h C x` is the smallest of the
  `d` counters that `x` hashes to. `s.count x` is the true number of times `x` occurs in `s`.
  Prove: (1) the estimate is never below the true count, for any hash functions; (2) the estimate is exact
  as soon as one row `r` has no collision with `x` (no other item of `s` shares its column in row `r`).

GUIDE
  Entries R1–R18: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M293

-- BEGIN SPEC
def addItem {U : Type} {d w : ℕ} (h : Fin d → U → Fin w) (C : Fin d → Fin w → ℕ) (x : U) :
    Fin d → Fin w → ℕ :=
  fun r j => if h r x = j then C r j + 1 else C r j

def build {U : Type} {d w : ℕ} (h : Fin d → U → Fin w) (s : List U) : Fin d → Fin w → ℕ :=
  s.foldl (addItem h) (fun _ _ => 0)

def estimate {U : Type} {d w : ℕ} [NeZero d] (h : Fin d → U → Fin w) (C : Fin d → Fin w → ℕ)
    (x : U) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty fun r => C r (h r x)
-- END SPEC

-- WHY: `∀ C` stays in the statement. The fold continues from `addItem h C y`, not from `C`, so the induction
-- hypothesis must hold for every start table.
theorem cell {U : Type} {d w : ℕ} (h : Fin d → U → Fin w) (r : Fin d) (j : Fin w) (s : List U) :
    ∀ C : Fin d → Fin w → ℕ,
      (s.foldl (addItem h) C) r j = C r j + s.countP (fun y => h r y = j) := by
  induction s with
  | nil =>
    intro C
    rw [List.foldl_nil, List.countP_nil, add_zero]
  | cons y s ih =>
    intro C
    rw [List.foldl_cons, ih, List.countP_cons]
    unfold addItem
    simp only [decide_eq_true_eq]
    split_ifs <;> omega

theorem build_cell {U : Type} {d w : ℕ} (h : Fin d → U → Fin w) (r : Fin d) (j : Fin w)
    (s : List U) : build h s r j = s.countP (fun y => h r y = j) := by
  unfold build
  rw [cell, zero_add]

/- SKELETON · never_under
  1. State and prove a helper theorem above this one, for a fixed row `r` and column `j`: after folding
     `addItem h` over `s` from ANY start table `C`, the counter `(r, j)` is its start value plus the
     number of items `y` of `s` with `h r y = j`. Put `∀ C` in the statement.
       induction on `s`                                                     R1
       empty list                                                          R2, R4
       `y :: s`: one step of the fold, then the induction hypothesis       R3 → R6
                 split the count; unfold `addItem`                         R5 → R7
                 remove `decide`, split the `if`s, finish                  R8 → R9 → R10
     After R3 → R6 the goal is
       ⊢ addItem h C y r j + (count for s) = C r j + (count for y :: s)
  2. Second helper: what that says about `build h s r j`, whose start
     table is all zeros:                                                   R7, rw [helper 1], R11
  3. The estimate is a minimum: bound every row separately:                R7 → R12
  4. Replace the counter by its count:                                     rw [helper 2]
  5. Both sides count items of `s`. Compare the conditions:                R13 → R14 → R15
     The goal is now `⊢ h r y = h r x` with `hyx : y = x`:                 rw [hyx]
-/
-- BEGIN SPEC
theorem never_under {U : Type} [DecidableEq U] {d w : ℕ} [NeZero d] (h : Fin d → U → Fin w)
    (s : List U) (x : U) : s.count x ≤ estimate h (build h s) x :=
-- END SPEC
  by
  unfold estimate
  apply Finset.le_inf'
  intro r _
  rw [build_cell, List.count_eq_countP]
  apply List.countP_mono_left
  intro y _ hyx
  rw [beq_iff_eq] at hyx
  rw [decide_eq_true_eq, hyx]

/- SKELETON · exact_of_no_collision
  1. Prove `≤` and `≥` separately. One of them is `never_under`:           R16
  2. For the other: the minimum is at most the counter of row `r`. Add
     this as a fact `h1`, and replace the counter by its count:            R17, rw [helper 2] at h1
  3. Go through `h1`; the goal now compares two counts:                    R17
       ⊢ (count of y with h r y = h r x) ≤ List.count x s
  4. Compare the conditions:                                               R13 → R14 → R15
     The goal is now `⊢ y = x` with `hyx : h r y = h r x`.
  5. If `y ≠ x`, the hypothesis `hr` contradicts `hyx`:                    R18
-/
-- BEGIN SPEC
theorem exact_of_no_collision {U : Type} [DecidableEq U] {d w : ℕ} [NeZero d]
    (h : Fin d → U → Fin w) (s : List U) (x : U) (r : Fin d)
    (hr : ∀ y ∈ s, y ≠ x → h r y ≠ h r x) : estimate h (build h s) x = s.count x :=
-- END SPEC
  by
  apply le_antisymm
  · have h1 : estimate h (build h s) x ≤ build h s r (h r x) :=
      Finset.inf'_le _ (Finset.mem_univ r)
    rw [build_cell] at h1
    apply le_trans h1
    rw [List.count_eq_countP]
    apply List.countP_mono_left
    intro y hy hyx
    rw [decide_eq_true_eq] at hyx
    rw [beq_iff_eq]
    by_contra hne
    exact hr y hy hne hyx
  · exact never_under h s x

end M293

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. What does one counter `(r, j)` hold after the whole stream? Say it as a count over `s`, prove it once,
    and use it in both theorems. The fold changes its start table at every step, so the statement must
    hold for every start table (R1).
H2. Helper by induction with R2–R10. `never_under`: every item equal to `x` lands in the column of `x`, so
    each row counts at least `s.count x` items (R12, then R13–R15). `exact_of_no_collision`: in row `r`,
    only items equal to `x` land there, so that counter is at most `s.count x` (R16, R17, R13–R15, R18).
H3. Helper 1: `theorem cell {U : Type} {d w : ℕ} (h : Fin d → U → Fin w) (r : Fin d) (j : Fin w) (s : List U) :
      ∀ C : Fin d → Fin w → ℕ, (s.foldl (addItem h) C) r j = C r j + s.countP (fun y => h r y = j)`.
    Its cons case: `rw [List.foldl_cons, ih, List.countP_cons]`, `unfold addItem`, then R8–R10.
    Helper 2: `build h s r j = s.countP (fun y => h r y = j)`.
    In the second theorem: `have h1 : estimate h (build h s) x ≤ build h s r (h r x) :=
      Finset.inf'_le _ (Finset.mem_univ r)`.
-/
