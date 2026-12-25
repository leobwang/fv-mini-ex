/- M293 | Count-min sketch never underestimates | 15-20 min | List.foldl, induction generalizing, List.countP, List.count, Finset.inf', le_antisymm, sketch, mathlib
GOAL
  A count-min sketch adds 1 for each item `y` of a list `s` in column `h r y` of every row `r` (`h r`: hash function).
  Prove what a counter holds, that the `estimate` of `x` (its smallest counter) is at least the true count `s.count x`,
  and that the two are equal if, in some row, no other item of `s` shares the column of `x` (no collision).
BANNED: grind, try?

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

/- SKELETON · foldl_counter
  1. Induction on `s`. The fold changes its start table at every step, so
     the induction hypothesis must hold for every start table:             R1
     Below, `(count …)` stands for a `List.countP` term, which Lean prints
     in full.
  2. Empty list:                                                           R2, R4
  3. `y :: s`: one step of the fold, then the induction hypothesis:        R3 → R6
       ⊢ addItem h C y r j + (count for s) = C r j + (count for y :: s)
  4. Split the count; unfold `addItem`:                                    R5 → R7
  5. Remove `decide`, split the `if`s, finish each case:                   R8 → R9 → R10
-/
-- BEGIN SPEC
theorem foldl_counter {U : Type} {d w : ℕ} (h : Fin d → U → Fin w) (s : List U)
    (C : Fin d → Fin w → ℕ) (r : Fin d) (j : Fin w) :
    s.foldl (addItem h) C r j = C r j + s.countP (fun y => h r y = j) :=
-- END SPEC
  by
  -- WHY: `generalizing C`. The fold continues from `addItem h C y`, not from `C`, so the induction hypothesis
  -- must hold for every start table.
  induction s generalizing C with
  | nil =>
    rw [List.foldl_nil, List.countP_nil, add_zero]
  | cons y s ih =>
    rw [List.foldl_cons, ih, List.countP_cons]
    unfold addItem
    simp only [decide_eq_true_eq]
    split_ifs <;> omega

theorem build_counter {U : Type} {d w : ℕ} (h : Fin d → U → Fin w) (s : List U) (r : Fin d)
    (j : Fin w) : build h s r j = s.countP (fun y => h r y = j) := by
  unfold build
  rw [foldl_counter, zero_add]

/- SKELETON · never_under
  1. State and prove a helper theorem above this one: what `foldl_counter`
     says about `build h s r j`, whose start table is all zeros:           R7, rw [foldl_counter], R11
  2. The estimate is a minimum: bound every row separately:                R7 → R12
  3. Replace the counter by its count:                                     rw [helper]
  4. Both sides count items of `s`. Compare the conditions:                R13 → R14 → R15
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
  rw [build_counter, List.count_eq_countP]
  apply List.countP_mono_left
  intro y _ hyx
  rw [beq_iff_eq] at hyx
  rw [decide_eq_true_eq, hyx]

/- SKELETON · exact_of_no_collision
  1. Prove `≤` and `≥` separately. One of them is `never_under`:           R16
  2. For the other: the minimum is at most the counter of row `r`. Add
     this as a fact `h1`, and replace the counter by its count:            R17, rw [helper] at h1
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
    rw [build_counter] at h1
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
H1. `foldl_counter` says what one counter `(r, j)` holds after the whole stream: a count over `s`. Both other
    theorems use it. When you go through `s` from the front, the fold changes its start table at every step,
    so the induction hypothesis must not be tied to one table `C` (R1).
H2. `foldl_counter` by induction with R1–R10. `never_under`: every item equal to `x` lands in the column of `x`,
    so each row counts at least `s.count x` items (R12, then R13–R15). `exact_of_no_collision`: in row `r`,
    only items equal to `x` land there, so that counter is at most `s.count x` (R16, R17, R13–R15, R18).
H3. `induction s generalizing C with`; the cons case is `rw [List.foldl_cons, ih, List.countP_cons]`,
    `unfold addItem`, then R8–R10. The helper: `build h s r j = s.countP (fun y => h r y = j)`.
    In the last theorem: `have h1 : estimate h (build h s) x ≤ build h s r (h r x) :=
      Finset.inf'_le _ (Finset.mem_univ r)`.
-/
