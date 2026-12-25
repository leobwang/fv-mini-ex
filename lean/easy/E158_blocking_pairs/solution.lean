/- E158 | Blocking pairs in a 2×2 marriage market | 2-3 min | stable matching, ![], Fin, unfold, decide, Decidable, mathlib
GOAL
  Two men `m0, m1` and two women `w0, w1` are indexed by `Fin 2 = {0, 1}`. A rank table gives each
  person's preferences, 0 = best: `mrank m w` is the place of woman `w` on man `m`'s list, and
  `wrank w m` the place of man `m` on woman `w`'s list. Both men prefer `w0`; `w0` prefers `m1` and
  `w1` prefers `m0`. A matching is a one-to-one function `μ : Fin 2 → Fin 2`, man → his wife. The pair `(m, w)`
  blocks `μ` when they are not married to each other but each prefers the other to their partner in
  `μ`; `μ` is stable when no pair blocks it. Prove that `(m1, w0)` blocks the identity matching
  `![0, 1]` (`m0`–`w0`, `m1`–`w1`), and that the swapped matching `![1, 0]` (`m0`–`w1`, `m1`–`w0`)
  is stable. (`Stable` tests blocking pairs only, not that `μ` is one-to-one; both matchings here are.)

GUIDE
  Entries R1–R4: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace E158

-- BEGIN SPEC
/-- `mrank m w`: the place of woman `w` on man `m`'s list, 0 = best. Row = man, column = woman. -/
def mrank : Fin 2 → Fin 2 → ℕ := ![![0, 1], ![0, 1]]

/-- `wrank w m`: the place of man `m` on woman `w`'s list, 0 = best. Row = woman, column = man. -/
def wrank : Fin 2 → Fin 2 → ℕ := ![![1, 0], ![0, 1]]

/-- The pair `(m, w)` blocks the matching `μ` (man → woman): they are not married to each other,
`m` prefers `w` to his wife `μ m`, and `w` prefers `m` to her husband (every `m'` with `μ m' = w`). -/
def Blocks (μ : Fin 2 → Fin 2) (m w : Fin 2) : Prop :=
  μ m ≠ w ∧ mrank m w < mrank m (μ m) ∧ ∀ m', μ m' = w → wrank w m < wrank w m'

/-- A matching is stable when no pair blocks it. -/
def Stable (μ : Fin 2 → Fin 2) : Prop :=
  ∀ m w, ¬ Blocks μ m w
-- END SPEC

/- SKELETON · identity_blocked
  1. Replace the name `Blocks` by its body, three conditions joined by `∧`:                  R2
       ⊢ ![0, 1] 1 ≠ 0 ∧ mrank 1 0 < mrank 1 (![0, 1] 1) ∧
           ∀ (m' : Fin 2), ![0, 1] m' = 0 → wrank 0 1 < wrank 0 m'
  2. Every entry is a fixed number and `m'` has two values: let Lean check it
     (look at a table entry first with R1)                                                   R4
-/
-- BEGIN SPEC
theorem identity_blocked : Blocks ![0, 1] 1 0 :=
-- END SPEC
  by
  unfold Blocks
  decide

/- SKELETON · swap_stable
  1. Replace both names, the outer one first:                                                R3
       ⊢ ∀ (m w : Fin 2),
           ¬(![1, 0] m ≠ w ∧ mrank m w < mrank m (![1, 0] m) ∧
               ∀ (m' : Fin 2), ![1, 0] m' = w → wrank w m < wrank w m')
  2. Four pairs `(m, w)`, all concrete: let Lean check them                                  R4
-/
-- BEGIN SPEC
theorem swap_stable : Stable ![1, 0] :=
-- END SPEC
  by
  unfold Stable Blocks
  decide

end E158

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Nothing here is symbolic: the tables, the matching and the index sets are all fixed and finite,
    so both statements can be checked by computation (R4).
H2. `decide` alone fails with "failed to synthesize Decidable …": it does not look inside the names
    `Blocks` and `Stable`. Replace them by their bodies first (R2, R3).
H3. Blocked: `unfold Blocks`, then `decide`. Stable: `unfold Stable Blocks`, then `decide`.
-/
