/- E144 | Selection over UNION ALL keeps multiplicities | 2-3 min | Multiset, count, filter, bag semantics, relational algebra, mathlib
GOAL
  SQL tables may hold duplicate rows, so a table is a bag: a `Multiset (Tuple n)`, where a row
  `Tuple n = Fin n → ℕ` has `n` columns, numbered from 0, holding naturals. `Multiset.count t A` is
  the number of copies of the row `t` in `A`. `A + B` is `A UNION ALL B`, and `A.filter p` is
  `SELECT * FROM A WHERE p`. Prove that `SELECT * FROM (A UNION ALL B) WHERE p` returns `t` exactly
  `count t A + count t B` times if the condition `p : Tuple n → Bool` accepts `t`, and never otherwise.

GUIDE
  Entries R1–R5: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace E144

-- BEGIN SPEC
abbrev Tuple (n : ℕ) : Type := Fin n → ℕ
-- END SPEC

/- SKELETON · count_select_unionAll
  1. Turn "copies of `t` that survive the WHERE" into an `if` on `p t`:     R1
       the left side is now  if p t = true then Multiset.count t (A + B) else 0
  2. UNION ALL adds multiplicities; both sides are then the same text:      R2
  Other route: push the WHERE into each table first (R3), then R2, then R1
  twice. That leaves two `if`s to add up: split on the condition (R4), and
  `rfl` closes each branch.
-/
-- BEGIN SPEC
theorem count_select_unionAll {n : ℕ} (A B : Multiset (Tuple n)) (p : Tuple n → Bool) (t : Tuple n) :
    Multiset.count t ((A + B).filter (fun s => p s = true)) =
      if p t = true then Multiset.count t A + Multiset.count t B else 0 :=
-- END SPEC
  by
    rw [Multiset.count_filter, Multiset.count_add]

end E144

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The right side is an `if` on `p t`. Which lemma turns a `count` of a `filter` into an `if`? (R1)
H2. Two rewrites: first `count` of `filter` (R1), then `count` of `+` inside the `then` branch (R2).
    `rw` tries `rfl` at the end, so nothing is left to do after them.
H3. Start with `rw [Multiset.count_filter]`; what remains differs from the right side only in
    `Multiset.count t (A + B)`, which `Multiset.count_add` splits.
-/
