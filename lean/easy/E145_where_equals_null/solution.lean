/- E145 | WHERE x = NULL returns nothing | 2-3 min | SQL NULL, three-valued logic, inductive, Option, cases, List.filter, List.filter_eq_nil_iff, rw, decide, mathlib
GOAL
  A SQL value is `Val = Option ℤ`, with `none` for NULL. A condition has one of three truth values,
  `TV = tt | ff | unk` (true, false, unknown), and `eq3 x y` is SQL's `x = y`: `unk` as soon as one
  side is NULL. WHERE keeps a row iff its condition is `tt`, so on a one-column table `R : List Val`
  the query `SELECT x FROM R WHERE x = NULL` is `R.filter (fun x => eq3 x none = .tt)`.
  Prove that `x = NULL` is unknown for every `x` (NULL included), and that the query returns no rows.

GUIDE
  Entries R1–R6: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace E145

-- BEGIN SPEC
-- SQL's three truth values: true, false, unknown.
inductive TV | tt | ff | unk
  deriving DecidableEq

def ofBool : Bool → TV
  | true => .tt
  | false => .ff

-- A SQL value: `none` is NULL, `some a` is the integer `a`.
abbrev Val := Option ℤ

-- SQL's `x = y`: unknown if either side is NULL, else the ordinary comparison.
def eq3 : Val → Val → TV
  | none, _ => .unk
  | some _, none => .unk
  | some a, some b => ofBool (a == b)
-- END SPEC

/- SKELETON · eq3_null
  1. Split `x` into NULL and an integer:                                   R1
     checkpoint   ⊢ eq3 none none = TV.unk
                  val✝ : ℤ ⊢ eq3 (some val✝) none = TV.unk
  2. In both goals `eq3` now computes:                                     R2
-/
-- BEGIN SPEC
theorem eq3_null (x : Val) : eq3 x none = .unk :=
-- END SPEC
  by
    cases x <;> rfl

/- SKELETON · where_eq_null
  1. "The filter is empty" → "no row passes the test":                     R3
     checkpoint   ⊢ ∀ a ∈ R, ¬decide (eq3 a none = TV.tt) = true
  2. Take one row:                                                         R4
  3. Replace its condition by its truth value, with `eq3_null`:             R5
     checkpoint   ⊢ ¬decide (TV.unk = TV.tt) = true
  4. No variable is left in the goal, so evaluate it:                      R6
-/
-- BEGIN SPEC
theorem where_eq_null (R : List Val) : R.filter (fun x => eq3 x none = .tt) = [] :=
-- END SPEC
  by
    rw [List.filter_eq_nil_iff]
    intro x hx
    rw [eq3_null]
    decide

end E145

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. `eq3` is defined by cases on its first argument, so it cannot compute while `x` is a variable.
    For the query, say what an empty filter means for a single row.
H2. First theorem: split `x` (R1); both cases hold by computation (R2). Second: turn `… = []` into a
    `∀` over the rows (R3), take a row (R4), rewrite with the first theorem (R5), evaluate (R6).
H3. `cases x <;> rfl`. Then `rw [List.filter_eq_nil_iff]`, `intro x hx`, `rw [eq3_null]`, and `decide`
    closes `¬decide (TV.unk = TV.tt) = true`.
-/
