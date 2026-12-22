/- M242 | NOT IN with a NULL in the subquery returns no rows | 10-15 min | SQL NULL, three-valued logic, NOT IN, Option, induction on a list, cases on a compound term, List.filter_eq_nil_iff, List.mem_cons, mathlib
GOAL
  SQL model. A value is `Val = Option ℤ`, with `none` for NULL. A condition has one of three truth
  values, `TV = tt | ff | unk` (true, false, unknown). `eq3 x y` is SQL's `x = y`: `unk` as soon as
  one side is NULL. `S : List Val` is the answer of a subquery, a list with rows s₁, s₂, …, and
  `notIn3 x S` is `x NOT IN (S)`, that is, `NOT (x = s₁ OR x = s₂ OR …)`. WHERE keeps a row iff its
  condition is `tt`, so for a one-column table `R : List Val`, `SELECT x FROM R WHERE x NOT IN (S)`
  is `R.filter (fun x => notIn3 x S = .tt)`. Prove: if S contains a NULL, the query returns no rows,
  whatever R is. If neither x nor S has a NULL, `x NOT IN (S)` is `tt` exactly when x is not an
  element of S.

BANNED: grind, try?

GUIDE
  Entries R1–R16: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M242

-- BEGIN SPEC
-- SQL's three truth values: true, false, unknown.
inductive TV | tt | ff | unk
  deriving DecidableEq

def ofBool : Bool → TV
  | true => .tt
  | false => .ff

-- SQL's OR: true if either side is true, false only if both sides are false, otherwise unknown.
def TV.or : TV → TV → TV
  | .tt, _ => .tt
  | _, .tt => .tt
  | .ff, .ff => .ff
  | _, _ => .unk

-- SQL's NOT: swaps true and false, and leaves unknown as unknown.
def TV.not : TV → TV
  | .tt => .ff
  | .ff => .tt
  | .unk => .unk

-- A SQL value: `none` is NULL, `some a` is the integer `a`.
abbrev Val := Option ℤ

-- SQL's `x = y`: unknown if either side is NULL, else the ordinary comparison.
def eq3 : Val → Val → TV
  | none, _ => .unk
  | some _, none => .unk
  | some a, some b => ofBool (a == b)

-- SQL's `x IN (S)`: `x = s₁ OR x = s₂ OR …`, one comparison per row of S; false for an empty S.
def in3 (x : Val) : List Val → TV
  | [] => .ff
  | s :: S => TV.or (eq3 x s) (in3 x S)

-- SQL's `x NOT IN (S)`.
def notIn3 (x : Val) (S : List Val) : TV := TV.not (in3 x S)
-- END SPEC

/- SKELETON · not_in_null
  0. HELPERS first: state and prove two lemmas above this theorem, outside the spec.
       notIn3_cons  (x s : Val) (S : List Val) :
         notIn3 x (s :: S) = .tt ↔ TV.not (eq3 x s) = .tt ∧ notIn3 x S = .tt
       notIn3_ne_tt (x : Val) (S : List Val) (hS : none ∈ S) : notIn3 x S ≠ .tt
     `notIn3_cons` says how one more row in S changes the answer. It must hold for every `s`,
     because the proof of `not_in_null` uses it on NULLs and that of `not_in_iff` on integers.
     notIn3_cons:
       unfold `notIn3` and `in3`:                                             R1
         checkpoint   ⊢ ((eq3 x s).or (in3 x S)).not = TV.tt ↔ (eq3 x s).not = TV.tt ∧ (in3 x S).not = TV.tt
       only two truth values matter now; try all 3 × 3 of them:               R2 → R3
     notIn3_ne_tt:
       induct on S. An empty S has no NULL in it:                             R4 → R5
       S is `s :: S`: assume the answer is `tt`, and split it by the helper:  R6 → R7
         checkpoint   h1 : (eq3 x s).not = TV.tt, h2 : notIn3 x S = TV.tt ⊢ False
       the NULL is `s` itself, or it is further down:                         R8
         `s` itself: `h1` is impossible, for x NULL and for x an integer:     R9
           checkpoint   h1 : (eq3 x none).not = TV.tt ⊢ False
         further down: `ih` contradicts `h2`
  1. "The query returns nothing" → "no row passes the test"; take one row:    R10 → R11
     checkpoint   ⊢ ¬decide (notIn3 x S = TV.tt) = true
  2. Remove the `decide`, then use `notIn3_ne_tt`:                            R12
     checkpoint   ⊢ ¬notIn3 x S = TV.tt
-/
-- One more row in S: `NOT (p OR q)` is true iff `NOT p` and `NOT q` are true.
theorem notIn3_cons (x s : Val) (S : List Val) :
    notIn3 x (s :: S) = .tt ↔ TV.not (eq3 x s) = .tt ∧ notIn3 x S = .tt := by
  simp only [notIn3, in3]
  cases eq3 x s <;> cases in3 x S <;> decide

theorem notIn3_ne_tt (x : Val) (S : List Val) (hS : none ∈ S) : notIn3 x S ≠ .tt := by
  induction S with
  | nil => cases hS
  | cons s S ih =>
    intro h
    rw [notIn3_cons] at h
    obtain ⟨h1, h2⟩ := h
    rcases List.mem_cons.mp hS with rfl | hS'
    · -- WHY split `x`: `eq3` looks at its first argument before the second.
      cases x <;> cases h1
    · exact ih hS' h2

-- BEGIN SPEC
theorem not_in_null (R S : List Val) (hS : none ∈ S) :
    R.filter (fun x => notIn3 x S = .tt) = [] :=
-- END SPEC
  by
    rw [List.filter_eq_nil_iff]
    intro x hx
    rw [decide_eq_true_eq]
    exact notIn3_ne_tt x S hS

/- SKELETON · not_in_iff
  0. HELPER first, above this theorem and outside the spec: SQL's `a <> b` on two integers.
       not_eq3 (a b : ℤ) : TV.not (eq3 (some a) (some b)) = .tt ↔ a ≠ b
     Unfold `eq3`:                                                            R1
       checkpoint   ⊢ (ofBool (a == b)).not = TV.tt ↔ a ≠ b
     Split on the value of `a == b`, and keep the equation:                   R13
       checkpoint   h : (a == b) = false ⊢ (ofBool false).not = TV.tt ↔ a ≠ b
                    h : (a == b) = true ⊢ (ofBool true).not = TV.tt ↔ a ≠ b
     In both goals, compute and use `h`:                                      R14
  1. Induct on S (here a list of integers):                                   R4
  2. Empty S:
       checkpoint   ⊢ notIn3 (some a) (List.map some []) = TV.tt ↔ a ∉ []
     Both sides compute to "true". Unfold `notIn3`, `in3` and `TV.not`:       R14
  3. S is `b :: S`: rewrite both sides until they are the same.
     Left side: bring `::` to the outside, then `notIn3_cons`, `not_eq3`, `ih`:   R15 → R16
       checkpoint   ⊢ a ≠ b ∧ a ∉ S ↔ a ∉ b :: S
     Right side: what `∉ b :: S` means:                                       R8, R16
-/
theorem not_eq3 (a b : ℤ) : TV.not (eq3 (some a) (some b)) = .tt ↔ a ≠ b := by
  simp only [eq3]
  cases h : a == b <;> simp_all [ofBool, TV.not]

-- BEGIN SPEC
theorem not_in_iff (a : ℤ) (S : List ℤ) :
    notIn3 (some a) (S.map some) = .tt ↔ a ∉ S :=
-- END SPEC
  by
    induction S with
    | nil => simp [notIn3, in3, TV.not]
    | cons b S ih => rw [List.map_cons, notIn3_cons, not_eq3, ih, List.mem_cons, not_or]

end M242

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. `NOT (p OR q)` is `tt` only if both `NOT p` and `NOT q` are. So one row `s` of S with
    `NOT (x = s)` unknown is enough to spoil the whole answer. Prove this for one row (R1–R3), then
    for the list by induction (R4).
H2. `notIn3_cons`: unfold (R1), split both truth values (R2), `decide` (R3). `notIn3_ne_tt`: induction
    on S; in the `cons` case `intro h`, `rw [notIn3_cons] at h` (R7), then ask where the NULL is (R8).
    `not_in_null`: R10, R11, R12, then the helper. `not_in_iff`: induction again, and in the `cons`
    case only `rw` (R15, R16) with `notIn3_cons`, `not_eq3`, `ih` and `List.mem_cons`.
H3. `simp only [notIn3, in3]`, then `cases eq3 x s <;> cases in3 x S <;> decide`. The NULL case of
    `notIn3_ne_tt`: `rcases List.mem_cons.mp hS with rfl | hS'`, then `cases x <;> cases h1`; the
    other case: `exact ih hS' h2`. `not_eq3`: `simp only [eq3]`, then
    `cases h : a == b <;> simp_all [ofBool, TV.not]`. The `nil` case of `not_in_iff`:
    `simp [notIn3, in3, TV.not]`; the `cons` case:
    `rw [List.map_cons, notIn3_cons, not_eq3, ih, List.mem_cons, not_or]`.
-/
