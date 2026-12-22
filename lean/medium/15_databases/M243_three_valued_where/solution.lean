/- M243 | Three-valued logic collapses to Boolean logic without NULLs | 15-20 min | SQL NULL, three-valued logic, WHERE, syntax and evaluation, structural induction, Option, cases on a compound term, List.filter_congr, mathlib
GOAL
  SQL model. A value is `Val = Option ℤ`, with `none` for NULL; a row `r : Row n` has `n` columns, and
  `r i` is the value in column `i`. A condition `c : Cond n` is built from `column = constant`,
  `IS NULL`, AND, OR and NOT. `eval3 c r` is SQL's answer, one of `TV = tt | ff | unk` (true, false,
  unknown). `eval2 c v` is an ordinary `Bool` evaluator on a row `v` of integers. `ofBool` turns a
  `Bool` into `tt` or `ff`. For a value `x : Val`, `x.getD 0` is the integer in `x`, or 0 if `x` is
  NULL. Prove:
  * on a row without NULLs, `eval3` gives the same answer as `eval2`;
  * so on a table without NULLs, WHERE (keep the rows whose condition is `tt`) can use `eval2`;
  * with NULLs, `c OR NOT c` is not always true, so `WHERE c OR NOT c` can drop rows;
  * De Morgan's law `NOT (p AND q) = NOT p OR NOT q` holds on every row, NULLs or not.

BANNED: aesop, grind, try?

GUIDE
  Entries R1–R13: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M243

-- BEGIN SPEC
-- SQL's three truth values: true, false, unknown.
inductive TV | tt | ff | unk
  deriving DecidableEq

def ofBool : Bool → TV
  | true => .tt
  | false => .ff

-- SQL's AND: false if either side is false, true only if both sides are true, otherwise unknown.
def TV.and : TV → TV → TV
  | .ff, _ => .ff
  | _, .ff => .ff
  | .tt, .tt => .tt
  | _, _ => .unk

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

-- A row with `n` columns: column number ↦ value.
abbrev Row (n : ℕ) : Type := Fin n → Val

-- The syntax of WHERE conditions on rows with `n` columns.
inductive Cond (n : ℕ) : Type
  -- column `i` = the constant `k`
  | eqC (i : Fin n) (k : ℤ)
  -- column `i` IS NULL
  | isNull (i : Fin n)
  | and (p q : Cond n)
  | or (p q : Cond n)
  | not (p : Cond n)

-- SQL's evaluation of a condition on a row. `IS NULL` is never unknown.
def eval3 {n : ℕ} : Cond n → Row n → TV
  | .eqC i k, r => eq3 (r i) (some k)
  | .isNull i, r => ofBool (r i).isNone
  | .and p q, r => (eval3 p r).and (eval3 q r)
  | .or p q, r => (eval3 p r).or (eval3 q r)
  | .not p, r => (eval3 p r).not

-- Ordinary Boolean evaluation on a row of integers. No column is NULL, so `IS NULL` is false.
def eval2 {n : ℕ} : Cond n → (Fin n → ℤ) → Bool
  | .eqC i k, v => v i == k
  | .isNull _, _ => false
  | .and p q, v => eval2 p v && eval2 q v
  | .or p q, v => eval2 p v || eval2 q v
  | .not p, v => !eval2 p v
-- END SPEC

theorem ofBool_and (a b : Bool) : (ofBool a).and (ofBool b) = ofBool (a && b) := by
  cases a <;> cases b <;> rfl

theorem ofBool_or (a b : Bool) : (ofBool a).or (ofBool b) = ofBool (a || b) := by
  cases a <;> cases b <;> rfl

theorem ofBool_not (a : Bool) : (ofBool a).not = ofBool (!a) := by
  cases a <;> rfl

/- SKELETON · eval3_collapse
  0. HELPERS first: `ofBool` carries each Boolean operation to SQL's. State and prove three lemmas
     above this theorem, outside the spec:
       ofBool_and (a b : Bool) : (ofBool a).and (ofBool b) = ofBool (a && b)
       ofBool_or  (a b : Bool) : (ofBool a).or (ofBool b) = ofBool (a || b)
       ofBool_not (a : Bool) : (ofBool a).not = ofBool (!a)
     They must hold for ARBITRARY `a` and `b`, because in step 3 these are `eval2 p …` and
     `eval2 q …` for arbitrary conditions `p` and `q`. Each is a finite table:     R6 → R5
  1. Induct on the condition `c`, naming the IHs:                                 R1
  2. eqC and isNull (no IH). Compute both sides first, then split on the value in
     column `i`, and keep the equation:                                           R2 → R3
       checkpoint (eqC)   ⊢ eq3 (r i) (some k) = ofBool (Option.getD (r i) 0 == k)
                          hr : r i = none ⊢ eq3 none (some k) = ofBool (none.getD 0 == k)
                          hr : r i = some a ⊢ eq3 (some a) (some k) = ofBool ((some a).getD 0 == k)
     NULL contradicts `h`; for an integer both sides compute to the same thing:   R4, R5
  3. and, or, not: compute both sides, use the IHs, then the helper:              R2 → R7 → R8
-/
-- BEGIN SPEC
theorem eval3_collapse {n : ℕ} (c : Cond n) (r : Row n) (h : ∀ i, r i ≠ none) :
    eval3 c r = ofBool (eval2 c (fun i => (r i).getD 0)) :=
-- END SPEC
  by
    induction c with
    | eqC i k =>
      simp only [eval3, eval2]
      -- WHY: `hr :` keeps the link to `r i`, which `h i` needs in the NULL case
      cases hr : r i with
      | none => exact absurd hr (h i)
      | some a => rfl
    | isNull i =>
      simp only [eval3, eval2]
      cases hr : r i with
      | none => exact absurd hr (h i)
      | some a => rfl
    | and p q ihp ihq =>
      simp only [eval3, eval2]
      rw [ihp, ihq, ofBool_and]
    | or p q ihp ihq =>
      simp only [eval3, eval2]
      rw [ihp, ihq, ofBool_or]
    | not p ih =>
      simp only [eval3, eval2]
      rw [ih, ofBool_not]

/- SKELETON · where_collapse
  1. Two filters of one list agree if the tests agree on its elements:            R9
  2. Take one row of the table:                                                   R10
     checkpoint   hr : r ∈ R ⊢ decide (eval3 c r = TV.tt) = eval2 c fun i => Option.getD (r i) 0
  3. Rewrite with `eval3_collapse`, giving it a proof that THIS row has no NULL:  R11
     checkpoint   ⊢ decide (ofBool (eval2 c fun i => Option.getD (r i) 0) = TV.tt) =
                      eval2 c fun i => Option.getD (r i) 0
  4. Only the value of `eval2 c (…)` matters now; it is a `Bool`, so try both:      R6 → R5
-/
-- BEGIN SPEC
theorem where_collapse {n : ℕ} (c : Cond n) (R : List (Row n)) (h : ∀ r ∈ R, ∀ i, r i ≠ none) :
    R.filter (fun r => eval3 c r = .tt) = R.filter (fun r => eval2 c (fun i => (r i).getD 0)) :=
-- END SPEC
  by
    apply List.filter_congr
    intro r hr
    rw [eval3_collapse c r (h r hr)]
    cases eval2 c (fun i => (r i).getD 0) <;> rfl

/- SKELETON · excluded_middle_fails
  1. Choose a condition and a one-column row on which it is unknown:              R12
  2. The rest has no variables:                                                   R13
-/
-- BEGIN SPEC
theorem excluded_middle_fails : ∃ (c : Cond 1) (r : Row 1), eval3 (.or c (.not c)) r ≠ .tt :=
-- END SPEC
  by
    refine ⟨.eqC 0 0, fun _ => none, ?_⟩
    decide

/- SKELETON · de_morgan
  1. Compute until only the truth values of `p` and `q` are left:                 R2
     checkpoint   ⊢ ((eval3 p r).and (eval3 q r)).not = (eval3 p r).not.or (eval3 q r).not
  2. Try all 3 × 3 of them; each case computes:                                   R6 → R5
-/
-- BEGIN SPEC
theorem de_morgan {n : ℕ} (p q : Cond n) (r : Row n) :
    eval3 (.not (.and p q)) r = eval3 (.or (.not p) (.not q)) r :=
-- END SPEC
  by
    simp only [eval3]
    cases eval3 p r <;> cases eval3 q r <;> rfl

end M243

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Without NULLs, `eval3` never leaves the two values `ofBool true` and `ofBool false`. So say first
    how `TV.and`, `TV.or` and `TV.not` act on values of the form `ofBool a` (R6 → R5), then induct on
    the condition (R1). Where can `unk` come from at all? That also gives the witness of the third
    theorem.
H2. `eval3_collapse`: in `eqC` and `isNull` unfold (R2) before you split `r i` with an equation (R3).
    In the other three cases rewrite with the IHs (R7), then with the helper (R8). `where_collapse`:
    R9, R10, then `eval3_collapse` applied to `h r hr` (R11), then split the `Bool` (R6).
H3. Helpers: `cases a <;> cases b <;> rfl`. Case `eqC i k`: `simp only [eval3, eval2]`, then
    `cases hr : r i with | none => exact absurd hr (h i) | some a => rfl`. Case `and p q ihp ihq`:
    `simp only [eval3, eval2]`, then `rw [ihp, ihq, ofBool_and]`. `where_collapse`:
    `apply List.filter_congr`, `intro r hr`, `rw [eval3_collapse c r (h r hr)]`, then
    `cases eval2 c (fun i => (r i).getD 0) <;> rfl`. Witness: `refine ⟨.eqC 0 0, fun _ => none, ?_⟩`.
    `de_morgan`: `simp only [eval3]`, then `cases eval3 p r <;> cases eval3 q r <;> rfl`.
-/
