/- E143 | Cascaded selections merge into one | 2-3 min | relational algebra, inductive family, Set.ext, simp only, Bool.and_eq_true, tauto, mathlib
GOAL
  A tuple of arity `n` is a function `Tuple n := Fin n → ℕ` (column number ↦ value). `RA n` is the syntax
  of relational-algebra queries whose answers have arity `n`; `evalSet D q` is the set of tuples that query
  `q` returns on the database `D` (`D n r` is the relation of arity `n` named `r`). The selection `.sel p q`,
  written σ_p(q), keeps the tuples `t` of `q` with `p t = true`. Prove that two selections in a row are one
  selection with the conjunction of the conditions: σ_p(σ_p'(q)) = σ_{p ∧ p'}(q), on every database.

GUIDE
  Entries R1–R5: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace E143

-- BEGIN SPEC
-- A row with `n` columns: column number ↦ value.
abbrev Tuple (n : ℕ) : Type := Fin n → ℕ

-- Query syntax. `RA n`: queries whose answers have `n` columns.
inductive RA : ℕ → Type
  | rel (name n : ℕ) : RA n
  | sel {n : ℕ} (p : Tuple n → Bool) (q : RA n) : RA n
  | proj {n m : ℕ} (f : Fin m → Fin n) (q : RA n) : RA m
  | prod {n m : ℕ} (q₁ : RA n) (q₂ : RA m) : RA (n + m)
  | union {n : ℕ} (q₁ q₂ : RA n) : RA n
  | diff {n : ℕ} (q₁ q₂ : RA n) : RA n

-- A database: `D n r` is the relation of arity `n` named `r`.
abbrev SetDB : Type := (n : ℕ) → ℕ → Set (Tuple n)

-- The answer of a query, as a set of tuples (no duplicates).
def evalSet (D : SetDB) : {n : ℕ} → RA n → Set (Tuple n)
  | _, .rel r n => D n r
  | _, .sel p q => {t | t ∈ evalSet D q ∧ p t = true}
  | _, .proj f q => (fun t => t ∘ f) '' evalSet D q
  | _, .prod q₁ q₂ => {t | ∃ u ∈ evalSet D q₁, ∃ v ∈ evalSet D q₂, t = Fin.append u v}
  | _, .union q₁ q₂ => evalSet D q₁ ∪ evalSet D q₂
  | _, .diff q₁ q₂ => evalSet D q₁ \ evalSet D q₂
-- END SPEC

/- SKELETON · selection_cascade
  1. Equation between sets → `↔` about one tuple `t`:                              R1
  2. Replace each `evalSet D (.sel …)` by the set it is defined to be:              R2
  3. Membership in `{t | …}` → the condition itself:                               R3
  4. The Boolean `&&` → the proposition `∧`:                                       R4
       now: (t ∈ evalSet D q ∧ p' t = true) ∧ p t = true ↔
              t ∈ evalSet D q ∧ p t = true ∧ p' t = true
  5. The two sides have the same three parts, grouped and ordered differently:     R5
-/
-- BEGIN SPEC
theorem selection_cascade (D : SetDB) {n : ℕ} (q : RA n) (p p' : Tuple n → Bool) :
    evalSet D (.sel p (.sel p' q)) = evalSet D (.sel (fun t => p t && p' t) q) :=
-- END SPEC
  by
    ext t
    simp only [evalSet, Set.mem_setOf_eq, Bool.and_eq_true]
    tauto

end E143

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Both sides are sets of tuples. Two sets are equal when they have the same members (R1), and `evalSet`
    says exactly when a tuple is a member of a selection (R2, R3).
H2. After `ext t`, one `simp only` call can take the definition (R2) and both lemmas (R3, R4). What is left
    has only `∧` and `↔` between three facts about `t`, so it is pure propositional logic (R5).
H3. `simp only [evalSet, Set.mem_setOf_eq, Bool.and_eq_true]` after `ext t`; then `tauto`.
-/
