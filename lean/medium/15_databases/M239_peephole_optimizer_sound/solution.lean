/- M239 | A peephole optimizer for relational algebra is sound | 15-20 min | relational algebra, indexed inductive family, smart constructors, Set.ext, Set.image_image, mathlib
GOAL
  A query `q : RA n` (relational algebra: tables, selection, projection, product, union, difference)
  returns a set of `n`-column tuples, `evalSet D q`, on the database `D`. The optimizer `opt` is
  "peephole": it looks only at two adjacent nodes of the query at a time. It merges stacked selections
  and stacked projections. Prove that it never changes a query's result.

BANNED: grind, try?

GUIDE
  Entries R1–R9: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M239

-- BEGIN SPEC
-- A row with `n` columns: column number ↦ value.
abbrev Tuple (n : ℕ) : Type := Fin n → ℕ

-- Query syntax. `RA n`: queries whose answers have `n` columns.
inductive RA : ℕ → Type
  -- the stored table called `name`, read with `n` columns
  | rel (name n : ℕ) : RA n
  -- keep the rows `t` with `p t = true`
  | sel {n : ℕ} (p : Tuple n → Bool) (q : RA n) : RA n
  -- choose columns: column `i` of the answer is column `f i` of `q`'s answer
  | proj {n m : ℕ} (f : Fin m → Fin n) (q : RA n) : RA m
  -- each row of `q₁` followed by each row of `q₂`
  | prod {n m : ℕ} (q₁ : RA n) (q₂ : RA m) : RA (n + m)
  -- rows of `q₁` or `q₂`; rows of `q₁` that are not in `q₂`
  | union {n : ℕ} (q₁ q₂ : RA n) : RA n
  | diff {n : ℕ} (q₁ q₂ : RA n) : RA n

-- A database: `D n r` is the relation of arity `n` named `r`.
abbrev SetDB : Type := (n : ℕ) → ℕ → Set (Tuple n)

-- The answer of a query, as a set of tuples (no duplicates).
-- `g '' S` is the set of all `g x` with `x ∈ S`; `t ∘ f` is the row `fun i => t (f i)`.
def evalSet (D : SetDB) : {n : ℕ} → RA n → Set (Tuple n)
  | _, .rel r n => D n r
  | _, .sel p q => {t | t ∈ evalSet D q ∧ p t = true}
  | _, .proj f q => (fun t => t ∘ f) '' evalSet D q
  | _, .prod q₁ q₂ => {t | ∃ u ∈ evalSet D q₁, ∃ v ∈ evalSet D q₂, t = Fin.append u v}
  | _, .union q₁ q₂ => evalSet D q₁ ∪ evalSet D q₂
  | _, .diff q₁ q₂ => evalSet D q₁ \ evalSet D q₂

-- Put a selection on top of a query; merge it with a selection that is already there.
def mkSel {n : ℕ} (p : Tuple n → Bool) : RA n → RA n
  | .sel p' q => .sel (fun t => p t && p' t) q
  | q => .sel p q

-- Put a projection on top of a query; merge it with a projection that is already there.
def mkProj {m n : ℕ} (f : Fin m → Fin n) : RA n → RA m
  | .proj g q => .proj (g ∘ f) q
  | q => .proj f q

-- Optimize bottom-up.
def opt : {n : ℕ} → RA n → RA n
  | _, .rel r n => .rel r n
  | _, .sel p q => mkSel p (opt q)
  | _, .proj f q => mkProj f (opt q)
  | _, .prod q₁ q₂ => .prod (opt q₁) (opt q₂)
  | _, .union q₁ q₂ => .union (opt q₁) (opt q₂)
  | _, .diff q₁ q₂ => .diff (opt q₁) (opt q₂)
-- END SPEC

theorem mkSel_sound (D : SetDB) {n : ℕ} (p : Tuple n → Bool) (q : RA n) :
    evalSet D (mkSel p q) = evalSet D (.sel p q) := by
  cases q with
  | sel p' q =>
    ext t
    simp only [mkSel, evalSet, Set.mem_setOf_eq, Bool.and_eq_true]
    tauto
  | _ => rfl

theorem mkProj_sound (D : SetDB) {m n : ℕ} (f : Fin m → Fin n) (q : RA n) :
    evalSet D (mkProj f q) = evalSet D (.proj f q) := by
  cases q with
  | proj g q =>
    simp only [mkProj, evalSet]
    rw [Set.image_image]
    rfl -- WHY: `(t ∘ g) ∘ f` and `t ∘ (g ∘ f)` are the same function by definition
  | _ => rfl

/- SKELETON · opt_sound
  0. HELPERS first: state and prove two lemmas above this theorem, outside the spec. Both are about
     an ARBITRARY query `q`, because in step 3 the subquery is `opt q`, whose shape is unknown.
       mkSel_sound  : evalSet D (mkSel p q)  = evalSet D (.sel p q)
       mkProj_sound : evalSet D (mkProj f q) = evalSet D (.proj f q)
     Their binders: `(D : SetDB)`, then those of `mkSel` or `mkProj` in the spec, then `(q : RA n)`.
     For each:
       one goal per constructor of `q`:                                        R1
       the constructors that are not merged: both sides compute alike:         R2
     The merged case of mkSel (`q` is `.sel p' q'`):
       equality of sets → membership of one row `t`:                           R3
       compute both sides to `∧` of three facts, then regroup:                 R4 → R5
     The merged case of mkProj (`q` is `.proj g q'`):
       compute both sides, two images in a row → one image, compare:           R4 → R6 → R2
  1. Induct on `q`, naming the IHs:                                            R7
  2. rel: `opt` leaves it alone:                                               R2
  3. sel, proj: `opt`'s equation, then the helper, then `evalSet`, then `ih`:  R8
  4. prod, union, diff: `opt`'s equation, then `evalSet`, then both IHs:       R9
-/
-- BEGIN SPEC
theorem opt_sound (D : SetDB) {n : ℕ} (q : RA n) : evalSet D (opt q) = evalSet D q :=
-- END SPEC
  by
    induction q with
    | rel r n => rfl
    -- WHY: `mkSel_sound` must hold for every query, because nothing is known about `opt q`
    | sel p q ih => simp only [opt, mkSel_sound, evalSet, ih]
    | proj f q ih => simp only [opt, mkProj_sound, evalSet, ih]
    | prod q₁ q₂ ih₁ ih₂ => simp only [opt, evalSet, ih₁, ih₂]
    | union q₁ q₂ ih₁ ih₂ => simp only [opt, evalSet, ih₁, ih₂]
    | diff q₁ q₂ ih₁ ih₂ => simp only [opt, evalSet, ih₁, ih₂]

end M239

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. `opt` changes a query only through `mkSel` and `mkProj`. Prove first that each of them keeps the
    result, for every subquery (R1), then do the induction on `q` (R7).
H2. Helpers: `cases q with` (R1), and `| _ => rfl` for the constructors that are not merged (R2).
    Merged selection: `ext t` (R3), `simp` with `mkSel` and `evalSet` (R4), `tauto` (R5). Merged
    projection: `simp only` with `mkProj` and `evalSet` (R4), `rw [Set.image_image]` (R6), `rfl` (R2).
    In the induction, rewrite with the helper before you unfold `evalSet` (R8).
H3. `theorem mkSel_sound (D : SetDB) {n : ℕ} (p : Tuple n → Bool) (q : RA n) :
        evalSet D (mkSel p q) = evalSet D (.sel p q)`, whose merged case is
    `| sel p' q => ext t; simp [mkSel, evalSet]; tauto`. In `opt_sound`:
    `| sel p q ih => simp only [opt, mkSel_sound, evalSet, ih]`.
-/
