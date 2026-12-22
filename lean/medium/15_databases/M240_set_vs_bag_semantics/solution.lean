/- M240 | What transfers from set semantics to bag semantics | 15-20 min | relational algebra, Multiset, bag semantics, induction, counterexample, count_filter, mathlib
GOAL
  Theory treats a table as a set of rows, SQL as a bag (`Multiset`), where a row can occur many times.
  A query `q : RA n` (relational algebra, answers with `n` columns) has both meanings: `evalSet` and
  `evalBag`. `supp D` forgets the multiplicities of the bag database `D`. Prove that
    1. on queries without `diff` ("positive" ones) both meanings return the same rows, up to copies;
    2. with `diff` (EXCEPT ALL) they do not;
    3. splitting `WHERE p₁ OR p₂` (two conditions) into `WHERE p₁` UNION ALL `WHERE p₂` is wrong for bags;
    4. that split is right when no row satisfies both conditions.

BANNED: aesop, grind, simp_all, try?, filter_add_filter, filter_add_not

GUIDE
  Entries R1–R21: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M240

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

-- A set database: `D n r` is the relation of arity `n` named `r`.
abbrev SetDB : Type := (n : ℕ) → ℕ → Set (Tuple n)

-- The answer of a query, as a set of tuples (no duplicates).
-- `g '' S` is the set of all `g x` with `x ∈ S`; `t ∘ f` is the row `fun i => t (f i)`;
-- `Fin.append u v` is the row `u` followed by the row `v`.
def evalSet (D : SetDB) : {n : ℕ} → RA n → Set (Tuple n)
  | _, .rel r n => D n r
  | _, .sel p q => {t | t ∈ evalSet D q ∧ p t = true}
  | _, .proj f q => (fun t => t ∘ f) '' evalSet D q
  | _, .prod q₁ q₂ => {t | ∃ u ∈ evalSet D q₁, ∃ v ∈ evalSet D q₂, t = Fin.append u v}
  | _, .union q₁ q₂ => evalSet D q₁ ∪ evalSet D q₂
  | _, .diff q₁ q₂ => evalSet D q₁ \ evalSet D q₂

-- A bag database: the same, but each relation may hold several copies of a row.
abbrev BagDB : Type := (n : ℕ) → ℕ → Multiset (Tuple n)

-- The answer of a query, as SQL computes it: a bag. No operation removes duplicates.
-- `A.bind g` is the sum of the bags `g u` over all copies `u` in `A`. `A + B` is UNION ALL.
-- `A - B` is EXCEPT ALL: each copy of a row in `B` removes one copy of it from `A`.
def evalBag (D : BagDB) : {n : ℕ} → RA n → Multiset (Tuple n)
  | _, .rel r n => D n r
  | _, .sel p q => (evalBag D q).filter (fun t => p t = true)
  | _, .proj f q => (evalBag D q).map (fun t => t ∘ f)
  | _, .prod q₁ q₂ => (evalBag D q₁).bind (fun u => (evalBag D q₂).map (fun v => Fin.append u v))
  | _, .union q₁ q₂ => evalBag D q₁ + evalBag D q₂
  | _, .diff q₁ q₂ => evalBag D q₁ - evalBag D q₂

-- The support of a bag database: every relation keeps its rows and forgets how many copies it has.
def supp (D : BagDB) : SetDB := fun n r => {t | t ∈ D n r}

-- `Positive q`: the query `q` contains no `diff`.
def Positive : {n : ℕ} → RA n → Prop
  | _, .rel _ _ => True
  | _, .sel _ q => Positive q
  | _, .proj _ q => Positive q
  | _, .prod q₁ q₂ => Positive q₁ ∧ Positive q₂
  | _, .union q₁ q₂ => Positive q₁ ∧ Positive q₂
  | _, .diff _ _ => False
-- END SPEC

/- SKELETON · positive_same_rows
  1. Induct on `q`, naming the IHs. Each IH asks for a proof that its subquery is positive:   R1
       sel:  ih : Positive q → ∀ (t : Tuple n✝), t ∈ evalBag D q ↔ t ∈ evalSet (supp D) q
  2. rel: both sides compute to `t ∈ D n r`:                                                  R3
  3. sel, union: compute both sides to `∧` or `∨` of memberships, then use the IHs:
       sel                                                                      R4, R5 → R2 → R9
       union                                                                    R4, R6 → R2 → R9
  4. proj, prod: the same, but the memberships end up under `∃`:
       proj                                                                     R4, R7 → R2 → R10
       prod                                                                     R4, R5, R7, R8
         ⊢ (∃ a ∈ evalBag D q₁, ∃ a_1 ∈ evalBag D q₂, Fin.append a a_1 = t) ↔
             ∃ u ∈ evalSet (supp D) q₁, ∃ v ∈ evalSet (supp D) q₂, t = Fin.append u v
       then the IHs, and turn the equation around                               R2 → R10 → R11
  5. diff: there is nothing to prove, because `diff` is not positive:                         R2
-/
-- BEGIN SPEC
theorem positive_same_rows (D : BagDB) {n : ℕ} (q : RA n) (hq : Positive q) (t : Tuple n) :
    t ∈ evalBag D q ↔ t ∈ evalSet (supp D) q :=
-- END SPEC
  by
    induction q with
    | rel r n => rfl
    | sel p q ih =>
      simp only [evalBag, evalSet, Multiset.mem_filter, Set.mem_setOf_eq]
      rw [ih hq]
    | proj f q ih =>
      simp only [evalBag, evalSet, Multiset.mem_map, Set.mem_image]
      -- WHY: not `rw`: the membership is about a row bound by `∃`
      simp only [ih hq]
    | prod q₁ q₂ ih₁ ih₂ =>
      simp only [evalBag, evalSet, Multiset.mem_bind, Multiset.mem_map, Set.mem_setOf_eq]
      -- WHY: `eq_comm` turns `t = Fin.append u v` around, to match the other side
      simp only [ih₁ hq.1, ih₂ hq.2, eq_comm]
    | union q₁ q₂ ih₁ ih₂ =>
      simp only [evalBag, evalSet, Multiset.mem_add, Set.mem_union]
      rw [ih₁ hq.1, ih₂ hq.2]
    | diff q₁ q₂ => exact hq.elim

/- SKELETON · except_all_differs
  0. On paper: find a small bag database, a query with `diff`, and a row that is in the bag answer
     but not in the set answer. EXCEPT ALL takes away single copies; set difference takes the row.
  1. Assume the claim for all databases, queries and rows:                                    R12
  2. Apply it to your three objects, `h1 : t ∈ evalBag D q ↔ t ∈ evalSet (supp D) q`:         R13
  3. Compute `h1`. One side is true and the other false, so `h1` becomes `False`:             R14
-/
-- BEGIN SPEC
theorem except_all_differs :
    ¬ ∀ (D : BagDB) (q : RA 1) (t : Tuple 1), (t ∈ evalBag D q ↔ t ∈ evalSet (supp D) q) :=
-- END SPEC
  by
    intro h
    -- WHY: {7, 7} EXCEPT ALL {7} still has a 7, but {7} \ {7} is empty
    have h1 := h (fun _ _ => {fun _ => 7}) (.diff (.union (.rel 0 1) (.rel 0 1)) (.rel 0 1))
      (fun _ => 7)
    simp [evalBag, evalSet, supp] at h1

/- SKELETON · or_split_fails
  0. On paper: which rows does the UNION ALL return more often than the OR? One table with one row
     is enough.
  1. Assume the claim, and apply it to your database, two conditions and a query:             R12, R13
  2. `h1` now equates two concrete bags. Let Lean count that they differ:                     R15
-/
-- BEGIN SPEC
theorem or_split_fails :
    ¬ ∀ (D : BagDB) (p₁ p₂ : Tuple 1 → Bool) (q : RA 1),
      evalBag D (.sel (fun t => p₁ t || p₂ t) q) = evalBag D (.union (.sel p₁ q) (.sel p₂ q)) :=
-- END SPEC
  by
    intro h
    -- WHY: the one stored row passes both conditions, so the UNION ALL returns it twice
    have h1 := h (fun _ _ => {fun _ => 7}) (fun _ => true) (fun _ => true) (.rel 0 1)
    exact absurd h1 (by decide)

/- SKELETON · or_split_exclusive
  1. Equality of bags → equal numbers of copies of one row `t`:                               R16
  2. Compute both sides to `if`s on `p₁ t = true` and `p₂ t = true`:                          R4, R17, R18
       ⊢ (if p₁ t = true ∨ p₂ t = true then Multiset.count t (evalBag D q) else 0) =
           (if p₁ t = true then Multiset.count t (evalBag D q) else 0) +
             if p₂ t = true then Multiset.count t (evalBag D q) else 0
  3. Four cases: `t` passes or fails each condition:                                          R19
  4. It passes both: impossible, by `hex`:                                                    R20
  5. The other three: decide the `if`s:                                                       R21
-/
-- BEGIN SPEC
theorem or_split_exclusive (D : BagDB) {n : ℕ} (p₁ p₂ : Tuple n → Bool)
    (hex : ∀ t, ¬ (p₁ t = true ∧ p₂ t = true)) (q : RA n) :
    evalBag D (.sel (fun t => p₁ t || p₂ t) q) = evalBag D (.union (.sel p₁ q) (.sel p₂ q)) :=
-- END SPEC
  by
    ext t
    simp only [evalBag, Multiset.count_add, Multiset.count_filter, Bool.or_eq_true]
    by_cases h1 : p₁ t = true <;> by_cases h2 : p₂ t = true
    · exact absurd ⟨h1, h2⟩ (hex t)
    all_goals simp [h1, h2]

end M240

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Part 1 is an induction on `q` (R1); feed each IH the positivity of its subquery (R2). Parts 2 and 3
    each need one concrete example. Part 2: a row that occurs twice in the left input of EXCEPT ALL.
    Part 3: a row that passes both conditions. Part 4 compares the number of copies of one row (R16).
H2. Part 1: in each case `simp only` with `evalBag`, `evalSet` and the two membership lemmas of the
    operation (R5–R8), then `rw` (R9) or, under `∃`, `simp only` (R10) with `ih hq`, or `ih₁ hq.1` and
    `ih₂ hq.2`. Part 2: a table that stores one row once is enough, if the query itself doubles the row
    before EXCEPT ALL takes one copy away. The bag answer then has one row, the set answer none.
    Part 3: the same table, and the simplest conditions that its row passes. Part 4: compute both sides
    to `if`s (R17, R18), then split on both conditions (R19).
H3. Part 1, last step of the prod case: `simp only [ih₁ hq.1, ih₂ hq.2, eq_comm]`.
    Part 2: the database `fun _ _ => {fun _ => 7}` and the query `(r UNION ALL r) EXCEPT ALL r`, which is
      `.diff (.union (.rel 0 1) (.rel 0 1)) (.rel 0 1)`.
    Part 3: the same database, the query `.rel 0 1`, and `fun _ => true` for both conditions.
    Part 4: `simp only [evalBag, Multiset.count_add, Multiset.count_filter, Bool.or_eq_true]` gives the
      `if`s; `hex t` is needed only in the first of the four cases.
-/
