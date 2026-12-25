/- H143 | A selection-pushdown pass is sound under bag semantics | 45-75 min | relational algebra, bag semantics, query optimizer, deep embedding, Option do-notation, Fin.append, Multiset.filter, induction, mathlib
GOAL
  Databases run selections (WHERE) early, so that joins see fewer rows. This is that optimizer pass.
  A query `q : RAp n` (tables, selection, projection, product, union, difference) returns a bag of
  `n`-column rows, `evalBag D q`, on the database `D`; a bag (`Multiset`) can hold a row many times.
  Conditions are syntax trees `p : Pred n`, so the optimizer can inspect which columns they mention.
  `push` moves each selection down: past other selections, into both sides of UNION ALL and EXCEPT ALL, and
  into the left side `q₁` of a product when the condition mentions only columns of `q₁`. It stops at tables,
  projections and all other products. Prove that `push` never changes a query's result, copies included.

GUIDE
  Entries R1–R20: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace H143

-- BEGIN SPEC
-- A row with `n` columns: column number ↦ value.
abbrev Tuple (n : ℕ) : Type := Fin n → ℕ

-- Condition syntax. `Pred n`: conditions on rows with `n` columns.
inductive Pred (n : ℕ) : Type
  -- always true
  | tt : Pred n
  -- column `i` equals column `j`; column `i` equals the constant `c`
  | eqCol (i j : Fin n) : Pred n
  | eqConst (i : Fin n) (c : ℕ) : Pred n
  | and (p₁ p₂ : Pred n) : Pred n
  | not (p : Pred n) : Pred n

-- Does the row `t` satisfy the condition?
def Pred.eval {n : ℕ} : Pred n → Tuple n → Bool
  | .tt, _ => true
  | .eqCol i j, t => t i == t j
  | .eqConst i c, t => t i == c
  | .and p₁ p₂, t => p₁.eval t && p₂.eval t
  | .not p, t => !p.eval t

-- Query syntax. `RAp n`: queries whose answers have `n` columns.
inductive RAp : ℕ → Type
  -- the stored table called `name`, read with `n` columns
  | rel (name n : ℕ) : RAp n
  -- keep the rows that satisfy `p`
  | sel {n : ℕ} (p : Pred n) (q : RAp n) : RAp n
  -- choose columns: column `i` of the answer is column `f i` of `q`'s answer
  | proj {n m : ℕ} (f : Fin m → Fin n) (q : RAp n) : RAp m
  -- each row of `q₁` followed by each row of `q₂`
  | prod {n m : ℕ} (q₁ : RAp n) (q₂ : RAp m) : RAp (n + m)
  -- UNION ALL; EXCEPT ALL
  | union {n : ℕ} (q₁ q₂ : RAp n) : RAp n
  | diff {n : ℕ} (q₁ q₂ : RAp n) : RAp n

-- A database: `D n r` is the table of arity `n` named `r`, a bag of rows (duplicates allowed).
abbrev BagDB : Type := (n : ℕ) → ℕ → Multiset (Tuple n)

-- The answer of a query, as a bag of rows. `t ∘ f` is the row `fun i => t (f i)`.
-- `A.bind g` puts together the bags `g a`, one for each copy of each `a` in `A` (an outer loop over `A`).
-- `Fin.append u v` is the row `u` followed by the row `v`.
-- `+` adds the numbers of copies (UNION ALL); `-` subtracts them, stopping at 0 (EXCEPT ALL).
def evalBag (D : BagDB) : {n : ℕ} → RAp n → Multiset (Tuple n)
  | _, .rel r n => D n r
  | _, .sel p q => (evalBag D q).filter (fun t => p.eval t = true)
  | _, .proj f q => (evalBag D q).map (fun t => t ∘ f)
  | _, .prod q₁ q₂ => (evalBag D q₁).bind (fun u => (evalBag D q₂).map (fun v => Fin.append u v))
  | _, .union q₁ q₂ => evalBag D q₁ + evalBag D q₂
  | _, .diff q₁ q₂ => evalBag D q₁ - evalBag D q₂

-- Column `i` of a row with `n + m` columns, as one of the first `n` columns; `none` if it is a later one.
def leftIdx? {n m : ℕ} (i : Fin (n + m)) : Option (Fin n) :=
  if h : i.val < n then some ⟨i.val, h⟩ else none

-- The same condition, read on the first `n` columns; `none` if it mentions a later column.
-- In a `do` block, `let x ← e` stops with `none` if `e` is `none`, and names the value `x` otherwise.
def Pred.left? {n m : ℕ} : Pred (n + m) → Option (Pred n)
  | .tt => some .tt
  | .eqCol i j => do
      let i' ← leftIdx? i
      let j' ← leftIdx? j
      return .eqCol i' j'
  | .eqConst i c => do
      let i' ← leftIdx? i
      return .eqConst i' c
  | .and p₁ p₂ => do
      let p₁' ← p₁.left?
      let p₂' ← p₂.left?
      return .and p₁' p₂'
  | .not p => do
      let p' ← p.left?
      return .not p'

-- Put the selection `p` on top of a query, then move it down as far as possible.
def pushSel : {n : ℕ} → Pred n → RAp n → RAp n
  | _, p, .sel p' q => .sel p' (pushSel p q)
  | _, p, .prod q₁ q₂ =>
      match p.left? with
      | some p' => .prod (pushSel p' q₁) q₂
      | none => .sel p (.prod q₁ q₂)
  | _, p, .union q₁ q₂ => .union (pushSel p q₁) (pushSel p q₂)
  | _, p, .diff q₁ q₂ => .diff (pushSel p q₁) (pushSel p q₂)
  | _, p, q => .sel p q

-- The pass: bottom-up, push every selection of the query down.
def push : {n : ℕ} → RAp n → RAp n
  | _, .rel r n => .rel r n
  | _, .sel p q => pushSel p (push q)
  | _, .proj f q => .proj f (push q)
  | _, .prod q₁ q₂ => .prod (push q₁) (push q₂)
  | _, .union q₁ q₂ => .union (push q₁) (push q₂)
  | _, .diff q₁ q₂ => .diff (push q₁) (push q₂)
-- END SPEC

/- SKELETON · leftIdx_sound   (milestone 1: used by milestone 2)
  A column found by `leftIdx?` holds the same value in the long row and in the left row.
  1. Unfold `leftIdx?` in `h`:                                                       R1
       h : (if h : ↑i < n then some ⟨↑i, h⟩ else none) = some i'
  2. One goal per branch of that `if`:                                               R2
       first goal   h✝ : ↑i < n, h : some ⟨↑i, h✝⟩ = some i'
       second goal  h : none = some i'
  3. First goal: name the unnamed fact `hlt`, let `h` replace `i'`, then use the
     library fact about the first `n` columns:                                       R2 → R3 → R4
       before R4    ⊢ Fin.append u v i = u ⟨↑i, hlt⟩
  4. Second goal: `h` is impossible:                                                 R3
-/
-- MILESTONE (optional: change or delete)
theorem leftIdx_sound {n m : ℕ} {i : Fin (n + m)} {i' : Fin n} (h : leftIdx? i = some i')
    (u : Tuple n) (v : Tuple m) : Fin.append u v i = u i' := by
  unfold leftIdx? at h
  split at h
  · rename_i hlt
    cases h
    -- WHY: `exact`, not `rw`: `i` is `Fin.castAdd m ⟨i.val, hlt⟩` by computation, not literally
    exact Fin.append_left u v ⟨i.val, hlt⟩
  · cases h

/- SKELETON · left?_sound   (milestone 2: used by milestone 4)
  If `p` can be read on the left columns as `p'`, both conditions give the same answer.
  1. Induct on `p`. The result `p'` is different for each part of `p`, so the IH must hold for
     every `p'`:                                                                     R5
       case not     ih : ∀ {p' : Pred n}, p.left? = some p' → p.eval (Fin.append u v) = p'.eval u
  2. tt: let `h` replace `p'`; then both sides compute to `true`:                    R3, rfl
  3. The other four cases go alike:
     a. Compute `left?` in `h`, then turn the `do` block into an `∃` for each `←`:   R6 → R7
          case eqCol
            h : ∃ a, leftIdx? i = some a ∧ ∃ a_1, leftIdx? j = some a_1 ∧ Pred.eqCol a a_1 = p'
     b. Take `h` apart; the last equation replaces `p'`:                             R8
     c. Compute `eval`, then use milestone 1 (columns) or the IH (parts of `p`):     R6 → R9
          eqCol, after `simp only [Pred.eval]`   ⊢ (Fin.append u v i == Fin.append u v j) = (u a == u b)
-/
-- MILESTONE (optional: change or delete)
theorem left?_sound {n m : ℕ} {p : Pred (n + m)} {p' : Pred n} (h : p.left? = some p')
    (u : Tuple n) (v : Tuple m) : p.eval (Fin.append u v) = p'.eval u := by
  induction p generalizing p' with
  | tt =>
    cases h
    rfl
  | eqCol i j =>
    simp only [Pred.left?, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    simp only [Pred.eval, leftIdx_sound ha, leftIdx_sound hb]
  | eqConst i c =>
    simp only [Pred.left?, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨a, ha, rfl⟩ := h
    simp only [Pred.eval, leftIdx_sound ha]
  | and p₁ p₂ ih₁ ih₂ =>
    simp only [Pred.left?, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    simp only [Pred.eval, ih₁ ha, ih₂ hb]
  | not p ih =>
    simp only [Pred.left?, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨a, ha, rfl⟩ := h
    simp only [Pred.eval, ih ha]

/- SKELETON · filter_prod_left   (milestone 3: used by milestone 4)
  A product is a nested loop: for each row `u` of `A`, all rows of `B`. If the condition depends only on
  `u`, test it before the inner loop starts. No queries here, only bags.
  1. Induct on the bag `A`: empty, or one more row `a`:                              R10
  2. empty: both sides compute to the empty bag:                                     rfl
  3. cons: the first round of the loop on the left, then the filter on each summand,
     then the IH on the second summand:                                              R11 → R12 → rw [ih]
       left side    Multiset.filter (fun t => p.eval t = true)
                        (Multiset.map (fun v => Fin.append a v) B) +
                      (Multiset.filter (fun u => p'.eval u = true) A).bind fun u => …
  4. First summand: move the filter inside the `map`, then use `hp` under the `fun`: R13 → R14
       left side    Multiset.map (fun v => Fin.append a v)
                      (Multiset.filter (fun x => p'.eval a = true) B) + …
     The condition no longer mentions the row `x` of `B`: it keeps all of `B` or nothing.
  5. Does `a` pass? In both cases let `simp` decide the filters:                     R15 → R16
-/
-- MILESTONE (optional: change or delete)
theorem filter_prod_left {n m : ℕ} {p : Pred (n + m)} {p' : Pred n}
    (hp : ∀ (u : Tuple n) (v : Tuple m), p.eval (Fin.append u v) = p'.eval u)
    (A : Multiset (Tuple n)) (B : Multiset (Tuple m)) :
    (A.bind (fun u => B.map (fun v => Fin.append u v))).filter (fun t => p.eval t = true) =
      (A.filter (fun u => p'.eval u = true)).bind (fun u => B.map (fun v => Fin.append u v)) := by
  induction A using Multiset.induction_on with
  | empty => rfl
  | cons a A ih =>
    rw [Multiset.cons_bind, Multiset.filter_add, ih, Multiset.filter_map]
    simp only [Function.comp_def, hp]
    by_cases h : p'.eval a = true
    · simp [h]
    · simp [h]

/- SKELETON · pushSel_sound   (milestone 4: used by the main theorem)
  Pushing `p` down gives the same bag as leaving it on top. `q` is ARBITRARY, because the main theorem
  needs this for `push q`, whose shape is unknown.
  1. Induct on `q`. In the prod case the pushed condition is `p'`, not `p`, so look at the IHs: they
     hold for every condition:                                                       R17
       case prod    ih₁ : ∀ (p : Pred n✝), evalBag D (pushSel p q₁) = evalBag D (RAp.sel p q₁)
  2. rel, proj: `pushSel` only puts `p` on top:                                      rfl
  3. sel, union, diff: compute, use the IHs, then one fact about `filter`:           R6 with R9
       case sel, before the fact
         ⊢ Multiset.filter (fun t => p'.eval t = true)
               (Multiset.filter (fun t => p.eval t = true) (evalBag D q)) =
             Multiset.filter (fun t => p.eval t = true)
               (Multiset.filter (fun t => p'.eval t = true) (evalBag D q))
       the fact: for sel R19, for union R12, for diff R20
  4. prod: compute `pushSel` only, then one goal per answer of `p.left?`:            R6 → R18
       some         h : p.left? = some p'
                      ⊢ evalBag D ((pushSel p' q₁).prod q₂) = evalBag D (RAp.sel p (q₁.prod q₂))
       none         both sides are the same term already:                            rfl
     In the `some` goal compute and use the first IH; what is left is milestone 3 for the bags of `q₁`
     and `q₂`. Milestone 2 supplies its hypothesis `hp`:                             R6 with R9 → rw
-/
-- MILESTONE (optional: change or delete)
theorem pushSel_sound (D : BagDB) {n : ℕ} (p : Pred n) (q : RAp n) :
    evalBag D (pushSel p q) = evalBag D (.sel p q) := by
  induction q with
  | sel p' q ih =>
    simp only [pushSel, evalBag, ih]
    rw [Multiset.filter_comm]
  | prod q₁ q₂ ih₁ ih₂ =>
    simp only [pushSel]
    split
    · next p' h =>
      simp only [evalBag, ih₁]
      rw [filter_prod_left (left?_sound h)]
    · rfl
  | union q₁ q₂ ih₁ ih₂ => simp only [pushSel, evalBag, ih₁, ih₂, Multiset.filter_add]
  | diff q₁ q₂ ih₁ ih₂ => simp only [pushSel, evalBag, ih₁, ih₂, Multiset.filter_sub]
  | _ => rfl

/- SKELETON · push_sound
  Prove milestones 1–4 first (4 needs 2 and 3, and 2 needs 1).
  1. Induct on `q`, naming the IHs:                                                  R17
       case sel     p : Pred n✝, q : RAp n✝, ih : evalBag D (push q) = evalBag D q
                      ⊢ evalBag D (push (RAp.sel p q)) = evalBag D (RAp.sel p q)
  2. rel: `push` leaves it alone:                                                    rfl
  3. sel: compute `push`, then milestone 4, and only then `evalBag` and the IH:      R6 → R9
       after `simp only [push]`   ⊢ evalBag D (pushSel p (push q)) = evalBag D (RAp.sel p q)
  4. proj, prod, union, diff: compute both functions, then the IHs:                  R6 → R9
-/
-- BEGIN SPEC
theorem push_sound (D : BagDB) {n : ℕ} (q : RAp n) : evalBag D (push q) = evalBag D q :=
-- END SPEC
  by
    induction q with
    | rel r n => rfl
    -- WHY: `pushSel_sound` holds for every query, so it applies to `push q` before `ih` is used
    | sel p q ih => simp only [push, pushSel_sound, evalBag, ih]
    | proj f q ih => simp only [push, evalBag, ih]
    | prod q₁ q₂ ih₁ ih₂ => simp only [push, evalBag, ih₁, ih₂]
    | union q₁ q₂ ih₁ ih₂ => simp only [push, evalBag, ih₁, ih₂]
    | diff q₁ q₂ ih₁ ih₂ => simp only [push, evalBag, ih₁, ih₂]

end H143

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Three separate concerns. Columns and conditions: a condition that mentions only left columns cannot see
    the right part of a row (milestones 1, 2). Bags: a test that ignores the inner loop can move in front
    of it (milestone 3). Queries: two inductions, the first for ONE selection and any query (milestone 4),
    the second for the whole pass.
H2. 1: `unfold leftIdx? at h` (R1), `split at h` (R2), `cases h` (R3), `Fin.append_left` (R4).
    2: `induction p generalizing p' with` (R5); then `simp only [Pred.left?, …] at h` with the four `Option`
    lemmas of R7, and `obtain` (R8).
    3: `induction A using Multiset.induction_on with` (R10); `cons_bind`, `filter_add`, `ih`, `filter_map`
    (R11–R13); `by_cases` on `p'.eval a = true` (R15).
    4: `induction q with` (R17), with `split` in the prod case (R18). 5: `induction q with` again.
H3. 1: `exact Fin.append_left u v ⟨i.val, hlt⟩`.
    2, case and: `obtain ⟨a, ha, b, hb, rfl⟩ := h`, then `simp only [Pred.eval, ih₁ ha, ih₂ hb]`.
    3, case cons: `rw [Multiset.cons_bind, Multiset.filter_add, ih, Multiset.filter_map]`,
      `simp only [Function.comp_def, hp]`, `by_cases h : p'.eval a = true <;> simp [h]`.
    4, case prod: `simp only [pushSel]`, `split`; first goal, after `next p' h =>`:
      `simp only [evalBag, ih₁]`, then `rw [filter_prod_left (left?_sound h)]`.
    5, case sel: `simp only [push, pushSel_sound, evalBag, ih]`.
-/
