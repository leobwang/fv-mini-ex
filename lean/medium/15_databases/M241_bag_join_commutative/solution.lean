/- M241 | Bag join is commutative up to column order | 15-20 min | relational algebra, bag semantics, Multiset.bind, Fin.append, finAddFlip, Fin.addCases, mathlib
GOAL
  A query `q : RA n` (relational algebra: tables, selection, projection, product, union, difference)
  returns `evalBag D q` on the database `D`: a bag (`Multiset`) of rows with `n` columns. In a bag,
  as in SQL, a row can occur several times. `q₁.prod q₂` pairs every row `u` of `q₁` with every row `v`
  of `q₂` and returns `u` followed by `v`. A join is a selection over such a product.
  An optimizer wants to swap the two inputs of a join. Prove that this changes only the order of the
  columns: every row keeps its number of copies. First prove it for the product, then for the join.
  `finAddFlip : Fin (m + n) ≃ Fin (n + m)` is Mathlib's column swap. It sends column `j` of the first
  `m` columns to column `n + j`, and column `m + j` to column `j`. (`≃` is a bijection, used here as a
  function.)

GUIDE
  Entries R1–R12: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M241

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
  -- all copies from `q₁` and all copies from `q₂` (UNION ALL)
  | union {n : ℕ} (q₁ q₂ : RA n) : RA n
  -- the copies from `q₁`, less one for each copy from `q₂` (EXCEPT ALL)
  | diff {n : ℕ} (q₁ q₂ : RA n) : RA n

-- A database: `D n r` is the table of arity `n` named `r`, a bag of rows (duplicates allowed).
abbrev BagDB : Type := (n : ℕ) → ℕ → Multiset (Tuple n)

-- The answer of a query, as a bag of rows. `t ∘ f` is the row `fun i => t (f i)`.
-- `A.bind g` puts together the bags `g a`, one for each copy of each `a` in `A` (an outer loop over `A`).
-- `Fin.append u v` is the row `u` followed by the row `v`.
-- `+` adds the numbers of copies (UNION ALL); `-` subtracts them, stopping at 0 (EXCEPT ALL).
def evalBag (D : BagDB) : {n : ℕ} → RA n → Multiset (Tuple n)
  | _, .rel r n => D n r
  | _, .sel p q => (evalBag D q).filter (fun t => p t = true)
  | _, .proj f q => (evalBag D q).map (fun t => t ∘ f)
  | _, .prod q₁ q₂ => (evalBag D q₁).bind (fun u => (evalBag D q₂).map (fun v => Fin.append u v))
  | _, .union q₁ q₂ => evalBag D q₁ + evalBag D q₂
  | _, .diff q₁ q₂ => evalBag D q₁ - evalBag D q₂
-- END SPEC

/- SKELETON · bag_prod_comm
  0. HELPER first: state and prove this lemma above the theorem, outside the spec. It is about ANY
     two rows, because in step 3 the rows are variables bound by `fun`.
       append_flip {n m : ℕ} (u : Tuple n) (v : Tuple m) :
         Fin.append u v ∘ (finAddFlip : Fin (m + n) ≃ Fin (n + m)) = Fin.append v u
     Its proof:
       equality of rows → equality at one column `i`:                            R1
       `i` is one of the first `m` columns, or one of the last `n`:              R2
         first goal   ⊢ (Fin.append u v ∘ ⇑finAddFlip) (Fin.castAdd n j) = Fin.append v u (Fin.castAdd n j)
       in each goal: apply `∘`, move the column, look it up on both sides:       R3 → R4 → R5
  1. Compute both sides down to `bind` and `map`:                                R6
  2. Right side: move the outer `map` into the `bind`, then join the two `map`s: R7 → R8
       right side   (evalBag D q₁).bind fun a =>
                      Multiset.map ((fun t => t ∘ ⇑finAddFlip) ∘ fun v => Fin.append a v) (evalBag D q₂)
  3. Apply the outer `∘`, then use the helper under the `fun`s:                  R3 → R9
       right side   (evalBag D q₁).bind fun a => Multiset.map (fun x => Fin.append x a) (evalBag D q₂)
  4. The two sides are now the same two loops, nested in opposite orders:        R10
-/
theorem append_flip {n m : ℕ} (u : Tuple n) (v : Tuple m) :
    Fin.append u v ∘ (finAddFlip : Fin (m + n) ≃ Fin (n + m)) = Fin.append v u := by
  funext i
  induction i using Fin.addCases with
  | left j =>
    rw [Function.comp_apply, finAddFlip_apply_castAdd, Fin.append_right, Fin.append_left]
  | right j =>
    rw [Function.comp_apply, finAddFlip_apply_natAdd, Fin.append_left, Fin.append_right]

-- BEGIN SPEC
theorem bag_prod_comm (D : BagDB) {n m : ℕ} (q₁ : RA n) (q₂ : RA m) :
    evalBag D (.prod q₂ q₁) =
      evalBag D (.proj (finAddFlip : Fin (m + n) ≃ Fin (n + m)) (.prod q₁ q₂)) :=
-- END SPEC
  by
    simp only [evalBag]
    rw [Multiset.map_bind]
    simp only [Multiset.map_map, Function.comp_apply, append_flip]
    -- WHY `rw`: as a `simp` lemma, `bind_map_comm` would swap the two loops back and forth forever
    rw [Multiset.bind_map_comm]

/- SKELETON · bag_join_comm
  The join condition `θ` (theta) reads a row in the old column order (`q₁` first). On the left the
  rows have the new order, so the condition there first swaps the columns back.
  0. HELPER: swapping the columns twice changes nothing. Again for ANY row, above the theorem.
       flip_flip {n m : ℕ} (t : Tuple (n + m)) :
         (t ∘ (finAddFlip : Fin (m + n) ≃ Fin (n + m))) ∘
           (finAddFlip : Fin (n + m) ≃ Fin (m + n)) = t
     Its proof:
       go to one column, then split into the two blocks, as for `append_flip`:   R1 → R2
         first goal   ⊢ ((t ∘ ⇑finAddFlip) ∘ ⇑finAddFlip) (Fin.castAdd m j) = t (Fin.castAdd m j)
       in each goal: apply BOTH `∘`, then move the column twice:                 R3 twice → R4 twice
  1. Unfold ONE node, the `sel` on the left. Keep the products folded:           R11
       left side    Multiset.filter (fun t => θ (t ∘ ⇑finAddFlip) = true) (evalBag D (q₂.prod q₁))
  2. Use the first theorem on that product:                                      rw [bag_prod_comm]
  3. Unfold the `proj` on the left, then the `proj` and the `sel` on the right:  R11 three times
       left side    Multiset.filter (fun t => θ (t ∘ ⇑finAddFlip) = true)
                      (Multiset.map (fun t => t ∘ ⇑finAddFlip) (evalBag D (q₁.prod q₂)))
  4. Left side: filter first, then map, as on the right:                         R12
  5. Apply the outer `∘`, then use the helper inside the condition:              R3 → R9
-/
theorem flip_flip {n m : ℕ} (t : Tuple (n + m)) :
    (t ∘ (finAddFlip : Fin (m + n) ≃ Fin (n + m))) ∘
      (finAddFlip : Fin (n + m) ≃ Fin (m + n)) = t := by
  funext i
  induction i using Fin.addCases with
  | left j =>
    rw [Function.comp_apply, Function.comp_apply, finAddFlip_apply_castAdd, finAddFlip_apply_natAdd]
  | right j =>
    rw [Function.comp_apply, Function.comp_apply, finAddFlip_apply_natAdd, finAddFlip_apply_castAdd]

-- BEGIN SPEC
theorem bag_join_comm (D : BagDB) {n m : ℕ} (θ : Tuple (n + m) → Bool) (q₁ : RA n) (q₂ : RA m) :
    evalBag D (.sel (fun t => θ (t ∘ (finAddFlip : Fin (n + m) ≃ Fin (m + n)))) (.prod q₂ q₁)) =
      evalBag D (.proj (finAddFlip : Fin (m + n) ≃ Fin (n + m)) (.sel θ (.prod q₁ q₂))) :=
-- END SPEC
  by
    -- WHY `rw`, not `simp only`: it unfolds one node, so `bag_prod_comm` still finds a product
    rw [evalBag, bag_prod_comm, evalBag, evalBag, evalBag, Multiset.filter_map]
    simp only [Function.comp_apply, flip_flip]

end M241

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Separate the two concerns. What happens to ONE row when its columns are swapped is a fact about
    functions on `Fin` (R1–R5). What happens to the bag is a fact about nested loops (R7–R10).
    For the join, do not unfold the products: the first theorem already deals with them (R11).
H2. Product: `simp only [evalBag]` (R6), `Multiset.map_bind` (R7), `Multiset.map_map` (R8),
    `Function.comp_apply` (R3) with `append_flip` (R9), then `rw` with `Multiset.bind_map_comm` (R10).
    Join: unfold only the outer `sel` (R11), so that the first theorem can rewrite the product below it.
    Unfold the other nodes one at a time (R11), move the condition in front of the `map` (R12), and
    finish as in the product, with `flip_flip` as your lemma (R3, R9).
    `flip_flip` has two `∘` and two swaps, so R3 and R4 are each needed twice.
H3. `append_flip`: `funext i`, then `induction i using Fin.addCases with`, and in the first arm
    `| left j => rw [Function.comp_apply, finAddFlip_apply_castAdd, Fin.append_right, Fin.append_left]`.
    The other arm uses `finAddFlip_apply_natAdd` and the two `append` lemmas in the other order.
    Product, after `simp only [evalBag]`: `rw [Multiset.map_bind]`, then
    `simp only [Multiset.map_map, Function.comp_apply, append_flip]`, then `rw [Multiset.bind_map_comm]`.
    `flip_flip`: the same first two steps, then in the first arm
    `rw [Function.comp_apply, Function.comp_apply, finAddFlip_apply_castAdd, finAddFlip_apply_natAdd]`.
    The other arm uses the two `finAddFlip` lemmas in the other order.
    Join: `rw [evalBag, bag_prod_comm, evalBag, evalBag, evalBag, Multiset.filter_map]`, then
    `simp only [Function.comp_apply, flip_flip]`.
-/
