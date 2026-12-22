/- M294 | Kraft's inequality for code trees | 10-15 min | inductive trees, induction, List.map, List.sum, ℚ, linarith, mathlib
GOAL
  A `CTree` is a binary prefix code: each path to a `leaf` is a code word (left = 0, right = 1). Words end
  only at leaves, so none is a prefix (initial part) of another. `kraftSum t` adds (1/2)^n over the word
  lengths n. Prove Kraft's inequality `kraftSum t ≤ 1`, with equality if `t` is full (no unused branch).
BANNED: grind, try?

GUIDE
  Entries R1–R14: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M294

-- BEGIN SPEC
/-- A code tree. `leaf` ends a code word, `empty` is a branch that no code word uses, and `node l r`
puts `l` below the bit 0 and `r` below the bit 1. -/
inductive CTree where
  | empty
  | leaf
  | node (l r : CTree)

/-- Lengths of the code words, from left to right. Each word of a subtree gets one bit longer. -/
def lengths : CTree → List ℕ
  | .empty => []
  | .leaf => [0]
  | .node l r => (lengths l ++ lengths r).map (· + 1)

/-- No `empty` occurs in the tree. -/
def Full : CTree → Prop
  | .empty => False
  | .leaf => True
  | .node l r => Full l ∧ Full r

/-- The sum of `(1 / 2) ^ n` over the lengths `n` of the code words, as a rational number. -/
def kraftSum (t : CTree) : ℚ := ((lengths t).map fun n => (1 / 2 : ℚ) ^ n).sum
-- END SPEC

/-- The Kraft sum of a tree is the average of the sums of its two subtrees. -/
theorem kraftSum_node (l r : CTree) :
    kraftSum (.node l r) = (kraftSum l + kraftSum r) / 2 := by
  -- WHY: `rw [pow_succ]` cannot rewrite under `fun n => …`, so the step is an equation of functions.
  have hf : (fun n => (1 / 2 : ℚ) ^ n) ∘ (· + 1) = fun n => (1 / 2 : ℚ) ^ n * (1 / 2) := by
    funext n
    rw [Function.comp_apply, pow_succ]
  unfold kraftSum
  rw [lengths, List.map_map, hf, List.sum_map_mul_right, List.map_append, List.sum_append]
  ring

/- SKELETON · kraft_le
  1. Above this theorem, state and prove a helper lemma. Both theorems use it.
       kraftSum_node (l r : CTree) : kraftSum (.node l r) = (kraftSum l + kraftSum r) / 2
     a. One more bit halves a word's term. As an equation between functions:
          hf : (fun n => (1 / 2 : ℚ) ^ n) ∘ (· + 1) = fun n => (1 / 2 : ℚ) ^ n * (1 / 2)
        proof:                                                              R1 → R2 → R3
     b. Open the definitions, then merge the two `map`s into one:           R4 → R5 → R6
          goal: (List.map ((fun n => (1 / 2) ^ n) ∘ fun x => x + 1) (lengths l ++ lengths r)).sum = (…)
     c. Use the fact, then pull the factor 1 / 2 out of the sum:            rw [hf], R7
     d. Split the sum over `++`, then finish the arithmetic:                R8 → R9 → R10
  2. Induction on the tree:                                                 R11
       `empty` and `leaf`: compute                                          R12
       `node`: rewrite with the helper, then use both induction hypotheses  R13
          goal before R13: (kraftSum l + kraftSum r) / 2 ≤ 1
-/
-- BEGIN SPEC
theorem kraft_le (t : CTree) : kraftSum t ≤ 1 :=
-- END SPEC
  by
  induction t with
  | empty => simp [kraftSum, lengths]
  | leaf => simp [kraftSum, lengths]
  | node l r ihl ihr =>
    rw [kraftSum_node]
    linarith

/- SKELETON · kraft_full
  1. Induction on the tree. `h` moves into the induction hypotheses:        R11
       `empty`: `h` is false                                                R14
       `leaf`: compute                                                      R12
       `node`: split `h` into one fact per subtree                          R14
               rewrite with the helper, then with each induction hypothesis
               applied to its fact                                          rw [ih h']
               finish the numbers                                           norm_num
          goal before `norm_num`: (1 + 1) / 2 = 1
-/
-- BEGIN SPEC
theorem kraft_full (t : CTree) (h : Full t) : kraftSum t = 1 :=
-- END SPEC
  by
  induction t with
  | empty => exact h.elim
  | leaf => simp [kraftSum, lengths]
  | node l r ihl ihr =>
    obtain ⟨hl, hr⟩ := h
    rw [kraftSum_node, ihl hl, ihr hr]
    norm_num

-- An unused branch leaves room for another code word, and the sum is below 1.
example : kraftSum (.node .leaf .empty) = 1 / 2 := by
  norm_num [kraftSum, lengths]

end M294

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Put two trees under a new root: every word gets one bit longer, so every term is halved. The Kraft
    sum of `node l r` is therefore the average of the two sums, and an average of numbers ≤ 1 is ≤ 1.
H2. Prove that average first, as the helper `kraftSum_node`. `rw [pow_succ]` (R3) cannot work inside
    `List.map (fun n => …)`, so prove the equation `hf` between functions first (R1–R3) and rewrite with
    it. Then R7 moves the 1/2 outside, and R8, R9 split the sum. Both theorems are then inductions
    (R11) whose `node` case uses `rw [kraftSum_node]`.
H3. `hf` is `funext n`, then R2 and R3. The chain for the rest of the helper, after `unfold kraftSum`:
      rw [lengths, List.map_map, hf, List.sum_map_mul_right, List.map_append, List.sum_append]
    Then `ring` finishes. In both `node` cases, `rw [kraftSum_node]` is the key step. For `kraft_full`,
    split `h` before you use `ihl` and `ihr`: each one needs its own half.
-/
