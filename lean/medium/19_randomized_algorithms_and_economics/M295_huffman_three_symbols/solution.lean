/- M295 | Huffman is optimal for three symbols | 15-20 min | Huffman coding, code tree, inductive type, induction, rcases, List.Perm, Perm.length_eq, Perm.sum_eq, Perm.mem_iff, omega, mathlib
GOAL
  A binary code tree (`WTree`) has one symbol at each leaf; `leaf w` holds a symbol of weight `w : ℕ` (how
  often it occurs). A symbol's codeword is the path from the root to its leaf, so its length is the leaf's
  depth. `leaves t` lists the weights from left to right. `cost t` is the length of the encoded message, the
  sum of weight × depth: joining `l` and `r` under a new root makes every leaf one step deeper.
  For three symbols with weights `a ≤ b ≤ c`, Huffman's algorithm merges the two lightest, `a` and `b`, and
  then adds `c`. Prove that this tree costs `2a + 2b + c`, and that no tree with these three weights at its
  leaves, in any order (`List.Perm` = "is a rearrangement of"), costs less.

GUIDE
  Entries R1–R13: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M295

-- BEGIN SPEC
inductive WTree where
  | leaf (w : ℕ)
  | node (l r : WTree)

-- The weights at the leaves, from left to right.
def leaves : WTree → List ℕ
  | .leaf w => [w]
  | .node l r => leaves l ++ leaves r

-- The sum of weight × depth: under a new root, every leaf of `l` and `r` moves one step down.
def cost : WTree → ℕ
  | .leaf _ => 0
  | .node l r => cost l + cost r + (leaves l).sum + (leaves r).sum
-- END SPEC

/- SKELETON · huffman3_attains
  1. Split the `∧`:                                                         constructor
  2. The leaves: evaluate `leaves` on the tree:                             R1, R2
  3. The cost: evaluate `cost` and `leaves`, then finish the arithmetic:    R2 → R3
-/
-- BEGIN SPEC
theorem huffman3_attains (a b c : ℕ) :
    leaves (.node (.node (.leaf a) (.leaf b)) (.leaf c)) = [a, b, c] ∧
      cost (.node (.node (.leaf a) (.leaf b)) (.leaf c)) = 2 * a + 2 * b + c :=
-- END SPEC
  by
    constructor
    · simp [leaves]
    · simp [leaves, cost]
      omega

/- SKELETON · huffman3_optimal
  1. Every tree has at least one leaf. Prove this first, for all trees:     R4 → R5
       pos : ∀ s : WTree, 1 ≤ (leaves s).length
       case leaf: R2.   case node: R1 → R6 → R3
  2. Before splitting `t`, read two equations off `h`:                      R7, R8
       hlen : (leaves t).length = [a, b, c].length
       hsum : (leaves t).sum = [a, b, c].sum
  3. Split `t` by shape: a leaf, or a node whose two subtrees are each
     a leaf or a node. This gives five goals:                               R9
  4. A leaf, or a node over two leaves, has too few leaves:                 R10 at hlen
  5. A node over two nodes has too many. Use `pos` on the four subtrees:    R11, R10 at hlen → R3
       before R3:  hlen : (leaves l1).length + ((leaves l2).length + (…)) = 3
  6. A leaf `w` beside a node. Split that node's left subtree, then its
     right one (R9). If one of them is a node, there are too many leaves:   as in step 5
     If both are leaves, `y` and `z`, the tree has the right shape:
       `w` is one of the three weights:                                     R12 → R13
       evaluate hsum and the cost in the goal, then finish:                 R10 at hsum, R2 → R3
       before R3:  hsum : w + (y + z) = a + (b + c)
                   hw : w = a ∨ w = b ∨ w = c
                   ⊢ 2 * a + 2 * b + c ≤ y + z + w + (y + z)
  7. A node beside a leaf is the mirror image:                              as in step 6
-/
-- BEGIN SPEC
theorem huffman3_optimal (t : WTree) (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c)
    (h : (leaves t).Perm [a, b, c]) : 2 * a + 2 * b + c ≤ cost t :=
-- END SPEC
  by
    -- WHY: without `pos`, `omega` must allow subtrees with 0 leaves, and the deep shapes stay possible.
    have pos : ∀ s : WTree, 1 ≤ (leaves s).length := by
      intro s
      induction s with
      | leaf w => simp [leaves]
      | node l r ihl ihr =>
        simp only [leaves]
        rw [List.length_append]
        omega
    have hlen := h.length_eq
    have hsum := h.sum_eq
    rcases t with w | ⟨w | ⟨l1, l2⟩, x | ⟨r1, r2⟩⟩
    · simp [leaves] at hlen
    · simp [leaves] at hlen
    · -- leaf `w` at depth 1, the other two leaves below the right subtree
      rcases r1 with y | ⟨s, u⟩
      · rcases r2 with z | ⟨s, u⟩
        · have hw : w ∈ [a, b, c] := h.mem_iff.mp (by simp [leaves])
          simp [leaves] at hsum hw
          simp [leaves, cost]
          omega
        · have h1 := pos s
          have h2 := pos u
          simp [leaves] at hlen
          omega
      · have h1 := pos s
        have h2 := pos u
        have h3 := pos r2
        simp [leaves] at hlen
        omega
    · -- the mirror image: leaf `x` at depth 1
      rcases l1 with y | ⟨s, u⟩
      · rcases l2 with z | ⟨s, u⟩
        · have hw : x ∈ [a, b, c] := h.mem_iff.mp (by simp [leaves])
          simp [leaves] at hsum hw
          simp [leaves, cost]
          omega
        · have h1 := pos s
          have h2 := pos u
          simp [leaves] at hlen
          omega
      · have h1 := pos s
        have h2 := pos u
        have h3 := pos l2
        simp [leaves] at hlen
        omega
    · have h1 := pos l1
      have h2 := pos l2
      have h3 := pos r1
      have h4 := pos r2
      simp [leaves] at hlen
      omega

end M295

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. How many shapes does a binary tree with exactly three leaves have? In each of them one leaf is at depth 1
    and two are at depth 2. Which weight would you like to have at depth 1?
H2. With `pos` (R4, R5) and the length equation (R7), every other shape is contradictory (R10, R11, R3). In
    the two real shapes, the weight at depth 1 is a member of `[a, b, c]` (R12, R13), so it is at most `c`,
    and the sum equation (R8) fixes the total of all three weights.
H3. Split with `rcases t with w | ⟨w | ⟨l1, l2⟩, x | ⟨r1, r2⟩⟩`. If `x` is the weight at depth 1, the cost is
    `2 * (a + b + c) - x`, and `x ≤ c`. For the leaf `w`:
    `have hw : w ∈ [a, b, c] := h.mem_iff.mp (by simp [leaves])`, `simp [leaves] at hsum hw`,
    `simp [leaves, cost]`, `omega`.
-/
