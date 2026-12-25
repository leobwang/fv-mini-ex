/- M295 | Huffman is optimal for three symbols | 10-15 min | Huffman coding, code tree, inductive type, rcases, List.Perm, List.Perm.length_eq, List.Perm.sum_eq, List.Perm.mem_iff, omega, mathlib
GOAL
  Three symbols occur `a ≤ b ≤ c` times. Huffman's algorithm merges the two rarest first, then adds the third.
  Prove that this is optimal: no binary code tree with leaves `a`, `b`, `c`, in any order, has a smaller `cost`,
  the length of the encoded message. (`l₁.Perm l₂` says that the list `l₂` is a rearrangement of `l₁`.)

GUIDE
  Entries R1–R8: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M295

-- BEGIN SPEC
-- A binary code tree with one symbol at each leaf. `leaf w` is a symbol that occurs `w` times (its weight).
-- The codeword of a symbol is the path from the root to its leaf, so its length is the depth of the leaf.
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

-- Huffman's tree for `a ≤ b ≤ c`: first merge `a` and `b`, then add `c`. Its leaves are `[a, b, c]`.
def huffman3 (a b c : ℕ) : WTree :=
  .node (.node (.leaf a) (.leaf b)) (.leaf c)
-- END SPEC

/- SKELETON · huffman3_optimal
  1. Before splitting `t`, read two equations off `h`:                      R1, R2
       hlen : (leaves t).length = [a, b, c].length
       hsum : (leaves t).sum = [a, b, c].sum
  2. Split `t` by shape: a leaf, or a node whose two subtrees are each
     a leaf or a node. This gives five goals:                               R3
  3. A leaf, or a node over two leaves, has too few leaves:                 R4 at hlen
  4. A leaf `w` beside a node with subtrees `r1` and `r2`:
       `w` is one of the three weights:                                     R5 → R6
       evaluate hsum, then both costs in the goal, then finish:             R4 at hsum, R7 → R8
       before R8:  hsum : w + ((leaves r1).sum + (leaves r2).sum) = a + (b + c)
                   hw : w = a ∨ w = b ∨ w = c
                   ⊢ a + b + (a + b) + c ≤ cost r1 + cost r2 + (…)
     Leave `r1` and `r2` unsplit: `cost r1` and `cost r2` are at least 0,
     and that is enough.
  5. A node beside a leaf `x` is the mirror image:                          as in step 4
  6. A node beside a node: every leaf has depth at least 2, so the bound
     holds without `hw`:                                                    R4 at hsum, R7 → R8
-/
-- BEGIN SPEC
theorem huffman3_optimal (t : WTree) (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c)
    (h : (leaves t).Perm [a, b, c]) : cost (huffman3 a b c) ≤ cost t :=
-- END SPEC
  by
    have hlen := h.length_eq
    have hsum := h.sum_eq
    rcases t with w | ⟨w | ⟨l1, l2⟩, x | ⟨r1, r2⟩⟩
    · simp [leaves] at hlen
    · simp [leaves] at hlen
    · -- WHY: without `hw`, `omega` must allow a weight larger than `c` at depth 1.
      have hw : w ∈ [a, b, c] := h.mem_iff.mp (by simp [leaves])
      simp [leaves] at hsum hw
      simp [huffman3, leaves, cost]
      omega
    · -- the mirror image: leaf `x` at depth 1
      have hw : x ∈ [a, b, c] := h.mem_iff.mp (by simp [leaves])
      simp [leaves] at hsum hw
      simp [huffman3, leaves, cost]
      omega
    · simp [leaves] at hsum
      simp [huffman3, leaves, cost]
      omega

end M295

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The cost counts each weight once per level of its depth. In a tree with three leaves, only one leaf can be
    at depth 1. Which weight would you like to have there?
H2. The length equation (R1) rules out the trees with one or two leaves (R4). In a leaf beside a node, the
    weight at depth 1 is a member of `[a, b, c]` (R5, R6), so it is at most `c`; every other leaf has depth at
    least 2, and the sum equation (R2) fixes the total of all weights.
H3. Split with `rcases t with w | ⟨w | ⟨l1, l2⟩, x | ⟨r1, r2⟩⟩`. If `x` is the weight at depth 1, the cost is at
    least `2 * (a + b + c) - x`, and `x ≤ c`. For the leaf `w`:
    `have hw : w ∈ [a, b, c] := h.mem_iff.mp (by simp [leaves])`, `simp [leaves] at hsum hw`,
    `simp [huffman3, leaves, cost]`, `omega`.
-/
