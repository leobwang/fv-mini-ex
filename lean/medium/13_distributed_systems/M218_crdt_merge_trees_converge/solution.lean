/- M218 | State-based CRDTs: any merge pattern converges | 10-15 min | distributed, CRDT, convergence, SemilatticeSup, ⊔, inductive tree, structural induction, sup_le_iff, le_antisymm, List.mem_append, or_imp, forall_and, mathlib
GOAL
  A state-based CRDT (conflict-free replicated data type) is copied on several replicas. Replicas send
  each other whole states, and a replica combines two states `a`, `b` by the merge `a ⊔ b`, their least
  upper bound in an order `≤` on the type `α` of states (`[SemilatticeSup α]`: every two states have one).
  States travel through relays, so what a replica holds is a tree of merges `t : MTree α`: a `leaf x` is
  a state `x` that some replica sent, a `node l r` merges the results of `l` and `r`. `t.eval` is the
  state after all the merges, `t.leaves` the list of states that went in. Prove strong eventual
  consistency: if the same states went into `t₁` and `t₂`, then `t₁.eval = t₂.eval`, whatever the order,
  the nesting and the number of copies. So the network may reorder, regroup and duplicate messages.

GUIDE
  Entries R1–R13: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M218

-- BEGIN SPEC
-- How states reached one replica: a `leaf` is a state that was sent, a `node` is one merge.
inductive MTree (α : Type) where
  | leaf (x : α)
  | node (l r : MTree α)

-- The state the replica ends up with: every node merges its two sides with `⊔`.
def MTree.eval {α : Type} [SemilatticeSup α] : MTree α → α
  | .leaf x => x
  | .node l r => l.eval ⊔ r.eval

-- The states that went in, from left to right. A state delivered twice is listed twice.
def MTree.leaves {α : Type} : MTree α → List α
  | .leaf x => [x]
  | .node l r => l.leaves ++ r.leaves
-- END SPEC

-- MILESTONE (optional: change or delete)
/- SKELETON · eval_le_iff   (MILESTONE: prove it first; converge uses it four times)
  It says which states `c` are above the merged state: those above every state that went in.
  1. Induct on the tree `t`, naming the parts of each case:                 R1
  2. leaf y:    compute both functions:                                     R2
                  ⊢ y ≤ c ↔ ∀ x ∈ [y], x ≤ c
                the only member of `[y]` is `y`:                            R3 → R4
  3. node l r:  compute both functions:                                     R2
                  ⊢ l.eval ⊔ r.eval ≤ c ↔ ∀ x ∈ l.leaves ++ r.leaves, x ≤ c
                left side: split the bound on `⊔`, then use both induction
                hypotheses:                                                 R5 → R6
                  ⊢ ((∀ x ∈ l.leaves, x ≤ c) ∧ ∀ x ∈ r.leaves, x ≤ c) ↔ ∀ x ∈ l.leaves ++ r.leaves, x ≤ c
                right side: split the `∀` over `++` into the same two parts: R7 → R8 → R9
-/
theorem eval_le_iff {α : Type} [SemilatticeSup α] (t : MTree α) (c : α) :
    t.eval ≤ c ↔ ∀ x ∈ t.leaves, x ≤ c :=
  by
    induction t with
    | leaf y =>
      simp only [MTree.eval, MTree.leaves]
      simp only [List.mem_singleton]
      rw [forall_eq]
    | node l r ihl ihr =>
      simp only [MTree.eval, MTree.leaves]
      rw [sup_le_iff, ihl, ihr]
      simp only [List.mem_append, or_imp, forall_and]

/- SKELETON · converge
  No induction here: use the milestone.
  1. Replace the equation by two inequalities:                              R10
       Checkpoint:  first goal   ⊢ t₁.eval ≤ t₂.eval
                    second goal  ⊢ t₂.eval ≤ t₁.eval
  2. First goal. The milestone turns it into a bound on each leaf:          R6 with eval_le_iff
       ⊢ ∀ x ∈ t₁.leaves, x ≤ t₂.eval
     Fix one leaf, and move its membership to `t₂` with `h`:                R11 → R12
       hx : x ∈ t₂.leaves
       ⊢ x ≤ t₂.eval
     Every leaf of `t₂` is below `t₂.eval`: the milestone for `t₂`, with
     `t₂.eval` itself as the bound `c`:                                     R13
  3. Second goal: the same with `t₁` and `t₂` exchanged, so `h` is used
     from right to left.
-/
-- BEGIN SPEC
theorem converge {α : Type} [SemilatticeSup α] (t₁ t₂ : MTree α)
    (h : ∀ x, x ∈ t₁.leaves ↔ x ∈ t₂.leaves) : t₁.eval = t₂.eval :=
-- END SPEC
  by
    apply le_antisymm
    · rw [eval_le_iff]
      intro x hx
      rw [h x] at hx
      exact (eval_le_iff t₂ t₂.eval).mp le_rfl x hx
    · rw [eval_le_iff]
      intro x hx
      rw [← h x] at hx
      exact (eval_le_iff t₁ t₁.eval).mp le_rfl x hx

end M218

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The two trees can have completely different shapes, so induction on one of them says nothing about
    the other. Describe `t.eval` by something that depends only on which states are in `t.leaves`:
    what does it take for a state `c` to be above `t.eval`?
H2. Milestone: `induction t with` (R1). In the `node` case `sup_le_iff` (R5) splits the left side, and
    `List.mem_append`, `or_imp`, `forall_and` (R7–R9) split the right side the same way.
    `converge`: `le_antisymm` (R10), then the milestone on each inequality. What is left is that a
    leaf is below its own tree's `eval`: the milestone again, with `c := t.eval` and `le_rfl` (R13).
H3. `node` case: `simp only [MTree.eval, MTree.leaves]`, `rw [sup_le_iff, ihl, ihr]`, then
    `simp only [List.mem_append, or_imp, forall_and]`.
    `converge`, first goal: `rw [eval_le_iff]`, `intro x hx`, `rw [h x] at hx`, then
    `exact (eval_le_iff t₂ t₂.eval).mp le_rfl x hx`.
-/
