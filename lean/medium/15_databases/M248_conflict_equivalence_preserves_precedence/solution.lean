/- M248 | Conflict-equivalent schedules have the same precedence graph | 20 min | databases, transactions, schedule, precedence graph, conflict equivalence, ReflTransGen, cases, induction, or_congr, mathlib
GOAL
  A schedule `s` lists the operations that a database ran, in time order. An operation `a : Op T X`
  belongs to transaction `a.txn`, touches item `a.item`, and is a write when `a.isWrite` is true, else a
  read. `Conflict a b`: different transactions, same item, at least one write. `Edge s Ti Tj`, an edge of
  the precedence graph: an operation of `Ti` runs before a conflicting operation of `Tj`. `SwapStep s s'`:
  two neighbours of different transactions that do not conflict trade places. `s`, `s'` are
  conflict-equivalent when zero or more swaps lead from `s` to `s'`: `Relation.ReflTransGen SwapStep s s'`.
  `ConflictSerializable s`: some injective `rank : T → ℕ` increases along every edge. If the type `T` of possible
  transactions is finite, this says that `s` is conflict-equivalent to running them one by one, by increasing rank.
  Prove that one swap keeps every edge, that conflict-equivalent schedules therefore have the same
  precedence graph, and that one is conflict-serializable exactly when the other is.
BANNED: aesop, grind, try?

GUIDE
  Entries R1–R19: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M248

-- BEGIN SPEC
-- One read or write: which transaction (`T`), which item (`X`), and whether it is a write.
structure Op (T X : Type) where
  txn : T
  item : X
  isWrite : Bool

-- Different transactions, same item, at least one write.
def Conflict {T X : Type} (a b : Op T X) : Prop :=
  a.txn ≠ b.txn ∧ a.item = b.item ∧ (a.isWrite ∨ b.isWrite)

-- The precedence graph of a schedule (the head of the list runs first): an edge `Ti → Tj` means
-- some operation of `Ti` conflicts with a later operation of `Tj`.
def Edge {T X : Type} : List (Op T X) → T → T → Prop
  | [], _, _ => False
  | a :: s, Ti, Tj => (a.txn = Ti ∧ ∃ b ∈ s, Conflict a b ∧ b.txn = Tj) ∨ Edge s Ti Tj

-- `rank` is a serialization order for `s`: every edge goes from a smaller to a larger rank.
def SerializableBy {T X : Type} (rank : T → ℕ) (s : List (Op T X)) : Prop :=
  ∀ Ti Tj, Edge s Ti Tj → rank Ti < rank Tj

-- Some serialization order exists that gives no two transactions the same rank.
def ConflictSerializable {T X : Type} (s : List (Op T X)) : Prop :=
  ∃ rank : T → ℕ, Function.Injective rank ∧ SerializableBy rank s

-- One swap: the neighbours `a` and `b` trade places. `pre` ran before them and `post` after them
-- (`++` joins two lists). They belong to different transactions, so the order inside each
-- transaction never changes, and they do not conflict.
inductive SwapStep {T X : Type} : List (Op T X) → List (Op T X) → Prop
  | swap (pre post : List (Op T X)) (a b : Op T X) (hne : a.txn ≠ b.txn) (hab : ¬ Conflict a b) :
      SwapStep (pre ++ a :: b :: post) (pre ++ b :: a :: post)
-- END SPEC

/- SKELETON · swap_keeps_edges
  1. A swap has only one form. Replace `s` and `s'` by it:                      R1
       checkpoint   ⊢ Edge (pre ++ a :: b :: post) Ti Tj ↔ Edge (pre ++ b :: a :: post) Ti Tj
  2. `Edge` reads the list from the front, and `pre` is in the way:
     induction on `pre`                                                         R2
  3. `pre` empty. Here the swapped pair is at the front.
     a. The pair does not conflict in the other order either:                   R3 → R4 with R5
          hba : ¬ Conflict b a
     b. Compute both graphs, two operations deep:                               R6, R7
     c. "Some later operation" is the next one or one further on:               R8
     d. The next one is the other half of the pair. It gives no edge:           R9 with hab, hba
          checkpoint   ⊢ A ∨ B ∨ C ↔ B ∨ A ∨ C, where `A` holds the edges that start at `a`,
                       `B` those that start at `b`, and `C` is `Edge post Ti Tj`
     e. Close it:                                                               R10
  4. `pre` is `c :: pre`. The first operation `c` stays where it is.
     a. Compute both graphs, one operation deep:                                R6, R7
     b. The edges that start later are the induction hypothesis:                R11
          checkpoint   ⊢ (c.txn = Ti ∧ ∃ b_1 ∈ pre ++ a :: b :: post, Conflict c b_1 ∧ b_1.txn = Tj) ↔
                         c.txn = Ti ∧ ∃ b_1 ∈ pre ++ b :: a :: post, Conflict c b_1 ∧ b_1.txn = Tj
     c. The two sides differ only in the list. Prove that the lists have the
        same members, then rewrite with that:                                   R12 → R13 → R14
          hmem : ∀ x, x ∈ pre ++ a :: b :: post ↔ x ∈ pre ++ b :: a :: post
-/
-- BEGIN SPEC
theorem swap_keeps_edges {T X : Type} {s s' : List (Op T X)} (h : SwapStep s s') (Ti Tj : T) :
    Edge s Ti Tj ↔ Edge s' Ti Tj :=
-- END SPEC
  by
    cases h with
    | swap pre post a b hne hab =>
      induction pre with
      | nil =>
        have hba : ¬ Conflict b a := by
          rintro ⟨htxn, hitem, hw⟩
          exact hab ⟨htxn.symm, hitem.symm, hw.symm⟩
        simp only [List.nil_append, Edge, List.exists_mem_cons_iff]
        simp only [hab, hba, false_and, false_or]
        exact or_left_comm
      | cons c pre ih =>
        have hmem : ∀ x, x ∈ pre ++ a :: b :: post ↔ x ∈ pre ++ b :: a :: post := by
          intro x
          simp only [List.mem_append, List.mem_cons]
          tauto
        simp only [List.cons_append, Edge]
        refine or_congr ?_ ih
        simp only [hmem]

/- SKELETON · same_precedence_graph
  1. Induction on the chain of swaps `h`:                                       R15
  2. No swap: both sides are the same graph, `rfl`
  3. One more swap at the end:
       checkpoint   hstep : SwapStep b✝ c✝, ih : Edge s Ti Tj ↔ Edge b✝ Ti Tj ⊢ Edge s Ti Tj ↔ Edge c✝ Ti Tj
     chain `ih` with the previous theorem, applied to `hstep`:                  R16
-/
-- BEGIN SPEC
theorem same_precedence_graph {T X : Type} {s s' : List (Op T X)}
    (h : Relation.ReflTransGen SwapStep s s') (Ti Tj : T) : Edge s Ti Tj ↔ Edge s' Ti Tj :=
-- END SPEC
  by
    induction h with
    | refl => rfl
    | tail _ hstep ih => exact ih.trans (swap_keeps_edges hstep Ti Tj)

/- SKELETON · same_serializability
  1. `constructor` gives one goal per direction.
  2. In each direction, the order that works for one schedule works for the other.
     Take the hypothesis apart, then reuse `rank` with `refine ⟨_, _, ?_⟩`:     R17
       checkpoint   hrank : SerializableBy rank s ⊢ SerializableBy rank s'
  3. Name an edge of the second schedule:                                       R18
       checkpoint   hij : Edge s' Ti Tj ⊢ rank Ti < rank Tj
  4. Carry the edge over to the first schedule with `same_precedence_graph h Ti Tj`, then
     use `hrank`:                                                               R19 → R18
-/
-- BEGIN SPEC
theorem same_serializability {T X : Type} {s s' : List (Op T X)}
    (h : Relation.ReflTransGen SwapStep s s') : ConflictSerializable s ↔ ConflictSerializable s' :=
-- END SPEC
  by
    constructor
    · rintro ⟨rank, hinj, hrank⟩
      refine ⟨rank, hinj, ?_⟩
      intro Ti Tj hij
      exact hrank Ti Tj ((same_precedence_graph h Ti Tj).mpr hij)
    · rintro ⟨rank, hinj, hrank⟩
      refine ⟨rank, hinj, ?_⟩
      intro Ti Tj hij
      exact hrank Ti Tj ((same_precedence_graph h Ti Tj).mp hij)

end M248

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Only the operations `a` and `b` move, and only relative to each other. Every other pair of
    operations keeps its order. So the pair itself is the only possible source of a new or a lost edge,
    and it gives none, because it does not conflict. The proof is this remark, made once for an empty
    `pre` and carried past each operation of `pre` by induction.
H2. `swap_keeps_edges`: `cases h` (R1), induction on `pre` (R2). Empty: prove `hba` (R3, R4, R5), unfold
    (R6, R7), split off the next operation (R8), delete the false parts (R9), reorder (R10). Cons: unfold
    (R6, R7), split the `∨` against `ih` (R11), and rewrite the membership (R12, R13, R14).
    `same_precedence_graph`: induction on `h` (R15), where the last swap is the previous theorem.
    `same_serializability`: the same `rank` works on both sides (R17).
H3. Empty: `simp only [List.nil_append, Edge, List.exists_mem_cons_iff]`, then
    `simp only [hab, hba, false_and, false_or]`, then `exact or_left_comm`.
    Cons: `simp only [List.cons_append, Edge]`, then `refine or_congr ?_ ih`, then `simp only [hmem]`.
    Chain: `exact ih.trans (swap_keeps_edges hstep Ti Tj)`.
    Last theorem, first direction: `exact hrank Ti Tj ((same_precedence_graph h Ti Tj).mpr hij)`.
-/
