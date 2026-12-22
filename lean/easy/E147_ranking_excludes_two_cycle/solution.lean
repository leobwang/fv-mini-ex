/- E147 | A serialization order rules out 2-cycles | 2-3 min | databases, transactions, schedule, precedence graph, structure, obtain, refine, Ne.symm, Eq.symm, Or.symm, rintro, omega, mathlib
GOAL
  A schedule `s` is the list of reads and writes that a database ran, in time order. An operation
  `a : Op T X` belongs to transaction `a.txn : T`, touches item `a.item : X`, and is a write when
  `a.isWrite` is true. Operations of two different transactions on the same item conflict when at
  least one writes: `Conflict a b`. The precedence graph has an edge `Ti → Tj`, written `Edge s Ti Tj`,
  when some operation of `Ti` comes before a conflicting operation of `Tj`. `SerializableBy rank s`
  says that `rank : T → ℕ` puts `Ti` before `Tj` for every edge `Ti → Tj`.
  Prove that conflict is symmetric, and that if some `rank` works, no two transactions have edges
  both ways.
  Background: a schedule is conflict-serializable when an injective `rank` works. For finitely many
  transactions this is the order form of the textbook definition, "conflict-equivalent to a serial
  schedule": the serial schedule runs the transactions by increasing rank.

GUIDE
  Entries R1–R8: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace E147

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
-- END SPEC

/- SKELETON · conflict_symm
  1. Take the hypothesis apart:                                             R1
       hne : a.txn ≠ b.txn,  hitem : a.item = b.item,
       hw : a.isWrite = true ∨ b.isWrite = true
  2. Split the goal `Conflict b a` into its three parts:                    R2
  3. Each part is one of the three facts, turned around:                    R3, R4, R5
-/
-- BEGIN SPEC
theorem conflict_symm {T X : Type} {a b : Op T X} (h : Conflict a b) : Conflict b a :=
-- END SPEC
  by
    obtain ⟨hne, hitem, hw⟩ := h
    refine ⟨?_, ?_, ?_⟩
    · exact hne.symm
    · exact hitem.symm
    · exact hw.symm

/- SKELETON · no_two_cycle
  1. Assume there is such a pair and name everything; the goal is `False`:  R6
       hij : Edge s Ti Tj,  hji : Edge s Tj Ti
  2. Apply `h` to each edge, to get two facts about ranks:                  R7 (twice)
       h₁ : rank Ti < rank Tj,  h₂ : rank Tj < rank Ti
  3. The two inequalities contradict each other:                            R8
-/
-- BEGIN SPEC
theorem no_two_cycle {T X : Type} {rank : T → ℕ} {s : List (Op T X)}
    (h : SerializableBy rank s) : ¬ ∃ Ti Tj, Edge s Ti Tj ∧ Edge s Tj Ti :=
-- END SPEC
  by
    rintro ⟨Ti, Tj, hij, hji⟩
    have h₁ := h Ti Tj hij
    have h₂ := h Tj Ti hji
    omega

end E147

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. You never need to look inside `Edge`. `Conflict` is three facts joined by `∧`, and
    `SerializableBy rank s` is a function: give it an edge, and it returns an inequality.
H2. `conflict_symm`: open `h` (R1), split the goal (R2), and flip each fact with `.symm` (R3–R5).
    `no_two_cycle`: `rintro` the pair and its two edges (R6), use `h` once per edge (R7), and let
    `omega` find the contradiction (R8).
H3. `conflict_symm`: after `obtain ⟨hne, hitem, hw⟩ := h`, the first part is `exact hne.symm`.
    `no_two_cycle`: after `rintro ⟨Ti, Tj, hij, hji⟩`, write `have h₁ := h Ti Tj hij`; the second
    edge goes the other way, so its transactions are given in the order `Tj Ti`.
-/
