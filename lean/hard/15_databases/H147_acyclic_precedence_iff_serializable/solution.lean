/- H147 | Conflict-serializable iff the precedence graph is acyclic | 1-1.5 h | databases, transactions, precedence graph, serializability, lost update, Relation.TransGen, topological order, Finset.card_lt_card, Finset.ssubset_iff_of_subset, Fintype.equivFin, congrArg, Nat.mod_eq_of_lt, nlinarith, mathlib
GOAL
  A schedule `s` is the list of reads and writes that a database ran, in time order. An operation
  `a : Op T X` belongs to transaction `a.txn : T` and touches item `a.item : X`. Operations of two
  different transactions on the same item conflict when at least one writes: `Conflict a b`. The
  precedence graph has an edge `Ti → Tj`, written `Edge s Ti Tj`, when some operation of `Ti` comes
  before a conflicting operation of `Tj`. `ConflictSerializable s` says that the transactions can be
  numbered by an injective `rank : T → ℕ` (no two share a number) that increases along every edge. For
  finitely many transactions this is the order form of the textbook definition, "conflict-equivalent to a
  serial schedule": the serial schedule runs the transactions by increasing rank.
  `Relation.TransGen (Edge s) a b` says that a chain of one or more edges leads from `a` to `b`, so
  `Relation.TransGen (Edge s) t t` is a cycle through `t`. `[Fintype T]` says that `T` is finite.
  Prove the test that databases use: `s` is conflict-serializable exactly when its precedence graph has
  no cycle. Then reject the "lost update" schedule, where two transactions both read an item and then both
  write it, so the second write destroys the first one's update: its graph has a cycle, and therefore it
  is not conflict-serializable.

GUIDE
  Entries R1–R26: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace H147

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
-- END SPEC

/- THE PLAN
  → Ranks increase along every chain (milestone 1), so no chain returns to where it started.
  ← Without cycles, build a rank. The ancestors of `t` are the transactions with a chain to `t`. An edge
    `a → b` gives `b` more ancestors than `a` (milestones 2, 3). Two transactions may still have equally
    many, so break ties with a number of their own (milestones 4, 5).
-/

/- SKELETON · rank_mono_transGen   (milestone 1: used by `serializable_iff_acyclic`, direction →)
  1. Induct on the chain `hab`, one goal per way to build it:                            R1
       case single   hstep : Edge s a b✝ ⊢ rank a < rank b✝
       case tail     hstep : Edge s b✝ c✝, ih : rank a < rank b✝ ⊢ rank a < rank c✝
  2. In both cases `h` turns the edge `hstep` into an inequality:                        R2
  3. In case tail, join it to `ih`:                                                      R3
-/
-- MILESTONE (optional: change or delete)
theorem rank_mono_transGen {T X : Type} {rank : T → ℕ} {s : List (Op T X)}
    (h : SerializableBy rank s) {a b : T} (hab : Relation.TransGen (Edge s) a b) :
    rank a < rank b := by
  induction hab with
  | single hstep => exact h _ _ hstep
  | tail _ hstep ih =>
    have h₁ := h _ _ hstep
    exact ih.trans h₁

-- The ancestors of `t`: all `u` with a chain of edges from `u` to `t`. (`Finset.univ` is the set of all
-- transactions. `filter` needs to decide membership, and `open Classical` lets it do so for any property.)
-- Given for the milestones below (optional: change or delete).
open Classical in
noncomputable def anc {T X : Type} [Fintype T] (s : List (Op T X)) (t : T) : Finset T :=
  Finset.univ.filter (fun u => Relation.TransGen (Edge s) u t)

/- SKELETON · mem_anc   (milestone 2: used by `anc_card_lt`)
  1. Unfold the name `anc` and read off the membership; both sides are then the same:    R7
-/
-- MILESTONE (optional: change or delete)
theorem mem_anc {T X : Type} [Fintype T] (s : List (Op T X)) (u t : T) :
    u ∈ anc s t ↔ Relation.TransGen (Edge s) u t := by
  simp [anc]

/- SKELETON · anc_card_lt   (milestone 3: used by `serializable_iff_acyclic`, direction ←)
  1. First, as a fact: every ancestor of `a` is an ancestor of `b`.
       hsub : anc s a ⊆ anc s b
     a. Name an ancestor, and read both memberships with milestone 2:                    R8, R9
          checkpoint   hu : Relation.TransGen (Edge s) u a ⊢ Relation.TransGen (Edge s) u b
     b. Prolong the chain by the edge `hab`:                                             R5
  2. Fewer elements, because the subset is strict:                                       R10
       checkpoint   ⊢ anc s a ⊂ anc s b
  3. With `hsub`, strict means that `anc s b` has an element that `anc s a` lacks:       R11
       checkpoint   ⊢ ∃ x ∈ anc s b, x ∉ anc s a
  4. Which transaction can that be? Give it, and read each membership with
     milestone 2:                                                                        R12, rw
       in `anc s b`:       a chain of one edge                                           R4
       not in `anc s a`:   this is where `hac` is needed
-/
-- MILESTONE (optional: change or delete)
theorem anc_card_lt {T X : Type} [Fintype T] {s : List (Op T X)}
    (hac : ∀ t, ¬ Relation.TransGen (Edge s) t t) {a b : T} (hab : Edge s a b) :
    (anc s a).card < (anc s b).card := by
  have hsub : anc s a ⊆ anc s b := by
    intro u hu
    rw [mem_anc] at hu ⊢
    exact hu.tail hab
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset hsub]
  refine ⟨a, ?_, ?_⟩
  · rw [mem_anc]
    exact Relation.TransGen.single hab
  · rw [mem_anc]
    exact hac a

-- Break the ties of a count `c`. `Fintype.card T` is the size `n` of `T`, and `Fintype.equivFin T t` is
-- the number of `t` in a fixed list of `T`, from 0 to `n - 1`. So `c t` is the main digit and the
-- number of `t` the last digit, in base `n`. Given for the milestones below (optional: change or delete).
noncomputable def tiebreak {T : Type} [Fintype T] (c : T → ℕ) (t : T) : ℕ :=
  c t * Fintype.card T + Fintype.equivFin T t

/- SKELETON · tiebreak_injective   (milestone 4: used by `serializable_iff_acyclic`, direction ←)
  1. Take `t` and `u` with the same value, and unfold the name `tiebreak`:               R13, R14
       checkpoint   htu : c t * Fintype.card T + ↑((Fintype.equivFin T) t) =
                          c u * Fintype.card T + ↑((Fintype.equivFin T) u) ⊢ t = u
  2. Keep only the last digit: take both sides modulo `Fintype.card T`:                  R15
  3. Both last digits are below `Fintype.card T`:                                        R18 (twice)
       ht : ↑((Fintype.equivFin T) t) < Fintype.card T,  hu : the same for `u`
     Evaluate the two remainders:                                                        R16, R17
       checkpoint   hm : ↑((Fintype.equivFin T) t) = ↑((Fintype.equivFin T) u) ⊢ t = u
  4. Transactions with the same number are equal:                                        R19
-/
-- MILESTONE (optional: change or delete)
theorem tiebreak_injective {T : Type} [Fintype T] (c : T → ℕ) :
    Function.Injective (tiebreak c) := by
  intro t u htu
  simp only [tiebreak] at htu
  have hm := congrArg (· % Fintype.card T) htu
  have ht := (Fintype.equivFin T t).isLt
  have hu := (Fintype.equivFin T u).isLt
  simp only [Nat.mul_add_mod', Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt hu] at hm
  exact (Fintype.equivFin T).injective (Fin.ext hm)

/- SKELETON · tiebreak_lt   (milestone 5: used by `serializable_iff_acyclic`, direction ←)
  1. The last digit of `a` is below `Fintype.card T`:                                    R18
  2. Unfold `tiebreak` in the goal:                                                      R14
       checkpoint   ⊢ c a * Fintype.card T + ↑((Fintype.equivFin T) a) <
                      c b * Fintype.card T + ↑((Fintype.equivFin T) b)
  3. The main digit grows by at least 1, which is worth more than any last digit:        R20
-/
-- MILESTONE (optional: change or delete)
theorem tiebreak_lt {T : Type} [Fintype T] (c : T → ℕ) {a b : T} (h : c a < c b) :
    tiebreak c a < tiebreak c b := by
  have ha := (Fintype.equivFin T a).isLt
  simp only [tiebreak]
  nlinarith

/- SKELETON · serializable_iff_acyclic
  Prove milestones 1, 3, 4 and 5 first (3 needs 2). The statement ends in `:=`: start the proof with `by`.
  1. Split the `↔`:                                                                      constructor
  2. Direction →. Take the order and the cycle apart; the goal is `False`:               R21
       checkpoint   hrank : SerializableBy rank s, ht : Relation.TransGen (Edge s) t t ⊢ False
     Milestone 1 for this chain compares `rank t` with itself:                           R22
  3. Direction ←. Name the absence of cycles `hac`. Which number of `t` grows along every
     edge? Break its ties with `tiebreak`; milestone 4 proves that the rank is injective: intro, R23
       checkpoint   ⊢ SerializableBy (tiebreak fun t => (anc s t).card) s
  4. Name an edge. Milestone 3 compares the two counts, and milestone 5 the two ranks:   intro
       checkpoint   hij : Edge s Ti Tj
                    ⊢ tiebreak (fun t => (anc s t).card) Ti < tiebreak (fun t => (anc s t).card) Tj
-/
-- BEGIN SPEC
theorem serializable_iff_acyclic {T X : Type} [Fintype T] (s : List (Op T X)) :
    ConflictSerializable s ↔ ∀ t, ¬ Relation.TransGen (Edge s) t t :=
-- END SPEC
  by
    constructor
    · rintro ⟨rank, _, hrank⟩ t ht
      exact lt_irrefl _ (rank_mono_transGen hrank ht)
    · intro hac
      -- WHY: the count alone increases along edges but is not injective; `tiebreak` repairs that.
      refine ⟨tiebreak fun t => (anc s t).card, tiebreak_injective _, ?_⟩
      intro Ti Tj hij
      exact tiebreak_lt _ (anc_card_lt hac hij)

/- SKELETON · lost_update_rejected
  1. Find a cycle on paper. Prove each of its edges as a fact, by computation:           R26
  2. Join the edges to a chain from a transaction to itself, again as a fact:            R6 with R4
       hcyc : Relation.TransGen (Edge lostUpdate) 0 0
  3. Split the `∧`:                                                                      constructor
     First half: name the transaction and give `hcyc`:                                   exact ⟨_, _⟩
  4. Second half: replace "conflict-serializable" by "no cycle":                         R24
       checkpoint   ⊢ ¬∀ (t : Fin 2), ¬Relation.TransGen (Edge lostUpdate) t t
     Assume that there is no cycle, and use that against `hcyc`:                         R25
-/
-- BEGIN SPEC
-- The lost update, with transactions 0 and 1 and a single item `()` (`Unit` has one element):
-- 0 reads, 1 reads, 0 writes, 1 writes.
def lostUpdate : List (Op (Fin 2) Unit) :=
  [⟨0, (), false⟩, ⟨1, (), false⟩, ⟨0, (), true⟩, ⟨1, (), true⟩]

-- Its precedence graph has a cycle, and so it is not conflict-serializable.
theorem lost_update_rejected :
    (∃ t, Relation.TransGen (Edge lostUpdate) t t) ∧ ¬ ConflictSerializable lostUpdate :=
-- END SPEC
  by
    have h01 : Edge lostUpdate 0 1 := by simp [lostUpdate, Edge, Conflict]
    have h10 : Edge lostUpdate 1 0 := by simp [lostUpdate, Edge, Conflict]
    have hcyc := Relation.TransGen.head h01 (.single h10)
    constructor
    · exact ⟨0, hcyc⟩
    · rw [serializable_iff_acyclic]
      intro h
      exact h 0 hcyc

end H147

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. → is short: a number cannot be smaller than itself. ← must produce a rank from "no cycle" alone. Along
    an edge `a → b`, `b` has all ancestors of `a` and at least one more: `a` itself. `a` is not its own
    ancestor, because that would be a cycle. So the number of ancestors increases along every edge. It may
    be the same for two unrelated transactions, hence the last digit.
H2. `rank_mono_transGen`: `induction hab with` (R1), `h _ _ hstep` (R2). `mem_anc`: `simp` with the name
    `anc` (R7). `anc_card_lt`: prove `hsub` with `.tail hab` (R5), then R10, R11, and the witness `a` (R12).
    `tiebreak_injective`: `congrArg (· % Fintype.card T)` (R15), then evaluate with R16 and R17.
    `tiebreak_lt`: one `have` (R18), unfold (R14), `nlinarith` (R20).
    The theorem, ←: `refine ⟨tiebreak fun t => (anc s t).card, tiebreak_injective _, ?_⟩` (R23).
    Lost update: read 0 comes before write 1, and read 1 comes before write 0.
H3. `anc_card_lt`: after `apply Finset.card_lt_card` and `rw [Finset.ssubset_iff_of_subset hsub]`, write
    `refine ⟨a, ?_, ?_⟩`; after `rw [mem_anc]` the two goals are `Relation.TransGen.single hab` and `hac a`.
    `tiebreak_injective`: with `ht`, `hu` from R18,
    `simp only [Nat.mul_add_mod', Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt hu] at hm`, then
    `exact (Fintype.equivFin T).injective (Fin.ext hm)`.
    The theorem, →: `rintro ⟨rank, _, hrank⟩ t ht`, then `lt_irrefl _` applied to milestone 1 for `ht`.
    ←, last step: `exact tiebreak_lt _ (anc_card_lt hac hij)`.
    Lost update: `have h01 : Edge lostUpdate 0 1 := by simp [lostUpdate, Edge, Conflict]`, the same for
    `h10 : Edge lostUpdate 1 0`, then `have hcyc := Relation.TransGen.head h01 (.single h10)`. First half:
    `exact ⟨0, hcyc⟩`. Second half: `rw [serializable_iff_acyclic]`, `intro h`, `exact h 0 hcyc`.
-/
