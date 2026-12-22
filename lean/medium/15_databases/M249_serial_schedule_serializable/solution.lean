/- M249 | A serial schedule is serializable in its own order | 15-20 min | databases, transactions, serial schedule, precedence graph, induction on lists, List.flatMap, List.idxOf, List.Nodup, helper lemmas, mathlib
GOAL
  `T` is a type of transactions and `X` a type of data items. A schedule is the list of reads and
  writes (`Op T X`) that a database ran, in time order. `Conflict a b`: the operations `a`, `b` belong
  to different transactions, touch the same item, and at least one is a write. `Edge s Ti Tj`: in the
  schedule `s`, some operation of `Ti` runs before a conflicting operation of `Tj`; these are the edges
  of the precedence graph. `SerializableBy rank s`: along every edge, the number `rank : T → ℕ` goes up.
  A serial schedule runs whole transactions, one after another: `serial ord ops` runs the transactions
  in the order of the list `ord`, each as one uninterrupted block, and `ops t` lists what `t` does.
  Prove that a transaction's position in `ord` is such a rank (`ord.idxOf t` counts from 0), if no
  transaction is listed twice (`ord.Nodup`). Then conclude: if `ord` lists every transaction, the serial
  schedule is conflict-serializable, which means that an injective rank exists (no two transactions
  share a number).
  Background: for finitely many transactions this is the order form of the textbook definition,
  "conflict-equivalent to a serial schedule": the serial schedule runs the transactions by increasing rank.

BANNED: grind, try?

GUIDE
  Entries R1–R20: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M249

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

-- Some serialization order gives different transactions different ranks.
def ConflictSerializable {T X : Type} (s : List (Op T X)) : Prop :=
  ∃ rank : T → ℕ, Function.Injective rank ∧ SerializableBy rank s

-- The operations of the one transaction `t`, in a row. `l` lists them in time order: each pair is
-- an item and whether it is written.
def block {T X : Type} (t : T) (l : List (X × Bool)) : List (Op T X) :=
  l.map (fun p => ⟨t, p.1, p.2⟩)

-- The serial schedule: one block per transaction, in the order of `ord`. (`flatMap` applies the
-- function to every element of the list and glues the resulting lists together.)
def serial {T X : Type} (ord : List T) (ops : T → List (X × Bool)) : List (Op T X) :=
  ord.flatMap (fun t => block t (ops t))
-- END SPEC

theorem edge_append {T X : Type} (l₁ l₂ : List (Op T X)) (Ti Tj : T) :
    Edge (l₁ ++ l₂) Ti Tj ↔ Edge l₁ Ti Tj ∨ Edge l₂ Ti Tj ∨
      ∃ a ∈ l₁, a.txn = Ti ∧ ∃ b ∈ l₂, Conflict a b ∧ b.txn = Tj := by
  induction l₁ with
  | nil => simp [Edge]
  | cons c l ih =>
    simp only [List.cons_append, Edge, ih]
    aesop

/- GIVEN (proved for you, not part of the spec). An edge comes from two conflicting operations of the
schedule. The skeleton below uses it in steps 7 and 8. -/
theorem edge_mem {T X : Type} {s : List (Op T X)} {Ti Tj : T} (h : Edge s Ti Tj) :
    ∃ a ∈ s, a.txn = Ti ∧ ∃ b ∈ s, Conflict a b ∧ b.txn = Tj := by
  induction s with
  | nil => exact h.elim
  | cons c l ih =>
    simp only [Edge] at h
    aesop

/- SKELETON · serial_serializable
  0. HELPER first: state and prove this lemma above the theorem, outside the spec. It holds for
     ARBITRARY schedules; you will use it on a block and the rest of the serial schedule.
       An edge of `l₁ ++ l₂` lies inside `l₁`, lies inside `l₂`, or crosses from `l₁` to `l₂`:
         edge_append {T X : Type} (l₁ l₂ : List (Op T X)) (Ti Tj : T) :
           Edge (l₁ ++ l₂) Ti Tj ↔ Edge l₁ Ti Tj ∨ Edge l₂ Ti Tj ∨
             ∃ a ∈ l₁, a.txn = Ti ∧ ∃ b ∈ l₂, Conflict a b ∧ b.txn = Tj
     Induct on `l₁`, the list that `Edge` goes through first:                 R1
       `[]`: `simp [Edge]` closes it
       `c :: l`: compute `Edge` one step, then collect the pieces:            R2 → R3
  1. Before the induction, the fact that everything in a block has its txn:   R5
       hblock : ∀ t, ∀ a ∈ block t (ops t), a.txn = t
  2. Induct on `ord`. The empty schedule has no edge:                         R1, R4
  3. Case `t :: ord`. Take `Nodup` apart:                                     R6
       ht : t ∉ ord,  hnd' : ord.Nodup
  4. No later operation belongs to `t`:                                       R7 → R8
       hlater : ∀ a ∈ serial ord ops, t ≠ a.txn
     R7 says that `a` is in the block of some `u ∈ ord`; `hblock u a …` is then the
     equation `a.txn = u`, the second one that R8 rewrites with.
  5. Fix `Ti`, `Tj` and the edge `h`; write the goal without `fun`:           R9
       checkpoint   ⊢ List.idxOf Ti (t :: ord) < List.idxOf Tj (t :: ord)
  6. The serial schedule is a block followed by the rest. Cut the edge there
     with `edge_append`, one goal per disjunct:                               R10 → R11
  7. Inside the block: `edge_mem` gives two operations of `t` that conflict,
     which cannot be:                                                         R11, R12 → R13
  8. Inside the rest: `ih` compares the positions in `ord`:                   R14
       hlt : List.idxOf Ti ord < List.idxOf Tj ord
     `edge_mem` and `hlater` show that neither end is `t`, so both positions
     move up by one:                                                          R11, R15 → R16
  9. From the block to the rest, the goal is about `a.txn` and `b.txn`. First turn
     `a.txn` into `t`, with `rw [hblock t a ha]`:
       checkpoint   ⊢ List.idxOf t (t :: ord) < List.idxOf b.txn (t :: ord)
     Now `t` is at position 0, and `b.txn` is not `t`, by `hlater`:           R17, R15 → R16
-/
-- BEGIN SPEC
theorem serial_serializable {T X : Type} [DecidableEq T] (ord : List T)
    (ops : T → List (X × Bool)) (hnd : ord.Nodup) :
    SerializableBy (fun t => ord.idxOf t) (serial ord ops) :=
-- END SPEC
  by
    have hblock : ∀ t, ∀ a ∈ block t (ops t), a.txn = t := by
      intro t a ha
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
      rfl
    induction ord with
    | nil =>
      intro Ti Tj h
      exact h.elim
    | cons t ord ih =>
      obtain ⟨ht, hnd'⟩ := List.nodup_cons.mp hnd
      have hlater : ∀ a ∈ serial ord ops, t ≠ a.txn := by
        intro a ha e
        obtain ⟨u, hu, hau⟩ := List.mem_flatMap.mp ha
        rw [e, hblock u a hau] at ht
        exact ht hu
      intro Ti Tj h
      change (t :: ord).idxOf Ti < (t :: ord).idxOf Tj
      have hcons : serial (t :: ord) ops = block t (ops t) ++ serial ord ops := rfl
      rw [hcons, edge_append] at h
      rcases h with h | h | ⟨a, ha, rfl, b, hb, hc, rfl⟩
      · obtain ⟨a, ha, rfl, b, hb, hc, rfl⟩ := edge_mem h
        have e : a.txn = b.txn := (hblock t a ha).trans (hblock t b hb).symm
        exact absurd e hc.1
      · -- WHY: `omega` cannot use `ih`'s `(fun t => ord.idxOf t) Ti`; the stated type removes the `fun`
        have hlt : ord.idxOf Ti < ord.idxOf Tj := ih hnd' Ti Tj h
        obtain ⟨a, ha, rfl, b, hb, hc, rfl⟩ := edge_mem h
        rw [List.idxOf_cons_ne ord (hlater a ha), List.idxOf_cons_ne ord (hlater b hb)]
        omega
      · rw [hblock t a ha, List.idxOf_cons_self, List.idxOf_cons_ne ord (hlater b hb)]
        omega

/- SKELETON · serial_conflict_serializable
  1. Name the rank and use the first theorem; injectivity remains:            R18
       checkpoint   ⊢ Function.Injective fun t => List.idxOf t ord
  2. Take two transactions with the same position:                            R19
       checkpoint   h : (fun t => List.idxOf t ord) t = (fun t => List.idxOf t ord) u ⊢ t = u
  3. A listed transaction is determined by its position:                      R20
-/
-- BEGIN SPEC
theorem serial_conflict_serializable {T X : Type} [DecidableEq T] (ord : List T)
    (ops : T → List (X × Bool)) (hnd : ord.Nodup) (hall : ∀ t, t ∈ ord) :
    ConflictSerializable (serial ord ops) :=
-- END SPEC
  by
    refine ⟨fun t => ord.idxOf t, ?_, serial_serializable ord ops hnd⟩
    intro t u h
    exact (List.idxOf_inj (hall t)).mp h

end M249

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Put the transactions in order: each edge starts in some block and ends in a later one. The induction
    on `ord` peels off the first block, so ask where an edge of `block t (ops t) ++ serial ord ops` can
    lie (`edge_append`). Three places, three short arguments.
H2. Helper: `induction … with` (R1), then `simp only` with `Edge` (R2) and `aesop` (R3). Main theorem: get
    `hblock` (R5) before `induction ord`, and `hlater` (R7, R8) right after taking `Nodup` apart (R6). Cut
    the edge with `rw [hcons, edge_append] at h` (R10) and split it with `rcases` (R11). Inside the block,
    `hblock` contradicts the first part of `Conflict` (R12, R13). Inside the rest, `hlater` feeds
    `List.idxOf_cons_ne` (R15) twice. From the block to the rest, `hblock` rewrites `a.txn` to `t`, so that
    R17 applies, and `hlater` feeds R15 once. `omega` finishes both (R16).
H3. `have hcons : serial (t :: ord) ops = block t (ops t) ++ serial ord ops := rfl`; after the `rw`,
    `rcases h with h | h | ⟨a, ha, rfl, b, hb, hc, rfl⟩`. In the middle case, first
    `have hlt : ord.idxOf Ti < ord.idxOf Tj := ih hnd' Ti Tj h`, then
    `obtain ⟨a, ha, rfl, b, hb, hc, rfl⟩ := edge_mem h`, then
    `rw [List.idxOf_cons_ne ord (hlater a ha), List.idxOf_cons_ne ord (hlater b hb)]`.
    Second theorem: `refine ⟨fun t => ord.idxOf t, ?_, serial_serializable ord ops hnd⟩`.
-/
