/- H148 | Strict two-phase locking: serializable and cascadeless | 45-90 min | databases, transactions, strict two-phase locking, serializability, dirty read, List.getElem?, lt_trichotomy, by_contra, push Not, Nat.find, split_ifs, Fintype.equivFin, rintro, omega, mathlib
GOAL
  A database interleaves transactions. `T` is the type of transactions, `X` the type of data items. A
  log `s` is the list of events in time order: `lock t x` (`t` gets the lock on `x`), `op o` (a read or
  write runs) and `commit t`. `s[i]? = some e` says that event number `i`, counted from 0, is `e`.
  `Holds s t x i`: at position `i`, `t` holds the lock on `x`; it got the lock at some `p ≤ i` and has
  not committed since. `Strict2PL s` is a simplified form of the locking protocol that many databases
  use. It has three rules: an operation needs the lock on its item; a lock goes to a transaction only
  when no other one holds it; no operation comes after its transaction's commit. A lock is released only
  by the commit, so the log has no unlock event. Model: exclusive locks only, no aborts, no crashes.
  Transactions may still be running, that is, have no commit yet.
  Operations of two different transactions on the same item conflict when at least one writes
  (`Conflict a b`). `Edge s Ti Tj`: some operation of `Ti` runs before a conflicting operation of `Tj`.
  Prove, for every log that follows the protocol:
  (a) it is conflict-serializable: the transactions can be numbered by an injective `rank : T → ℕ` (no
      two share a number) that increases along every edge. For finitely many transactions
      (`[Fintype T]`) this is the order form of the textbook definition, "conflict-equivalent to a
      serial schedule": the serial schedule runs the transactions by increasing rank;
  (b) it is cascadeless: nobody reads an item that another transaction has written but not yet committed.

GUIDE
  Entries R1–R25: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace H148

-- BEGIN SPEC
-- One read or write: which transaction (`T`), which item (`X`), and whether it is a write.
structure Op (T X : Type) where
  txn : T
  item : X
  isWrite : Bool

-- Different transactions, same item, at least one write.
def Conflict {T X : Type} (a b : Op T X) : Prop :=
  a.txn ≠ b.txn ∧ a.item = b.item ∧ (a.isWrite ∨ b.isWrite)

-- What the log records: `t` gets the lock on `x`; a read or write runs; `t` commits.
inductive Ev (T X : Type)
  | lock (t : T) (x : X)
  | op (o : Op T X)
  | commit (t : T)

-- At position `i`, transaction `t` holds the lock on `x`: it got the lock at some `p ≤ i`, and it
-- has not committed since. (`s[i]?` is `some e` when event number `i` of `s` is `e`, counting from
-- 0, and `none` past the end.)
def Holds {T X : Type} (s : List (Ev T X)) (t : T) (x : X) (i : ℕ) : Prop :=
  ∃ p ≤ i, s[p]? = some (.lock t x) ∧ ∀ c, p ≤ c → c ≤ i → s[c]? ≠ some (.commit t)

-- The rules of strict two-phase locking, with exclusive locks only.
structure Strict2PL {T X : Type} (s : List (Ev T X)) : Prop where
  -- an operation runs only while its transaction holds the lock on its item
  op_locked : ∀ (i : ℕ) (o : Op T X), s[i]? = some (.op o) → Holds s o.txn o.item i
  -- a lock is given to `t` only when no other transaction holds it
  lock_free : ∀ (p : ℕ) (t t' : T) (x : X), s[p]? = some (.lock t x) → t' ≠ t → ¬ Holds s t' x p
  -- a transaction runs no operation after its commit
  op_before_commit : ∀ (i c : ℕ) (o : Op T X),
    s[i]? = some (.op o) → s[c]? = some (.commit o.txn) → i < c

-- The precedence graph: an edge `Ti → Tj` means that some operation of `Ti` runs before a
-- conflicting operation of `Tj`.
def Edge {T X : Type} (s : List (Ev T X)) (Ti Tj : T) : Prop :=
  ∃ (i j : ℕ) (a b : Op T X), i < j ∧ s[i]? = some (.op a) ∧ s[j]? = some (.op b) ∧
    Conflict a b ∧ a.txn = Ti ∧ b.txn = Tj

-- `rank` is a serialization order for `s`: every edge goes from a smaller to a larger rank.
def SerializableBy {T X : Type} (rank : T → ℕ) (s : List (Ev T X)) : Prop :=
  ∀ Ti Tj, Edge s Ti Tj → rank Ti < rank Tj

-- Some serialization order gives different transactions different ranks.
def ConflictSerializable {T X : Type} (s : List (Ev T X)) : Prop :=
  ∃ rank : T → ℕ, Function.Injective rank ∧ SerializableBy rank s

-- No dirty reads: if `a` writes an item and another transaction reads it later, then the writer
-- has committed in between.
def Cascadeless {T X : Type} (s : List (Ev T X)) : Prop :=
  ∀ (i j : ℕ) (a b : Op T X), i < j → s[i]? = some (.op a) → s[j]? = some (.op b) →
    a.isWrite = true → b.isWrite = false → a.item = b.item → a.txn ≠ b.txn →
    ∃ c, i < c ∧ c < j ∧ s[c]? = some (.commit a.txn)
-- END SPEC

-- MILESTONE (optional: change or delete)
/- SKELETON · commit_at_handover   (milestone 1: used by milestone 2)
  `t` holds the lock at `i`, and another transaction `t'` holds it at `j`, no earlier. Then `t` gave it
  up in between, and only a commit does that.
  1. Open both `Holds`, to get the two positions where the lock was granted:       R1 (twice)
       hpi : p ≤ i,  hp : s[p]? = some (Ev.lock t x),
       hnc : ∀ (c : ℕ), p ≤ c → c ≤ i → s[c]? ≠ some (Ev.commit t)
       and the same for `t'`:  hqj, hq, hnc'  with `q` and `j`
  2. Which grant came first? Three cases:                                          R2
  3. Case p < q. Suppose there is no such commit, and move the `¬` inside:         R3 → R4
       hno : ∀ (c : ℕ), i < c → c ≤ j → s[c]? ≠ some (Ev.commit t)
     At `q` the lock goes to `t'`, so rule `lock_free` forbids that `t` holds it:  R5
       checkpoint   ⊢ Holds s t x q
     It does hold it, from `p` on; one part stays open:                            R6
       checkpoint   ⊢ ∀ (c : ℕ), p ≤ c → c ≤ q → s[c]? ≠ some (Ev.commit t)
     Take such a `c`. Up to `i` use `hnc`, after `i` use `hno`:                    intro, R7, R8
  4. Case p = q. One event would be two different grants; make them one position,
     read off `t = t'`, and contradict `hne`:                                      R9 → R10 → R11
  5. Case q < p. The same argument with the roles swapped, at position `p`. The
     context is contradictory by itself, so drop the goal first:                   R12 → R5 → R6
       checkpoint   ⊢ ∀ (c : ℕ), q ≤ c → c ≤ p → s[c]? ≠ some (Ev.commit t')
     Now `hnc'` covers all of these positions:                                     intro, R8
-/
theorem commit_at_handover {T X : Type} {s : List (Ev T X)} (h : Strict2PL s) {t t' : T} {x : X}
    {i j : ℕ} (hij : i ≤ j) (hne : t ≠ t') (ht : Holds s t x i) (ht' : Holds s t' x j) :
    ∃ c, i < c ∧ c ≤ j ∧ s[c]? = some (.commit t) := by
  obtain ⟨p, hpi, hp, hnc⟩ := ht
  obtain ⟨q, hqj, hq, hnc'⟩ := ht'
  rcases lt_trichotomy p q with hpq | hpq | hpq
  · by_contra hno
    push Not at hno
    apply h.lock_free q t' t x hq hne
    refine ⟨p, by omega, hp, ?_⟩
    intro c hpc hcq
    rcases le_or_gt c i with hci | hci
    · exact hnc c hpc hci
    · exact hno c hci (by omega)
  · subst hpq
    rw [hp] at hq
    simp at hq
    exact absurd hq hne
  · exfalso
    apply h.lock_free p t t' x hp hne.symm
    refine ⟨q, by omega, hq, ?_⟩
    intro c hqc hcp
    exact hnc' c hqc (by omega)

-- MILESTONE (optional: change or delete)
/- SKELETON · commit_between   (milestone 2: used by both theorems)
  Uses milestone 1.
  1. Rule `op_locked` for each of the two operations:                              R13 (twice)
       hHa : Holds s a.txn a.item i,  hHb : Holds s b.txn b.item j
     Name the same item in both, then milestone 1 applies:                         rw [← hx] at hHb, R1
       hic : i < c,  hcj : c ≤ j,  hc : s[c]? = some (Ev.commit a.txn)
  2. That `c` is the answer, except that the goal wants `c < j`:                   R6 with R14
       checkpoint   ⊢ c ≠ j
  3. Position `j` is an operation, not a commit:                                   R15 → R10
-/
theorem commit_between {T X : Type} {s : List (Ev T X)} (h : Strict2PL s) {a b : Op T X}
    {i j : ℕ} (hij : i < j) (ha : s[i]? = some (.op a)) (hb : s[j]? = some (.op b))
    (hne : a.txn ≠ b.txn) (hx : a.item = b.item) :
    ∃ c, i < c ∧ c < j ∧ s[c]? = some (.commit a.txn) := by
  have hHa := h.op_locked i a ha
  have hHb := h.op_locked j b hb
  rw [← hx] at hHb
  obtain ⟨c, hic, hcj, hc⟩ := commit_at_handover h (by omega) hne hHa hHb
  refine ⟨c, hic, lt_of_le_of_ne hcj ?_, hc⟩
  rintro rfl
  rw [hb] at hc
  simp at hc

-- MILESTONE (optional: change or delete)
/- SKELETON · commit_rank   (milestone 3: used by strict_2pl_serializable)
  This one is about numbering, not about locks. A committed transaction gets the position of its (first)
  commit. The others come after all positions, `s.length + 0`, `s.length + 1`, …
  1. Give this `rank`; three goals remain, one per claim:                          R16
       if there is a commit    Nat.find ht
       if not                  s.length + Fintype.equivFin T t      (R21 explains `equivFin`)
  2. Injective. Take `t`, `u` and `htu`, compute, and split both `if`s:            R17 → R18
       four cases; in the first,  htu : Nat.find ht = Nat.find hu
     a. both committed: the same position holds both commits:                      R19 (twice), R10
          h1 : s[Nat.find ht]? = some (Ev.commit t),  h2 : s[Nat.find hu]? = some (Ev.commit u)
        `rw [htu, h2] at h1` puts them together, and `simp at h1` leaves the equation
        the other way round, so finish with `h1.symm`:
          checkpoint   h1 : u = t ⊢ t = u
     b. one committed, two cases: its position is below `s.length`, so `htu`
        is impossible:                                                             R19 with R20, R8
     c. none committed: `htu` compares two values of `equivFin`:                   R21, R8
  3. At most every commit position. The first branch of the `if` applies:          R17 → R22
       checkpoint   ⊢ Nat.find ⋯ ≤ c
     `Nat.find` is the least one:                                                  R23
  4. Above every position that all commits are above:                              R17 → R18
       checkpoint   ⊢ j < Nat.find ht      and      ⊢ j < s.length + ↑((Fintype.equivFin T) t)
     The first is the hypothesis, for this commit; the second is arithmetic:       R19, R8
-/
theorem commit_rank {T X : Type} [Fintype T] (s : List (Ev T X)) :
    ∃ rank : T → ℕ, Function.Injective rank ∧
      (∀ (t : T) (c : ℕ), s[c]? = some (.commit t) → rank t ≤ c) ∧
      (∀ (t : T) (j : ℕ), j < s.length → (∀ c : ℕ, s[c]? = some (.commit t) → j < c) →
        j < rank t) := by
  classical
  refine ⟨fun t => if ht : ∃ c : ℕ, s[c]? = some (.commit t) then Nat.find ht
    else s.length + Fintype.equivFin T t, ?_, ?_, ?_⟩
  · intro t u htu
    dsimp only at htu
    split_ifs at htu with ht hu hu
    · have h1 := Nat.find_spec ht
      have h2 := Nat.find_spec hu
      rw [htu, h2] at h1
      simp at h1
      exact h1.symm
    · obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp (Nat.find_spec ht)
      omega
    · obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp (Nat.find_spec hu)
      omega
    · exact (Fintype.equivFin T).injective (Fin.ext (by omega))
  · intro t c hc
    dsimp only
    rw [dif_pos ⟨c, hc⟩]
    exact Nat.find_min' _ hc
  · intro t j hj hall
    dsimp only
    split_ifs with ht
    · exact hall _ (Nat.find_spec ht)
    · omega

/- SKELETON · strict_2pl_serializable   (replace `sorry` with `by`, then these steps)
  Uses milestones 2 and 3. The rank is the commit order.
  1. Get the rank from milestone 3, and hand it over; one goal remains:            R1, refine ⟨rank, hinj, ?_⟩
       hle : ∀ (t : T) (c : ℕ), s[c]? = some (Ev.commit t) → rank t ≤ c
       hlt : ∀ (t : T), ∀ j < s.length, (∀ (c : ℕ), s[c]? = some (Ev.commit t) → j < c) → j < rank t
       checkpoint   ⊢ SerializableBy rank s
  2. Take an edge apart, down to the two operations and their conflict:            R24
       checkpoint   ⊢ rank a.txn < rank b.txn
  3. Milestone 2: `a.txn` commits at some `c < j`. So its rank is at most `c`:     R1, R13 (with hle)
       hra : rank a.txn ≤ c
  4. The transaction of `b` still runs at `j`, so its rank is above `j`:
       hrb : j < rank b.txn
     by `hlt`, which asks for `j < s.length` first:                                R20, R25
       checkpoint   ⊢ ∀ (c : ℕ), s[c]? = some (Ev.commit b.txn) → j < c
     This is the third rule, `op_before_commit`:                                   intro, exact
  5. Chain the inequalities:                                                       R8
-/
-- BEGIN SPEC
theorem strict_2pl_serializable {T X : Type} [Fintype T] {s : List (Ev T X)} (h : Strict2PL s) :
    ConflictSerializable s :=
-- END SPEC
  by
    obtain ⟨rank, hinj, hle, hlt⟩ := commit_rank s
    refine ⟨rank, hinj, ?_⟩
    rintro Ti Tj ⟨i, j, a, b, hij, ha, hb, ⟨hne, hx, -⟩, rfl, rfl⟩
    obtain ⟨c, -, hcj, hc⟩ := commit_between h hij ha hb hne hx
    have hra := hle a.txn c hc
    obtain ⟨hj, -⟩ := List.getElem?_eq_some_iff.mp hb
    have hrb : j < rank b.txn := by
      apply hlt b.txn j hj
      intro c' hc'
      exact h.op_before_commit j c' b hb hc'
    omega

/- SKELETON · strict_2pl_cascadeless   (replace `sorry` with `by`, then these steps)
  Uses milestone 2.
  1. Introduce everything; `Cascadeless s` is a `∀` behind a name:                 R17 (the `intro`)
       checkpoint   ⊢ ∃ c, i < c ∧ c < j ∧ s[c]? = some (Ev.commit a.txn)
  2. That is milestone 2:                                                          exact
-/
-- BEGIN SPEC
theorem strict_2pl_cascadeless {T X : Type} {s : List (Ev T X)} (h : Strict2PL s) :
    Cascadeless s :=
-- END SPEC
  by
    intro i j a b hij ha hb _ _ hx hne
    exact commit_between h hij ha hb hne hx

end H148

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Everything rests on one picture. The lock on `x` is with `a`'s transaction at `i` and with `b`'s at `j`.
    It cannot be with both, and only a commit releases it, so `a`'s transaction commits between `i` and `j`.
    Hence for every edge `Ti → Tj`, `Ti` commits before `Tj` does: the commit order is the serial order.
H2. `commit_at_handover`: compare the two grants `p` and `q` (R2). If `p < q`, assume there is no commit in
    between (R3, R4) and show `Holds s t x q`, which rule `lock_free` forbids (R5, R6). If `q < p`, show
    `Holds s t' x p` instead. `commit_between`: `op_locked` twice (R13), milestone 1, and `c ≠ j` because
    event `j` is an operation (R14, R15, R10). `commit_rank`: `classical` and `Nat.find` (R16), then
    `split_ifs` (R18) and `Nat.find_spec` (R19) in each part. (a): `rank a.txn ≤ c < j < rank b.txn`.
H3. `commit_at_handover`, p < q: `apply h.lock_free q t' t x hq hne`, then
    `refine ⟨p, by omega, hp, ?_⟩`, `intro c hpc hcq`, `rcases le_or_gt c i with hci | hci`.
    `commit_between`: `refine ⟨c, hic, lt_of_le_of_ne hcj ?_, hc⟩`, `rintro rfl`, `rw [hb] at hc`.
    `commit_rank`: `classical`, then
    `refine ⟨fun t => if ht : ∃ c : ℕ, s[c]? = some (.commit t) then Nat.find ht`
    `  else s.length + Fintype.equivFin T t, ?_, ?_, ?_⟩`; in the injective part
    `intro t u htu`, `dsimp only at htu`, `split_ifs at htu with ht hu hu`; in the second part
    `rw [dif_pos ⟨c, hc⟩]`, `exact Nat.find_min' _ hc`.
    (a): `rintro Ti Tj ⟨i, j, a, b, hij, ha, hb, ⟨hne, hx, -⟩, rfl, rfl⟩`, and for `hrb`
    `apply hlt b.txn j hj`, `intro c' hc'`, `exact h.op_before_commit j c' b hb hc'`.
-/
