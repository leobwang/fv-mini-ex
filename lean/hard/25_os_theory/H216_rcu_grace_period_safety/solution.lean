/- H216 | RCU grace periods: no reader touches freed memory | 1-1.5 h | operating systems, RCU, inventing an inductive invariant, freshness, ReflTransGen, Function.update, Finset.card induction, mathlib
GOAL
  RCU (read-copy-update) lets readers use a shared object without a lock while a writer replaces it. A reader
  works inside a critical section: it enters, reads the shared pointer `gp`, uses the object it got (its
  reference), and leaves. The writer publishes a new object, that is, makes `gp` lead to it. The old object is
  now retired: no new reader can get it, but readers that are still inside may use it. The writer may free it
  (give its memory back) only after its grace period: every reader that was inside at the moment of publishing
  has left. Objects are natural numbers, and a counter `fresh` gives each new object a number never used
  before. `Step s t` says that one action takes state `s` to state `t`; `Relation.ReflTransGen Step s t` says
  that zero or more actions do.
  Prove three facts. With two readers, some run reaches a state where a reader holds the current object, and the
  very next action frees the old one. For any number `n` of readers and any number of updates, in no reachable
  state does a reader hold a reference to a freed object. From every reachable state, each retired object can
  still be freed, without another update.
  Modeled subset of Linux RCU: `synchronize_rcu` as a snapshot of the readers inside. Each constructor of
  `Step` is one atomic action, and actions interleave in any order. Left out: memory barriers and reordering,
  nested critical sections, preempted readers, `call_rcu` (freeing later, by a callback).

GUIDE
  Entries R1–R17: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
  To start a proof, replace its `sorry` by `by` and put the tactics on indented lines below.
-/
import Mathlib.Logic.Relation
import Mathlib.Logic.Function.Basic
import Mathlib.Data.Fintype.Card

namespace H216

-- BEGIN SPEC
/-- A reader is outside its critical section, or inside it with the reference `ref` it has read so far.
`none` means that it is inside but has not read the shared pointer yet. -/
inductive Rd | idle | cs (ref : Option ℕ)
  deriving DecidableEq

/-- `gp` is the current object, `fresh` the number for the next one, `rd r` is reader `r`, and `waitset o` holds
the readers that the writer still waits for before it may free `o`. `retired` holds the objects that were
replaced but not freed, and `freed` those whose memory has been given back. -/
structure St (n : ℕ) where
  gp : ℕ
  fresh : ℕ
  rd : Fin n → Rd
  waitset : ℕ → Finset (Fin n)
  retired : Finset ℕ
  freed : Finset ℕ

/-- Object 0 is current, all readers are outside, and nothing is waited for, retired or freed. -/
def init (n : ℕ) : St n :=
  { gp := 0, fresh := 1, rd := fun _ => .idle, waitset := fun _ => ∅, retired := ∅, freed := ∅ }

/-- The readers that are inside a critical section now. -/
def inCS {n : ℕ} (s : St n) : Finset (Fin n) := Finset.univ.filter (fun r => s.rd r ≠ .idle)

/-- One atomic action, from the state `s`. The hypothesis `h` says when it is possible. -/
inductive Step {n : ℕ} (s : St n) : St n → Prop
  /-- Reader `r` enters its critical section. It holds no reference yet. -/
  | lock (r : Fin n) (h : s.rd r = .idle) : Step s { s with rd := Function.update s.rd r (.cs none) }
  /-- Reader `r` reads the shared pointer, and keeps the reference. -/
  | deref (r : Fin n) (h : s.rd r ≠ .idle) :
      Step s { s with rd := Function.update s.rd r (.cs (some s.gp)) }
  /-- Reader `r` leaves. It drops its reference, and the writer no longer waits for it, for any object. -/
  | unlock (r : Fin n) (h : s.rd r ≠ .idle) :
      Step s { s with rd := Function.update s.rd r .idle, waitset := fun o => (s.waitset o).erase r }
  /-- The writer retires the current object, starts to wait for the readers inside now, and publishes a new one. -/
  | publish :
      Step s { s with gp := s.fresh, fresh := s.fresh + 1, waitset := Function.update s.waitset s.gp (inCS s), retired := insert s.gp s.retired }
  /-- The writer frees the retired object `o`, when it waits for nobody on account of `o`. -/
  | free (o : ℕ) (h : o ∈ s.retired ∧ s.waitset o = ∅) :
      Step s { s with retired := s.retired.erase o, freed := insert o s.freed }
-- END SPEC

/- SKELETON · freed_while_reading
  1. On paper: find a run of `Step` from `init 2` to a state `s` where reader 0 holds the current object, and one
     more action that frees object 0 there. Three actions and then the `free` are enough. When must reader 0
     enter, so that the writer does not wait for it? Write down all six fields after each action.
  2. Start with the run of zero steps:       have h0 : Relation.ReflTransGen Step (init 2) (init 2) := .refl
  3. One `have` per action before the `free`. Write the state after it in full, or the states soon fill the
     screen:                                                                                       R1, R2, R3
     Checkpoint: the context gains one run per action, and the goal does not change.
  4. Give both states as `_`, then the last run, the two facts about `s`, the `free`, and the two facts about `t`.
     Lean reads `s` off the run and `t` off the action:                                            R4, R2
-/
-- BEGIN SPEC
theorem freed_while_reading : ∃ s t : St 2,
    Relation.ReflTransGen Step (init 2) s ∧ s.freed = ∅ ∧ s.rd 0 = .cs (some s.gp) ∧
    Step s t ∧ t.freed = {0} ∧ t.rd 0 = .cs (some t.gp) :=
-- END SPEC
  by
    have h0 : Relation.ReflTransGen Step (init 2) (init 2) := .refl
    have h1 : Relation.ReflTransGen Step (init 2)
        { gp := 1, fresh := 2, rd := fun _ => .idle, waitset := Function.update (fun _ => ∅) 0 ∅,
          retired := {0}, freed := ∅ } := h0.tail .publish
    have h2 : Relation.ReflTransGen Step (init 2)
        { gp := 1, fresh := 2, rd := Function.update (fun _ => .idle) 0 (.cs none),
          waitset := Function.update (fun _ => ∅) 0 ∅, retired := {0}, freed := ∅ } := h1.tail (.lock 0 rfl)
    have h3 : Relation.ReflTransGen Step (init 2)
        { gp := 1, fresh := 2,
          rd := Function.update (Function.update (fun _ => .idle) 0 (.cs none)) 0 (.cs (some 1)),
          waitset := Function.update (fun _ => ∅) 0 ∅, retired := {0}, freed := ∅ } :=
      h2.tail (.deref 0 (by simp))
    -- WHY: nobody was inside at `publish`, so the waitset of object 0 is empty and `free 0` is possible.
    exact ⟨_, _, h3, rfl, by simp, .free 0 (by simp), by simp, by simp⟩

/- SKELETON · grace_period_safe
  1. The claim alone is not kept by every action: `deref` and `free` can break it, in states that are never
     reached. So find an invariant `Inv`, a property of single states that is true at `init`, is kept by every
     action, and implies the claim. Write it as a conjunction in the milestone `Inv`. Its parts play these roles:
       - why an object that a reader holds is not freed (there are two possible reasons);
       - how the current, the retired and the freed objects are kept apart (write it with `∀`, `∉`, `≠` and `<`);
       - why the object that `publish` brings in is none of the old ones;
       - for the last theorem: what is true of a reader that the writer waits for.
     A first version may be wrong. Step 3 tells you what is missing.
  2. Milestone `inv_init`: `simp` with the two definitions.
  3. Milestone `inv_step`. Which action was it?                                                     R5
     Checkpoint: five goals, one per action. `lock`, `deref`, `unlock` and `free` have the condition `h✝`;
     `publish` has none.
     Close them all with one tactic after `<;>`; it needs the names of your definitions:            R9
     If a goal is left, take it apart by hand (R6, R7, R8) and look at the state it describes. If that state
     is not reachable, `Inv` lacks a fact that excludes it. If it is reachable, `Inv` claims too much. If `Inv`
     already excludes it, `grind` needs a lemma or a simpler wording (cheatsheet, Traps).
  4. In the theorem, first prove `hI : Inv s` by induction on the run:                              R10
     Checkpoint: two goals, `Inv (init n)` and `Inv c✝`; the second has `ih : Inv b✝`.
     The two milestones prove them.
  5. The claim follows from `Inv s`:                                                                R9
-/
-- MILESTONE (optional: change or delete; inv_init, inv_step and drain use Inv)
def Inv {n : ℕ} (s : St n) : Prop :=
  (∀ r o, s.rd r = .cs (some o) → o = s.gp ∨ (o ∈ s.retired ∧ r ∈ s.waitset o)) ∧
  -- WHY: only `drain` needs this clause: a reader that is waited for can still leave.
  (∀ r o, r ∈ s.waitset o → s.rd r ≠ .idle) ∧
  (∀ o ∈ s.freed, o ∉ s.retired ∧ o < s.gp) ∧
  (∀ o ∈ s.retired, o < s.gp) ∧
  -- WHY: without freshness, `publish` could bring back a freed number.
  s.gp < s.fresh

-- MILESTONE (optional: change or delete)
theorem inv_init (n : ℕ) : Inv (init n) := by
  simp [Inv, init]

-- MILESTONE (optional: change or delete)
theorem inv_step {n : ℕ} {s t : St n} (hI : Inv s) (hs : Step s t) : Inv t := by
  cases hs <;> grind [Inv, inCS]

-- BEGIN SPEC
theorem grace_period_safe {n : ℕ} {s : St n} (h : Relation.ReflTransGen Step (init n) s) (r : Fin n) (o : ℕ) :
    s.rd r = .cs (some o) → o ∉ s.freed :=
-- END SPEC
  by
    have hI : Inv s := by
      induction h with
      | refl => exact inv_init n
      | tail _ hs ih => exact inv_step ih hs
    grind [Inv]

/- SKELETON · retired_can_be_freed
  1. Milestone `drain`: the same claim for a state with `Inv s` whose waitset for `o` has `k` readers. Use
     induction on `k`, with `ih` for every state, because each action changes the state:             R12
     Checkpoint, second goal: `hk : (s.waitset o).card = k + 1`, and `ih` begins with `∀ (s : St n), Inv s →`.
     a. No reader is waited for: which single action is the whole run?                              R13, R17, R4
     b. `k + 1` readers: take one of them, `r`:                                                     R14, R15
        Which action makes the waitset of `o` smaller, and why is it possible now? Name it `hs : Step s _`.
        If you cannot prove its condition, `Inv` lacks a part. Add it, and check `inv_step` again.   R11
        Use `ih` at the state after `hs`. It asks for `Inv` of that state (`inv_step`), for `o` in its
        `retired`, and for the size of its waitset:                                                 R16
        Checkpoint: `ih` gives a state `t` and a run to it that starts at the state after `hs`.
        Put `hs` in front of that run:                                                              R17
  2. In the theorem, prove `hI : Inv s` as in `grace_period_safe` (a `have` belongs to one proof only):  R10
  3. Use `drain`, with `rfl` for `hk`.
-/
-- MILESTONE (optional: change or delete)
theorem drain {n : ℕ} (o k : ℕ) (s : St n) (hI : Inv s) (ho : o ∈ s.retired) (hk : (s.waitset o).card = k) :
    ∃ t, Relation.ReflTransGen Step s t ∧ o ∈ t.freed ∧ t.gp = s.gp := by
  induction k generalizing s with
  | zero => exact ⟨_, .single (.free o ⟨ho, Finset.card_eq_zero.mp hk⟩), by simp, rfl⟩
  | succ k ih =>
    obtain ⟨r, hr⟩ : (s.waitset o).Nonempty := by
      rw [← Finset.card_pos]
      omega
    have hs := Step.unlock r (hI.2.1 r o hr)
    obtain ⟨t, ht, hf, hg⟩ := ih _ (inv_step hI hs) ho (by rw [Finset.card_erase_of_mem hr]; omega)
    exact ⟨t, .head hs ht, hf, hg⟩

-- BEGIN SPEC
theorem retired_can_be_freed {n : ℕ} {s : St n} (h : Relation.ReflTransGen Step (init n) s) (o : ℕ) :
    o ∈ s.retired → ∃ t, Relation.ReflTransGen Step s t ∧ o ∈ t.freed ∧ t.gp = s.gp :=
-- END SPEC
  by
    have hI : Inv s := by
      induction h with
      | refl => exact inv_init n
      | tail _ hs ih => exact inv_step ih hs
    intro ho
    exact drain o _ s hI ho rfl

end H216

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. `freed_while_reading`: the writer waits only for readers that were inside at `publish`, not for later ones.
    `Inv`: a reader holds the current object, or a retired one, and then the writer waits for that reader.
    Numbers only grow, so compare the old objects with `gp`, and `gp` with `fresh`. `drain`: a reader that is
    waited for can leave.
H2. The run is `publish`, `lock 0`, `deref 0`, and the next action is `free 0`. `Inv` has five parts: every held
    `o` is `gp`, or it is retired and its reader is in `waitset o`; every reader in a waitset is inside; a freed
    object is not retired and is smaller than `gp`; a retired object is smaller than `gp`; `gp` is smaller than
    `fresh`. Prove `inv_step` by R5 and R9. `drain`: R12; for `0` the run is `free o`, one step (R13, R17); for
    `k + 1` take `r` (R14, R15), let it `unlock`, and use `ih` (R16, R17).
H3. First part of `Inv`: `∀ r o, s.rd r = .cs (some o) → o = s.gp ∨ (o ∈ s.retired ∧ r ∈ s.waitset o)`. Second:
    `∀ r o, r ∈ s.waitset o → s.rd r ≠ .idle`. `inv_step`: `cases hs <;> grind [Inv, inCS]`.
    In `drain`, `have hs := Step.unlock r (hI.2.1 r o hr)`, where `hI.2.1` is the second part, and then
    `obtain ⟨t, ht, hf, hg⟩ := ih _ (inv_step hI hs) ho (by rw [Finset.card_erase_of_mem hr]; omega)`.
-/
