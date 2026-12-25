/- M362 | Capability derivation only shrinks rights | 15-20 min | operating systems, capabilities, access control, inductive invariant, Relation.ReflTransGen, Relation.TransGen, Function.update, Finset, grind, mathlib [R55]
GOAL
  In a capability system a program may use a kernel object only through a capability (a "cap"): a kernel record
  that names one object and holds a set of rights (read, write, grant). From a live cap (one that exists now) one
  can derive a weaker cap: same object, and only those rights that are also in a chosen set `mask`. The new cap's
  parent is the cap it was derived from; the ancestors of a cap are its parent, its parent's parent, and so on.
  Prove that in every reachable state each ancestor `a` of a live cap `c` is itself live, names the same object
  as `c`, and has all the rights that `c` has. So no chain of derivations can add a right.
  Model: a named subset of the seL4 microkernel's capability derivation tree. `CapId` is the number of one of 8
  slots for caps, `obj c` the number of the object that `c` names. One step derives or deletes one cap, atomically.
  Only a cap that is not the parent of a live cap can be deleted; seL4 also allows deleting a cap that has children.
  At the start, caps 0 and 1 are live: two parentless caps for two objects, with all rights. Left out: which program
  holds which cap, badges, creating objects from untyped memory, and revocation (deleting all caps derived from a cap).

GUIDE
  Entries R1–R8: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each hole below has a SKELETON: the order in which those entries are used.
  A `sorry` directly after `:=` is replaced by `by` and a tactic block. The `sorry` in `Inv` is replaced by a
  statement about `s`.
-/
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Relation

namespace M362

-- BEGIN SPEC
/-- What a cap allows: read the object, write it, or pass access on to others (`grant`). -/
inductive Right
  | read | write | grant
  deriving DecidableEq

/-- A cap is named by its slot number, 0 to 7. -/
abbrev CapId := Fin 8

/-- The kernel's records. Those of a cap outside `live` are leftovers and mean nothing. -/
structure St where
  live : Finset CapId
  parent : CapId → Option CapId
  obj : CapId → Nat
  rights : CapId → Finset Right

/-- Caps 0 and 1 are live. They have no parent, name objects 0 and 1, and have all rights. -/
def init : St where
  live := {0, 1}
  parent := fun _ => none
  obj := fun c => c.val
  rights := fun _ => {.read, .write, .grant}

/-- `Step s t`: one atomic action of the kernel takes state `s` to state `t`. -/
inductive Step (s : St) : St → Prop
  /-- Derive cap `c` from the live cap `p`. The slot `c` must be free; it may have been used before. -/
  | derive (p c : CapId) (mask : Finset Right) (hp : p ∈ s.live) (hc : c ∉ s.live) :
      Step s { live := insert c s.live
               parent := Function.update s.parent c (some p)
               obj := Function.update s.obj c (s.obj p)
               rights := Function.update s.rights c (s.rights p ∩ mask) }
  /-- Delete the live cap `c`, which must not be the parent of a live cap. Only `live` changes. -/
  | deleteLeaf (c : CapId) (hc : c ∈ s.live) (h : ∀ x ∈ s.live, s.parent x ≠ some c) :
      Step s { s with live := s.live.erase c }
-- END SPEC

/- SKELETON · Inv   (milestone: what every step preserves; you choose the statement)
  The theorem speaks of ancestors at any distance, and a step can change a whole chain. State instead a fact
  about ONE cap and its direct parent. It must
    (a) hold in `init`,
    (b) follow for the new state from the old state alone, for both kinds of step,
    (c) give the theorem when it is used once per link of a chain.
  Decide which caps it speaks about, and what it says about the parent.
-/
-- MILESTONE (optional: change or delete; inv_step and inv_reachable use Inv)
def Inv (s : St) : Prop :=
  ∀ c ∈ s.live, ∀ p, s.parent c = some p →
    p ∈ s.live ∧ s.obj c = s.obj p ∧ s.rights c ⊆ s.rights p

/- SKELETON · inv_step   (milestone: one step keeps `Inv`)
  1. Which action was it? One goal per constructor of `Step`:                      R1
  2. Close both goals, giving the tactic the definition of `Inv`:                  R2
     If a goal stays open, `Inv` is too weak or false: see Traps in the cheatsheet.
-/
-- MILESTONE (optional: change or delete)
theorem inv_step {s t : St} (hs : Step s t) (h : Inv s) : Inv t := by
  -- WHY live caps only: a deleted cap keeps its `parent` entry, and that parent may be deleted later.
  cases hs <;> grind [Inv]

/- SKELETON · inv_reachable   (milestone: `Inv` holds in every reachable state)
  1. Induction on the run, from `init` forwards:                                   R3
     Checkpoint: two goals, `Inv init` and `Inv c✝`. The second has `ih : Inv b✝` for the state before the last step.
  2. The start: compute with the definitions of `Inv` and `init`:                  R4
  3. The last step: inv_step
-/
-- MILESTONE (optional: change or delete)
theorem inv_reachable {s : St} (h : Relation.ReflTransGen Step init s) : Inv s := by
  induction h with
  | refl => simp [Inv, init]
  | tail _ hs ih => exact inv_step hs ih

/- SKELETON · derived_rights_shrink
  1. Add `hI : Inv s` from inv_reachable:                                          have
  2. Induction on the chain from `c` up to `a`:                                    R5
     Checkpoint: two goals,
       `b✝ ∈ s.live ∧ s.obj c = s.obj b✝ ∧ s.rights c ⊆ s.rights b✝`   where `b✝` is the parent of `c`
       `c✝ ∈ s.live ∧ s.obj c = s.obj c✝ ∧ s.rights c ⊆ s.rights c✝`   where `c✝` is the parent of `b✝`,
     and in the second goal `ih` says the same about `b✝`.
  3. One link: `hI` for `c` and its parent:                                        R6
  4. One more link: take `ih` apart, use `hI` for `b✝` and its parent `c✝`:        R7, R6, R7
     then join each fact from `ih` with the matching new one:                      R8
-/
-- BEGIN SPEC
theorem derived_rights_shrink (s : St) (h : Relation.ReflTransGen Step init s) (c a : CapId)
    (hc : c ∈ s.live) (ha : Relation.TransGen (fun x y => s.parent x = some y) c a) :
    a ∈ s.live ∧ s.obj c = s.obj a ∧ s.rights c ⊆ s.rights a :=
-- END SPEC
  by
  have hI : Inv s := inv_reachable h
  induction ha with
  | single hp => exact hI c hc _ hp
  | tail _ hp ih =>
    obtain ⟨hb, ho, hr⟩ := ih
    obtain ⟨ha, ho', hr'⟩ := hI _ hb _ hp
    exact ⟨ha, ho.trans ho', hr.trans hr'⟩

end M362

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The theorem itself is awkward to carry through a run, because it is about chains. Find a fact about each live
    cap and its direct parent that survives both actions. When `derive` fills a free slot, how do you know
    that no live cap still has that slot as its parent?
H2. `Inv` needs the three claims of the theorem, for the direct parent only, and only for live caps: a deleted cap
    keeps its old `parent` entry. Then there are two inductions: over the run (R3; both kinds of step by R1, R2) and over
    the chain (R5; one use of `Inv` per link by R6, joined by R7, R8).
H3. `Inv s` is `∀ c ∈ s.live, ∀ p, s.parent c = some p → p ∈ s.live ∧ s.obj c = s.obj p ∧ s.rights c ⊆ s.rights p`.
    The step: `cases hs <;> grind [Inv]`. The last link of a chain: `hI _ hb _ hp`, with `hb : b✝ ∈ s.live` from
    `ih` and `hp : s.parent b✝ = some c✝` from the induction.
-/
