/- E183 | Two-stage lookup with Option.bind | 2-3 min | Option.bind, Option.bind_eq_some_iff, partial maps α → Option β, unfold
GOAL
  A virtual machine translates a memory address in two stages. The guest OS's table `gpt` sends a
  guest-virtual page `va` to a guest-physical page; the host's table `hpt` sends that page to a
  host-physical page. A table is a partial map: a lookup returns `some page`, or `none` for a page
  fault. `walk2 gpt hpt va` does both lookups in order, and a fault in either one is a fault.
  Prove: the walk returns page `pa` exactly when some guest-physical page `g` links the two lookups;
  and a guest fault makes the whole walk fault.
  Modeled subset of x86 nested paging (EPT/NPT): 16 guest-virtual pages, single-level tables. Left
  out: permissions, the TLB (the hardware's cache of translations), and the host lookups that the
  hardware makes to read the guest table itself.

GUIDE
  Entries R1–R4: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/

namespace E183

-- BEGIN SPEC
/-- The two-stage walk: look `va` up in the guest table, then the result in the host table. -/
def walk2 (gpt : Fin 16 → Option Nat) (hpt : Nat → Option Nat) (va : Fin 16) : Option Nat :=
  (gpt va).bind hpt
-- END SPEC

/- SKELETON · walk2_eq_some
  1. Replace `walk2` by its body:                                           R1
       ⊢ (gpt va).bind hpt = some pa ↔ ∃ g, gpt va = some g ∧ hpt g = some pa
  2. Say what it means for a `bind` to return `some pa`:                    R2
-/
-- BEGIN SPEC
theorem walk2_eq_some (gpt : Fin 16 → Option Nat) (hpt : Nat → Option Nat) (va : Fin 16) (pa : Nat) :
    walk2 gpt hpt va = some pa ↔ ∃ g, gpt va = some g ∧ hpt g = some pa :=
-- END SPEC
  by
    unfold walk2
    rw [Option.bind_eq_some_iff]

/- SKELETON · walk2_guest_fault
  1. Replace `walk2` by its body:                                           R1
       ⊢ (gpt va).bind hpt = none
  2. Put in the result of the guest lookup, which `h` gives:                R3
       ⊢ none.bind hpt = none
  3. A `bind` on `none` never calls its function:                           R4
-/
-- BEGIN SPEC
theorem walk2_guest_fault (gpt : Fin 16 → Option Nat) (hpt : Nat → Option Nat) (va : Fin 16)
    (h : gpt va = none) : walk2 gpt hpt va = none :=
-- END SPEC
  by
    unfold walk2
    rw [h]
    rw [Option.bind_none]

end E183

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Both statements hide a `bind` behind the name `walk2`. Make it visible first (R1).
H2. For `walk2_eq_some`, one library lemma says exactly when a `bind` returns `some` (R2). For
    `walk2_guest_fault`, use `h` to turn the first lookup into `none` (R3), then compute (R4).
H3. After `unfold walk2`, the first proof is `rw [Option.bind_eq_some_iff]`, and the second is
    `rw [h, Option.bind_none]`.
-/
