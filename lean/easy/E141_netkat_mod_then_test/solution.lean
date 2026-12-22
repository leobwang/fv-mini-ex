/- E141 | NetKAT: a write followed by its own test | 2-3 min | Set, ⋃ x ∈ s, funext, Set.biUnion_singleton, Function.update_self, if_pos, mathlib
GOAL
  NetKAT is a small language for what a network switch does to a packet. A packet `pk` is a record of
  header fields: `pk f` is the number stored in field `f`. A policy maps one packet to the SET of
  packets it outputs: `∅` means dropped, two elements mean two copies. `sem p pk` is the output of
  policy `p` on packet `pk`:
    `drop` outputs nothing, `skip` outputs `pk` unchanged,
    `test f v` (NetKAT's `f = v`) keeps `pk` if field `f` holds `v`, and drops it otherwise,
    `mod f v` (NetKAT's `f ← v`) outputs `pk` with `v` written into field `f`,
    `union p q` outputs what `p` outputs and what `q` outputs,
    `seq p q` (NetKAT's `p ; q`) runs `q` on every packet that `p` outputs.
  Prove the NetKAT axiom `f ← v ; f = v  ≡  f ← v`: a test for the value just written always passes.

GUIDE
  Entries R1–R5: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace E141

-- BEGIN SPEC
/-- A packet: the value of every header field. `F` is the type of field names. -/
abbrev Packet (F : Type) := F → ℕ

/-- Policies (no star). -/
inductive Pol (F : Type) where
  | drop
  | skip
  | test (f : F) (v : ℕ)
  | mod (f : F) (v : ℕ)
  | union (p q : Pol F)
  | seq (p q : Pol F)

/-- The set of packets that a policy outputs on one input packet. -/
def sem {F : Type} [DecidableEq F] : Pol F → Packet F → Set (Packet F)
  | .drop, _ => ∅
  | .skip, pk => {pk}
  | .test f v, pk => if pk f = v then {pk} else ∅
  | .mod f v, pk => {Function.update pk f v}
  | .union p q, pk => sem p pk ∪ sem q pk
  | .seq p q, pk => ⋃ x ∈ sem p pk, sem q x
-- END SPEC

/- SKELETON · mod_test
  1. Equal functions → equal outputs on one packet `pk`:                    R1
  2. Replace `sem` of each policy by its definition:                        R2
       ⊢ (⋃ x ∈ {Function.update pk f v}, if x f = v then {x} else ∅) = {Function.update pk f v}
  3. The union runs over a single packet: put that packet in for `x`:       R3
  4. Read back the field that was just written:                             R4
       ⊢ (if v = v then {Function.update pk f v} else ∅) = {Function.update pk f v}
  5. The test passes: keep the `then` branch:                               R5
-/
-- BEGIN SPEC
theorem mod_test {F : Type} [DecidableEq F] (f : F) (v : ℕ) :
    sem (.seq (.mod f v) (.test f v)) = sem (.mod f v) :=
-- END SPEC
  by
  funext pk
  simp only [sem]
  rw [Set.biUnion_singleton]
  rw [Function.update_self]
  rw [if_pos rfl]

end E141

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Both sides are functions of a packet, so fix the packet first (R1). How many packets does
    `mod f v` output, and what does its field `f` hold?
H2. After `simp only [sem]` (R2) the left side is a union over a one-element set. Rewrite it away
    (R3). Only then does the `if` talk about a concrete packet, whose field `f` you can read (R4).
H3. The rewrites are `Set.biUnion_singleton`, then `Function.update_self`, then `if_pos rfl`, in
    that order.
-/
