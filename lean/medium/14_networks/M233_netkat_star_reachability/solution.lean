/- M233 | Multi-hop forwarding with NetKAT star | 15-20 min | networks, NetKAT, Kleene star, reachability, isolation, Set, ⋃ n, Set.iUnion_subset, Function.iterate, induction, Set.mem_iUnion, Function.update_of_ne, mathlib
GOAL
  NetKAT is a small language for what network switches do to a packet. A packet `pk` is a record of
  header fields: `pk f` is the number stored in field `f`. A policy maps one packet to the SET of
  packets it outputs, `sem p pk` (`∅` means dropped, two elements mean two copies):
    `drop` outputs nothing, `skip` outputs `pk` unchanged,
    `test f v` (NetKAT's `f = v`) keeps `pk` if field `f` holds `v`, and drops it otherwise,
    `mod f v` (NetKAT's `f ← v`) outputs `pk` with `v` written into field `f`,
    `union p q` (`p + q`) outputs what `p` outputs and what `q` outputs,
    `seq p q` (`p ; q`) runs `q` on every packet that `p` outputs,
    `star p` (`p*`) outputs everything that 0, 1, 2, … runs of `p` in a row can output.
  The network is a line of three switches, 0 → 1 → 2. Field `sw` holds the switch where the packet is
  now, field `vlan` holds the virtual network it belongs to. `hop` moves a packet one switch forward,
  so `star hop` is forwarding over any number of hops.
  1. `star_induct`: a set that contains `pk` and that `p` never leaves contains all of `sem (star p) pk`.
  2. `reach`: a packet at switch 0 can arrive at switch 2, with no other field changed.
  3. `isolation`: however many hops it takes, a packet keeps its `vlan` and stays on switches 0 to 2.

GUIDE
  Entries R1–R17: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M233

-- BEGIN SPEC
/-- A packet: the value of every header field. `F` is the type of field names. -/
abbrev Packet (F : Type) := F → ℕ

/-- Policies. -/
inductive Pol (F : Type) where
  | drop
  | skip
  | test (f : F) (v : ℕ)
  | mod (f : F) (v : ℕ)
  | union (p q : Pol F)
  | seq (p q : Pol F)
  | star (p : Pol F)

/-- The set of packets that a policy outputs on one input packet.
For `star p`: start from `{pk}` and run `p` on every packet of the set, `n` times in a row
(`g^[n]` is `g` applied `n` times). The output is the union of these sets over all `n`. -/
def sem {F : Type} [DecidableEq F] : Pol F → Packet F → Set (Packet F)
  | .drop, _ => ∅
  | .skip, pk => {pk}
  | .test f v, pk => if pk f = v then {pk} else ∅
  | .mod f v, pk => {Function.update pk f v}
  | .union p q, pk => sem p pk ∪ sem q pk
  | .seq p q, pk => ⋃ x ∈ sem p pk, sem q x
  | .star p, pk => ⋃ n, (fun S => ⋃ x ∈ S, sem p x)^[n] {pk}
-- END SPEC

/- SKELETON · star_induct
  Replace the `sorry` by `by` and indented tactics (the same holds for the other two theorems).
  1. Replace `sem (.star p) pk` by its definition:                          R1
     (step 2 also works without this; it shows you what the goal really is)
  2. One big union inside `S` → each set of the union inside `S`:           R2, intro n
       ⊢ (fun S => ⋃ x ∈ S, sem p x)^[n] {pk} ⊆ S
     (the `S` after `fun` is that function's own variable, not your set `S`)
  3. Induction on the number of runs `n`:                                   R3
     zero    no run at all: only `pk` is left, and `h0` is about `pk`       R4 → R5
     succ    split off the LAST run:                                        R6
               ⊢ ⋃ x ∈ (fun S => ⋃ x ∈ S, sem p x)^[n] {pk}, sem p x ⊆ S
             take one packet `x` of the earlier set, `hx`:                  R7, intro x hx
               ⊢ sem p x ⊆ S
             `ih` puts `x` in `S`; `hS` then finishes:                      R8
-/
-- BEGIN SPEC
/-- `p` never leaves `S`: from a packet in `S` it only outputs packets in `S`. Then neither does `p*`. -/
theorem star_induct {F : Type} [DecidableEq F] (p : Pol F) (pk : Packet F) (S : Set (Packet F))
    (h0 : pk ∈ S) (hS : ∀ x ∈ S, sem p x ⊆ S) : sem (.star p) pk ⊆ S :=
-- END SPEC
  by
  simp only [sem]
  apply Set.iUnion_subset
  intro n
  induction n with
  | zero =>
    rw [Function.iterate_zero_apply]
    rw [Set.singleton_subset_iff]
    exact h0
  | succ n ih =>
    -- WHY: the primed lemma puts the last run outside, where `hS` can use it
    rw [Function.iterate_succ_apply']
    apply Set.iUnion₂_subset
    intro x hx
    exact hS x (ih hx)

-- BEGIN SPEC
/-- Header field 0: the switch where the packet is now. -/
abbrev sw : Fin 2 := 0

/-- Header field 1: the virtual network the packet belongs to. -/
abbrev vlan : Fin 2 := 1

/-- One hop on the line 0 → 1 → 2: `sw = 0 ; sw ← 1  +  sw = 1 ; sw ← 2`.
A packet at any other switch is dropped. -/
def hop : Pol (Fin 2) :=
  .union (.seq (.test sw 0) (.mod sw 1)) (.seq (.test sw 1) (.mod sw 2))
-- END SPEC

/- SKELETON · reach
  1. Unfold `star`, and turn "in the union over `n`" into "there is an `n`":   R1, R9
       ⊢ ∃ i, Function.update pk sw 2 ∈ (fun S => ⋃ x ∈ S, sem hop x)^[i] {pk}
  2. Give the number of hops from switch 0 to switch 2:                       R10
  3. Let `simp` run that many hops. It needs both definitions and `h`:        R11
-/
-- BEGIN SPEC
theorem reach (pk : Packet (Fin 2)) (h : pk sw = 0) :
    Function.update pk sw 2 ∈ sem (.star hop) pk :=
-- END SPEC
  by
  simp only [sem, Set.mem_iUnion]
  refine ⟨2, ?_⟩
  simp [sem, hop, h]

/- SKELETON · isolation
  1. State the claim as a subset, with the set of all "good" packets on the right:   R12
       hsub : sem (.star hop) pk ⊆ {x | x vlan = pk vlan ∧ x sw ≤ 2}
     Prove `hsub` with steps 2–5; it is also the whole theorem (step 6).
  2. `apply star_induct` leaves its two hypotheses as goals:
       ⊢ pk ∈ {x | x vlan = pk vlan ∧ x sw ≤ 2}
       ⊢ ∀ x ∈ {x | x vlan = pk vlan ∧ x sw ≤ 2}, sem hop x ⊆ {x | x vlan = pk vlan ∧ x sw ≤ 2}
  3. First goal: a pair of proofs:                                          R13
  4. Second goal: name a good packet `x` and an output `y` of one hop:      R14
     Evaluate the hop in `hy : y ∈ sem hop x`:                              R11 (with `at hy`)
       hy : x sw = 0 ∧ y = Function.update x sw 1 ∨ x sw = 1 ∧ y = Function.update x sw 2
     One case per link, with `y` replaced by the updated packet:            R15
  5. In each case prove the two parts separately (`constructor`):
       vlan    a hop writes `sw`, so `vlan` still has its old value         R16, then hv
               (Lean also accepts `hv` directly, because it can compute this read)
       sw      read back the value just written, then compare numbers       R17, omega
               (`2 ≤ 2` needs no `omega`: `rw` closes it by itself)
  6. Close the theorem with `hsub`:                                         R12
-/
-- BEGIN SPEC
theorem isolation (pk : Packet (Fin 2)) (h : pk sw ≤ 2) :
    ∀ x ∈ sem (.star hop) pk, x vlan = pk vlan ∧ x sw ≤ 2 :=
-- END SPEC
  by
  have hsub : sem (.star hop) pk ⊆ {x | x vlan = pk vlan ∧ x sw ≤ 2} := by
    apply star_induct
    · exact ⟨rfl, h⟩
    · rintro x ⟨hv, hs⟩ y hy
      simp [sem, hop] at hy
      rcases hy with ⟨h0, rfl⟩ | ⟨h1, rfl⟩
      · constructor
        · rw [Function.update_of_ne (by decide)]
          exact hv
        · rw [Function.update_self]
          omega
      · constructor
        · rw [Function.update_of_ne (by decide)]
          exact hv
        · rw [Function.update_self]
  exact hsub

end M233

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. `star` is a union over the number of runs `n`. To show that ALL its packets are in `S`, do induction
    on `n` (R3). To show that ONE packet is in it, choose `n` (R10). For `isolation` do no new
    induction: use `star_induct`, with the packets that satisfy the claim as the set `S`.
H2. star_induct: R1, R2, then R3. The successor case needs the last run on the outside (R6), so that
    `hS` applies to a packet that `ih` already puts in `S` (R7, R8).
    reach: R1 with R9, two hops (R10), then `simp` with `sem`, `hop` and `h` (R11).
    isolation: R12, `apply star_induct`, R13, R14, R11 at `hy`, R15, then R16 and R17.
H3. star_induct, successor case: `rw [Function.iterate_succ_apply']`, `apply Set.iUnion₂_subset`,
    `intro x hx`, `exact hS x (ih hx)`.
    reach: the number of hops is 2, so `refine ⟨2, ?_⟩` once the goal starts with `∃`; the last `simp`
    gets both definitions and the hypothesis on `pk sw`.
    isolation: `rintro x ⟨hv, hs⟩ y hy`, `simp [sem, hop] at hy`,
    `rcases hy with ⟨h0, rfl⟩ | ⟨h1, rfl⟩`; for `vlan` use `rw [Function.update_of_ne (by decide)]`.
-/
