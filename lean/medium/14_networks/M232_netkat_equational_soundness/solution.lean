/- M232 | A NetKAT-style equational theory is sound | 15-20 min | networks, NetKAT, inductive equivalence, rule induction, Set, ⋃ x ∈ s, funext, ext, rintro, Function.update_of_ne, Function.update_comm, split_ifs, Eqv.trans chains, mathlib
GOAL
  NetKAT is a small language for what a network switch does to a packet. A packet `pk` is a record of
  header fields: `pk f` is the number stored in field `f`. A policy maps one packet to the SET of
  packets it outputs, `sem p pk` (`∅` means dropped, two elements mean two copies):
    `drop` outputs nothing, `skip` outputs `pk` unchanged,
    `test f v` (NetKAT's `f = v`) keeps `pk` if field `f` holds `v`, and drops it otherwise,
    `mod f v` (NetKAT's `f ← v`) outputs `pk` with `v` written into field `f`,
    `union p q` (`p + q`) outputs what `p` outputs and what `q` outputs,
    `seq p q` (`p ; q`) runs `q` on every packet that `p` outputs.
  `Eqv p q` (`p ≡ q`) says that a list of rewrite rules turns `p` into `q`; it never mentions packets.
  1. `sound`: the rules are correct. If `p ≡ q`, then `p` and `q` output the same set on every packet.
  2. `p₁_eqv_p₂`: use the rules to show that both tests in `(dst ← 5 ; port ← 80) ; (dst = 5 + dst = 6)`
     can be removed: it is `≡ port ← 80 ; dst ← 5`.
  Two sittings are possible: finish `sound` first. `p₁_eqv_p₂` does not use it: it only chains the rules.
BANNED: grind, aesop, try?

GUIDE
  Entries R1–R24: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M232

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

/-- `Eqv p q`: the rules below turn `p` into `q`. -/
inductive Eqv {F : Type} : Pol F → Pol F → Prop where
  -- `≡` is an equivalence relation, and a rule may be used inside a larger policy
  | refl (p : Pol F) : Eqv p p
  | symm {p q : Pol F} (h : Eqv p q) : Eqv q p
  | trans {p q r : Pol F} (h₁ : Eqv p q) (h₂ : Eqv q r) : Eqv p r
  | union_congr {p p' q q' : Pol F} (h₁ : Eqv p p') (h₂ : Eqv q q') :
      Eqv (.union p q) (.union p' q')
  | seq_congr {p p' q q' : Pol F} (h₁ : Eqv p p') (h₂ : Eqv q q') :
      Eqv (.seq p q) (.seq p' q')
  -- (p ; q) ; r ≡ p ; (q ; r)
  | seq_assoc (p q r : Pol F) : Eqv (.seq (.seq p q) r) (.seq p (.seq q r))
  -- p ; (q + r) ≡ p ; q + p ; r
  | seq_union (p q r : Pol F) : Eqv (.seq p (.union q r)) (.union (.seq p q) (.seq p r))
  -- p + drop ≡ p
  | union_drop (p : Pol F) : Eqv (.union p .drop) p
  -- drop ; p ≡ drop
  | drop_seq (p : Pol F) : Eqv (.seq .drop p) .drop
  -- f ← v ; f = v ≡ f ← v
  | mod_test (f : F) (v : ℕ) : Eqv (.seq (.mod f v) (.test f v)) (.mod f v)
  -- f ← v ; f = w ≡ drop, for v ≠ w
  | mod_test_ne (f : F) {v w : ℕ} (h : v ≠ w) : Eqv (.seq (.mod f v) (.test f w)) .drop
  -- f ← v ; g = w ≡ g = w ; f ← v, for f ≠ g
  | mod_test_comm {f g : F} (h : f ≠ g) (v w : ℕ) :
      Eqv (.seq (.mod f v) (.test g w)) (.seq (.test g w) (.mod f v))
  -- f ← v ; g ← w ≡ g ← w ; f ← v, for f ≠ g
  | mod_comm {f g : F} (h : f ≠ g) (v w : ℕ) :
      Eqv (.seq (.mod f v) (.mod g w)) (.seq (.mod g w) (.mod f v))
-- END SPEC

/- SKELETON · sound
  In both theorems, replace the `sorry` after `-- END SPEC` by `by` and indented tactics.
  1. Induction on the derivation `h`: one goal per rule of `Eqv`:                             R1
  2. refl: both sides are the same policy (`rfl`).  symm, trans: chain the `ih`s:             R2
  3. seq_assoc, union_drop, drop_seq: one packet `pk`, then let `simp` do the rest:      R3 → R5
  4. Every other rule: one packet `pk`, then evaluate `sem`, then the steps below:       R3 → R4
     (seq_union: one packet `pk`, then R7, before you evaluate, see 6.)
  5. union_congr, seq_congr: rewrite with both `ih`s:                                         R6
       checkpoint (seq_congr)   ⊢ ⋃ x ∈ sem p✝ pk, sem q✝ x = ⋃ x ∈ sem p'✝ pk, sem q'✝ x
  6. seq_union: compare the two sets element by element:                 R3 → R7 → R8 with `sem`
       checkpoint   ⊢ (∃ i ∈ sem p pk, x ∈ sem q i ∨ x ∈ sem r i) ↔
                        (∃ i ∈ sem p pk, x ∈ sem q i) ∨ ∃ i ∈ sem p pk, x ∈ sem r i
     Then, in each direction, take the packet out and put it back:   R9 → R10, R11 → R12, R13
  7. mod_test, mod_test_ne: the first policy outputs a single packet. Put it in, read the
     field just written, and pick the branch of the `if`:                       R15 → R16 → R19
       checkpoint (mod_test)    ⊢ (⋃ x ∈ {Function.update pk f v}, if x f = v then {x} else ∅) =
                                    {Function.update pk f v}
  8. mod_test_comm: put the packet in. The test reads a field that was NOT written.
     Then split on the outcome of the test:                                     R15 → R17 → R20
       checkpoint, passed       hw : pk g✝ = w
                                ⊢ {Function.update pk f✝ v} = ⋃ x ∈ {pk}, {Function.update x f✝ v}
                                                                                              R15
       checkpoint, failed       ⊢ ∅ = ⋃ x ∈ ∅, {Function.update x f✝ v}                       R14
  9. mod_comm: put the packets in, on both sides, then swap the two writes:   R15 → R15 → R18
-/
-- BEGIN SPEC
theorem sound {F : Type} [DecidableEq F] {p q : Pol F} (h : Eqv p q) : sem p = sem q :=
-- END SPEC
  by
    induction h with
    | refl p => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | seq_assoc | union_drop | drop_seq => funext pk; simp [sem]
    | union_congr _ _ ih₁ ih₂ | seq_congr _ _ ih₁ ih₂ =>
      funext pk
      simp only [sem]
      rw [ih₁, ih₂]
    | seq_union p q r =>
      funext pk
      ext x
      simp only [sem, Set.mem_iUnion, exists_prop, Set.mem_union]
      constructor
      · rintro ⟨y, hy, hx | hx⟩
        · exact Or.inl ⟨y, hy, hx⟩
        · exact Or.inr ⟨y, hy, hx⟩
      · rintro (⟨y, hy, hx⟩ | ⟨y, hy, hx⟩)
        · exact ⟨y, hy, Or.inl hx⟩
        · exact ⟨y, hy, Or.inr hx⟩
    | mod_test f v =>
      funext pk
      simp only [sem]
      rw [Set.biUnion_singleton, Function.update_self, if_pos rfl]
    | mod_test_ne f hvw =>
      funext pk
      simp only [sem]
      rw [Set.biUnion_singleton, Function.update_self, if_neg hvw]
    | mod_test_comm hfg v w =>
      funext pk
      simp only [sem]
      -- WHY: `update_of_ne` wants "field read ≠ field written", which is `g ≠ f`.
      rw [Set.biUnion_singleton, Function.update_of_ne hfg.symm]
      split_ifs with hw
      · rw [Set.biUnion_singleton]
      · rw [Set.biUnion_empty]
    | mod_comm hfg v w =>
      funext pk
      simp only [sem]
      rw [Set.biUnion_singleton, Set.biUnion_singleton, Function.update_comm hfg]

-- BEGIN SPEC
/-- Packets with two header fields. Field 0 is the destination. -/
abbrev dst : Fin 2 := 0
/-- Field 1 is the port. -/
abbrev port : Fin 2 := 1

/-- `(dst ← 5 ; port ← 80) ; (dst = 5 + dst = 6)` -/
def p₁ : Pol (Fin 2) :=
  .seq (.seq (.mod dst 5) (.mod port 80)) (.union (.test dst 5) (.test dst 6))

/-- `port ← 80 ; dst ← 5` -/
def p₂ : Pol (Fin 2) := .seq (.mod port 80) (.mod dst 5)
-- END SPEC

/- SKELETON · p₁_eqv_p₂
  Write A for `dst ← 5` and B for `port ← 80`. The plan: (A ; B) ; (dst = 5 + dst = 6)
    ≡ (A ; B) ; dst = 5  +  (A ; B) ; dst = 6   ≡   A ; B  +  drop   ≡   A ; B   ≡   B ; A
  Each `≡` is one rule, applied with R21. The middle one needs two facts, one per test. Both start
  by moving the test next to the write to the same field, so prove that first, for any value `w`.
  1. have move (w : ℕ) : Eqv (.seq (.seq (.mod dst 5) (.mod port 80)) (.test dst w))
                             (.seq (.seq (.mod dst 5) (.test dst w)) (.mod port 80))
       regroup to A ; (B ; test)                      R21 with seq_assoc
       swap B and the test, inside the second part    R21 with R22 and mod_test_comm
         checkpoint   ⊢ Eqv ((Pol.mod dst 5).seq ((Pol.test dst w).seq (Pol.mod port 80)))
                          (((Pol.mod dst 5).seq (Pol.test dst w)).seq (Pol.mod port 80))
       regroup to (A ; test) ; B                      R23 with seq_assoc (`exact`)
  2. have h5 : Eqv (.seq (.seq (.mod dst 5) (.mod port 80)) (.test dst 5))
                   (.seq (.mod dst 5) (.mod port 80))
       move the test                                  R21 with `move 5`
       remove it, inside the first part               R22 with mod_test (`exact`)
     have h6 : Eqv (.seq (.seq (.mod dst 5) (.mod port 80)) (.test dst 6)) .drop
       move the test                                  R21 with `move 6`
       the write and the test contradict each other   R21 with R22 and mod_test_ne
         checkpoint   ⊢ Eqv (Pol.drop.seq (Pol.mod port 80)) Pol.drop
       nothing goes into B                            drop_seq (`exact`)
  3. Replace `p₁` and `p₂` by their definitions, so that the goal shows them (R24). Then follow
     the plan:
       seq_union                                      R21
       h5 and h6, one on each side of the `+`         R21 with R22
         checkpoint   ⊢ Eqv (((Pol.mod dst 5).seq (Pol.mod port 80)).union Pol.drop)
                          ((Pol.mod port 80).seq (Pol.mod dst 5))
       union_drop                                     R21
       mod_comm                                       `exact`
-/
-- BEGIN SPEC
theorem p₁_eqv_p₂ : Eqv p₁ p₂ :=
-- END SPEC
  by
    have move (w : ℕ) : Eqv (.seq (.seq (.mod dst 5) (.mod port 80)) (.test dst w))
        (.seq (.seq (.mod dst 5) (.test dst w)) (.mod port 80)) := by
      refine .trans (.seq_assoc _ _ _) ?_
      refine .trans (.seq_congr (.refl _) (.mod_test_comm (by decide) _ _)) ?_
      exact .symm (.seq_assoc _ _ _)
    have h5 : Eqv (.seq (.seq (.mod dst 5) (.mod port 80)) (.test dst 5))
        (.seq (.mod dst 5) (.mod port 80)) := by
      refine .trans (move 5) ?_
      exact .seq_congr (.mod_test _ _) (.refl _)
    have h6 : Eqv (.seq (.seq (.mod dst 5) (.mod port 80)) (.test dst 6)) .drop := by
      refine .trans (move 6) ?_
      refine .trans (.seq_congr (.mod_test_ne _ (by decide)) (.refl _)) ?_
      exact .drop_seq _
    unfold p₁ p₂
    refine .trans (.seq_union _ _ _) ?_
    refine .trans (.union_congr h5 h6) ?_
    refine .trans (.union_drop _) ?_
    exact .mod_comm (by decide) _ _

end M232

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Part 1: the hypothesis `h : Eqv p q` is a derivation. Go through the rules that could have been
    used last (R1); each case is a small fact about sets of packets. Part 2: packets play no role.
    A test can only be removed next to a write to its own field, so first move it past `port ← 80`.
H2. Part 1: in the congruence cases the `ih`s are equations between functions, so `rw` works under
    `⋃` (R6). In the write and test cases, one of the two policies outputs exactly one packet, so the
    union goes away (R15). Only then can you read a field (R16, R17).
    Part 2: seq_assoc, mod_test_comm, seq_assoc backwards bring the test next to `dst ← 5` (R21–R23).
H3. Part 1, mod_test_comm: `rw [Set.biUnion_singleton, Function.update_of_ne hfg.symm]`, then
    `split_ifs with hw`; seq_union, first direction: `rintro ⟨y, hy, hx | hx⟩`, then
    `exact Or.inl ⟨y, hy, hx⟩` and `exact Or.inr ⟨y, hy, hx⟩`.
    Part 2, the swap inside: `refine .trans (.seq_congr (.refl _) (.mod_test_comm (by decide) _ _)) ?_`,
    and the regrouping after it: `exact .symm (.seq_assoc _ _ _)`.
-/
