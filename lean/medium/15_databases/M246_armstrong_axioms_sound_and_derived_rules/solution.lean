/- M246 | Armstrong's axioms: soundness and derived rules | 15-20 min | functional dependency, inductive predicate, rule induction, derivation trees, Finset.mem_union, rw at, mathlib
GOAL
  `A` is a type of attributes (column names) and `V` a type of values. A tuple (row) is a function
  `t : A → V`, and a relation (table) is a set of tuples `R : Set (A → V)`. For attribute sets
  `X Y : Finset A`, the functional dependency X → Y holds in `R` (`SatFD R X Y`) if any two tuples of `R`
  that agree on `X` also agree on `Y`. (X → Y is a dependency, not Lean's `→`.) `F` is a list of
  dependencies, each stored as a pair `(X, Y)`. `Derives F X Y` says that X → Y can be derived from `F` with
  Armstrong's rules: reflexivity, augmentation and transitivity. `X ∪ Z` is the union of attribute sets.
  Prove that the rules are sound: what they derive holds in every relation that satisfies `F`. Then derive
  three more rules from them: decomposition, pseudotransitivity and union.

BANNED: grind, aesop, try?, solve_by_elim

GUIDE
  Entries R1–R15: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M246

-- BEGIN SPEC
/-- The tuples `t` and `u` have the same value at every attribute in `X`. -/
def Agree {A V : Type} (X : Finset A) (t u : A → V) : Prop :=
  ∀ a ∈ X, t a = u a

/-- `R` satisfies the functional dependency X → Y: any two tuples of `R` that agree on `X` agree
on `Y`. -/
def SatFD {A V : Type} (R : Set (A → V)) (X Y : Finset A) : Prop :=
  ∀ t ∈ R, ∀ u ∈ R, Agree X t u → Agree Y t u

/-- `R` satisfies every dependency in the list `F`. The pair `fd = (X, Y)` stands for X → Y, so
`fd.1` is the left side and `fd.2` the right side. -/
def SatAll {A V : Type} (R : Set (A → V)) (F : List (Finset A × Finset A)) : Prop :=
  ∀ fd ∈ F, SatFD R fd.1 fd.2

/-- `Derives F X Y`: the dependency X → Y follows from the list `F` by the four rules below. -/
inductive Derives {A : Type} [DecidableEq A] (F : List (Finset A × Finset A)) :
    Finset A → Finset A → Prop
  /-- a dependency listed in `F` -/
  | mem {X Y : Finset A} (h : (X, Y) ∈ F) : Derives F X Y
  /-- reflexivity: X → Y when `Y` is a part of `X` -/
  | refl {X Y : Finset A} (h : Y ⊆ X) : Derives F X Y
  /-- augmentation: add the same attributes `Z` to both sides -/
  | augment {X Y : Finset A} (Z : Finset A) (h : Derives F X Y) : Derives F (X ∪ Z) (Y ∪ Z)
  /-- transitivity: chain X → Y and Y → Z -/
  | trans {X Y Z : Finset A} (h₁ : Derives F X Y) (h₂ : Derives F Y Z) : Derives F X Z
-- END SPEC

/- SKELETON · derives_sound
  1. Fix the two tuples first: introduce `t`, `u`, their memberships in `R`,
     and `hX`. Stop there:                                                    R1
       hX : Agree X t u ⊢ Agree Y t u
  2. Induct on the derivation `h`, one case per rule. `hX` goes along:        R2, R3
  3. mem: get the dependency from `hR`, then use it on `t`, `u` and `hX`:     R4 → R5
       checkpoint   e : SatFD R (X✝, Y✝).1 (X✝, Y✝).2
  4. refl: introduce the attribute `a`, move it to the larger set, use `hX`:  R1 → R6 → R5
  5. augment: introduce `a`; it lies in the old right side or in `Z`:         R1 → R7
       old right side: use `ih`; its premise is a new goal:                   R9
         checkpoint   ⊢ Agree X✝ t u
         open it, then use `hX` on the larger set:                            R1 → R8 → R5
       `Z`: `hX` answers directly:                                            R8 → R5
  6. trans: chain the two induction hypotheses                                R3
-/
-- BEGIN SPEC
theorem derives_sound {A V : Type} [DecidableEq A] {F : List (Finset A × Finset A)} {X Y : Finset A}
    (h : Derives F X Y) (R : Set (A → V)) (hR : SatAll R F) : SatFD R X Y :=
-- END SPEC
  by
    intro t ht u hu hX
    -- WHY: `hX` mentions the index `X`, so `induction` carries it into every case and every `ih`
    induction h with
    | mem h =>
      have e := hR _ h
      exact e t ht u hu hX
    | refl hYX =>
      intro a haY
      exact hX a (hYX haY)
    | augment Z h ih =>
      intro a ha
      rcases Finset.mem_union.mp ha with haY | haZ
      · refine ih ?_ a haY
        intro b hb
        exact hX b (Finset.mem_union_left Z hb)
      · exact hX a (Finset.mem_union_right _ haZ)
    | trans h₁ h₂ ih₁ ih₂ => exact ih₂ (ih₁ hX)

/- SKELETON · derives_decomposition
  1. Chain `h` with a dependency that is still to be derived:                 R10
       checkpoint   ⊢ Derives F (Y ∪ Z) Y
  2. Which rule gives it for free? Apply that rule backwards:                 R11
       checkpoint   ⊢ Y ⊆ Y ∪ Z
  3. Close the inclusion:                                                     R12
-/
-- BEGIN SPEC
theorem derives_decomposition {A : Type} [DecidableEq A] {F : List (Finset A × Finset A)}
    {X Y Z : Finset A} (h : Derives F X (Y ∪ Z)) : Derives F X Y :=
-- END SPEC
  by
    refine h.trans ?_
    apply Derives.refl
    exact Finset.subset_union_left

/- SKELETON · derives_pseudotrans
  1. Make the right side of `h₁` equal to the left side of `h₂`:              R13
       checkpoint   h : Derives F (X ∪ W) (Y ∪ W)
  2. Chain the two:                                                           R10
-/
-- BEGIN SPEC
theorem derives_pseudotrans {A : Type} [DecidableEq A] {F : List (Finset A × Finset A)}
    {X Y Z W : Finset A} (h₁ : Derives F X Y) (h₂ : Derives F (Y ∪ W) Z) : Derives F (X ∪ W) Z :=
-- END SPEC
  by
    have h := h₁.augment W
    exact h.trans h₂

/- SKELETON · derives_union
  1. The plan is a chain of two dependencies through a middle set that contains both `X` and `Y`.
  2. First link, from `h₁`: the left side must stay `X`:                      R13 → R14 → R15
       checkpoint   hXY : Derives F X (X ∪ Y)
  3. Second link, from `h₂`: the left side must be the middle set:            R13 → R15
       checkpoint   hYZ : Derives F (X ∪ Y) (Y ∪ Z)
  4. Chain them:                                                              R10
-/
-- BEGIN SPEC
theorem derives_union {A : Type} [DecidableEq A] {F : List (Finset A × Finset A)}
    {X Y Z : Finset A} (h₁ : Derives F X Y) (h₂ : Derives F X Z) : Derives F X (Y ∪ Z) :=
-- END SPEC
  by
    have hXY := h₁.augment X
    rw [Finset.union_self, Finset.union_comm Y X] at hXY
    have hYZ := h₂.augment Y
    rw [Finset.union_comm Z Y] at hYZ
    exact hXY.trans hYZ

end M246

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Soundness is an induction on the derivation, not on `F` or on the sets (R2). For the other three
    theorems no induction is needed: a derivation is a tree, and you build it from the given ones with
    the rules (R10, R11, R13). For the union rule, ask what augmenting a dependency by its own left
    side gives.
H2. Soundness: `intro t ht u hu hX` before `induction h with` (R1, R2, R3). In `augment`, split `a ∈ Y ∪ Z`
    with `Finset.mem_union` (R7), then use `ih` (R9) or `hX` (R5) with `Finset.mem_union_left` and
    `Finset.mem_union_right` (R8). Union: augment `h₁` by `X` and `h₂` by `Y`; repair the sets with
    `Finset.union_self` and `Finset.union_comm` (R14, R15), then chain (R10).
H3. In the first half of `augment`: `refine ih ?_ a haY`, then `intro b hb`, then
    `exact hX b (Finset.mem_union_left Z hb)`. For the union rule:
    `have hXY := h₁.augment X`, then `rw [Finset.union_self, Finset.union_comm Y X] at hXY`; the second
    link is `h₂.augment Y` with `Finset.union_comm Z Y`.
-/
