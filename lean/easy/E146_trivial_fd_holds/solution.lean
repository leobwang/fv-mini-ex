/- E146 | Trivial functional dependencies hold | 1-2 min | functional dependency, Agree, SatFD, Finset subset, bounded ∀, intro, mathlib
GOAL
  `A` is a type of attributes (column names) and `V` a type of values. A tuple (row) is a function
  `t : A → V`, and a relation (table) is a set of tuples `R : Set (A → V)`. Two tuples `t`, `u` agree on
  an attribute set `X : Finset A` (`Agree X t u`) if `t a = u a` for every `a ∈ X`. `R` satisfies the
  functional dependency X → Y (`SatFD R X Y`) if any two tuples of `R` that agree on `X` also agree on `Y`.
  Prove that a trivial dependency, one with `Y ⊆ X`, holds in every relation (Armstrong's reflexivity rule).

GUIDE
  Entries R1–R4: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace E146

-- BEGIN SPEC
/-- The tuples `t` and `u` have the same value at every attribute in `X`. -/
def Agree {A V : Type} (X : Finset A) (t u : A → V) : Prop :=
  ∀ a ∈ X, t a = u a

/-- `R` satisfies the functional dependency X → Y: any two tuples of `R` that agree on `X` agree
on `Y`. -/
def SatFD {A V : Type} (R : Set (A → V)) (X Y : Finset A) : Prop :=
  ∀ t ∈ R, ∀ u ∈ R, Agree X t u → Agree Y t u
-- END SPEC

/- SKELETON · trivial_fd_holds
  1. Open `SatFD`: introduce `t`, `u`, their memberships in `R`, and `h`:    R1, R2
       h : Agree X t u ⊢ Agree Y t u
  2. Open `Agree` in the goal: introduce the attribute `a` and `haY`:        R1, R2
       haY : a ∈ Y ⊢ t a = u a
  3. Move `a` from the smaller set to the larger one with `hYX`:             R3
       haX : a ∈ X
  4. Use `h` at the attribute `a`:                                           R4
-/
-- BEGIN SPEC
theorem trivial_fd_holds {A V : Type} (R : Set (A → V)) {X Y : Finset A} (hYX : Y ⊆ X) :
    SatFD R X Y :=
-- END SPEC
  by
    intro t _ u _ h a haY
    exact h a (hYX haY)

end E146

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. `SatFD` and `Agree` are both `∀` statements behind a name, and `intro` sees through the names
    (R1, R2). Keep introducing until the goal is an equation between two values.
H2. You then have `h : Agree X t u` and `haY : a ∈ Y`, and must show `t a = u a`. `h` answers for
    attributes in `X`, so turn `haY` into `a ∈ X` with `hYX` (R3), then apply `h` (R4).
H3. After `intro t ht u hu h a haY`, the membership is `hYX haY : a ∈ X`, and `h` takes `a` and then
    that proof.
-/
