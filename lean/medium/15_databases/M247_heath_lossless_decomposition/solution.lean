/- M247 | Heath's theorem: lossless two-way decomposition | 15-20 min | functional dependency, lossless join, Set.ext, rintro, funext, Finset.mem_union, counterexample, mathlib
GOAL
  A table `R : Set (A → V)` is a set of rows, and a row `t : A → V` gives each attribute (column name)
  in `A` a value in `V`. Suppose you store `R` as two smaller tables: its columns `X` and its columns `Y`
  (`X Y : Finset A`). `natJoin R X Y` is what you get back by joining the two on their shared columns
  `X ∩ Y`. Show that no row of `R` is ever lost, whatever `X` and `Y` are. Prove Heath's theorem: if `X`
  and `Y` together cover every attribute and `R` satisfies the functional dependency X ∩ Y → Y (two rows
  equal on the shared columns are equal on all of `Y`), you get back exactly `R`. Then show
  that the dependency matters: with three columns `0, 1, 2`, split into `{0, 1}` and `{1, 2}`, some table
  does not survive the round trip.

BANNED: grind, try?

GUIDE
  Entries R1–R17: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M247

-- BEGIN SPEC
/-- The tuples `t` and `u` have the same value at every attribute in `X`. -/
def Agree {A V : Type} (X : Finset A) (t u : A → V) : Prop :=
  ∀ a ∈ X, t a = u a

/-- `R` satisfies the functional dependency X → Y: any two tuples of `R` that agree on `X` agree
on `Y`. -/
def SatFD {A V : Type} (R : Set (A → V)) (X Y : Finset A) : Prop :=
  ∀ t ∈ R, ∀ u ∈ R, Agree X t u → Agree Y t u

/-- The natural join of `R` cut down to the columns `X` and `R` cut down to the columns `Y`: the tuples
`t` whose `X`-part is the `X`-part of some row of `R`, and whose `Y`-part is the `Y`-part of some row
of `R`, possibly a different one. -/
def natJoin {A V : Type} (R : Set (A → V)) (X Y : Finset A) : Set (A → V) :=
  {t | (∃ u ∈ R, Agree X t u) ∧ (∃ w ∈ R, Agree Y t w)}
-- END SPEC

/- SKELETON · join_keeps_rows
  1. `⊆` is a statement about one row `t` of `R`: find `t` in the join.        R1
       checkpoint   ht : t ∈ R ⊢ t ∈ natJoin R X Y
  2. The join asks for a row of `R` that agrees with `t` on `X`, and for one
     that agrees with `t` on `Y`. The row `t` does both jobs:                  R2
  3. Each remaining goal `Agree _ t t`:                                        R3, rfl
-/
-- BEGIN SPEC
theorem join_keeps_rows {A V : Type} (R : Set (A → V)) (X Y : Finset A) : R ⊆ natJoin R X Y :=
-- END SPEC
  by
  intro t ht
  refine ⟨⟨t, ht, ?_⟩, t, ht, ?_⟩
  · intro a _
    rfl
  · intro a _
    rfl

/- SKELETON · heath
  1. Equality of sets → an "iff" about one row `t`, then its two directions:   R4 → R5
  2. First direction, "the join adds no row". Take the membership apart:       R6
       checkpoint   hu : u ∈ R, htu : Agree X t u, hw : w ∈ R, htw : Agree Y t w ⊢ t ∈ R
  3. `u` and `w` both equal `t` on the shared attributes, so they agree there:
       huw : Agree (X ∩ Y) u w                                                 R3 → R7 → R8 → R9
  4. `u` and `w` are rows of `R`, so the dependency applies to them:           R8
       hY : Agree Y u w
  5. `t` is the row `u`. Compare them at one attribute `a`:
       htu' : t = u                                                            R10
     `a` is in `X` or in `Y`, because the two cover everything:                R11 → R12
       in `X`: you have the equation already                                   R8
       in `Y`: go from `t` to `u` through `w`                                  R8 → R9
  6. Replace `t` by `u` in the goal `t ∈ R`:                                   rw [htu']
  7. Second direction, "the join loses no row". It needs no dependency: it is
     `join_keeps_rows`, used on the row `t`:                                   R13
-/
-- BEGIN SPEC
theorem heath {A V : Type} [DecidableEq A] [Fintype A] (R : Set (A → V)) (X Y : Finset A)
    (hXY : X ∪ Y = Finset.univ) (hfd : SatFD R (X ∩ Y) Y) : natJoin R X Y = R :=
-- END SPEC
  by
  ext t
  constructor
  · rintro ⟨⟨u, hu, htu⟩, w, hw, htw⟩
    -- WHY: the dependency goes to `u` and `w`; for `t` it would need `t ∈ R`, which is the goal.
    have huw : Agree (X ∩ Y) u w := by
      intro a ha
      have ha' := Finset.mem_inter.mp ha
      exact (htu a ha'.1).symm.trans (htw a ha'.2)
    have hY : Agree Y u w := hfd u hu w hw huw
    have htu' : t = u := by
      funext a
      have ha : a ∈ X ∪ Y := by
        rw [hXY]
        exact Finset.mem_univ a
      rcases Finset.mem_union.mp ha with ha | ha
      · exact htu a ha
      · exact (htw a ha).trans (hY a ha).symm
    rw [htu']
    exact hu
  · intro ht
    exact join_keeps_rows R X Y ht

/- SKELETON · fd_needed
  0. On paper: find a table `R₀` that breaks the dependency {1} → {1, 2}, and a row `t₀` that is in
     the join but not in `R₀` (a "spurious" row). Two rows of zeros and ones are enough.
  1. Assume the claim for every table, and use it for yours:                   R14 → R15
       h1 : natJoin R₀ {0, 1} {1, 2} = R₀
  2. Your spurious row is in the join. State it, name the row of `R₀` that
     `t₀` matches on {0, 1} and the one it matches on {1, 2}, then compute:    R2 → R16
       h2 : t₀ ∈ natJoin R₀ {0, 1} {1, 2}
  3. By `h1`, it would be a row of `R₀`:                                       rw [h1] at h2
       checkpoint   h2 : t₀ ∈ R₀ ⊢ False
  4. It is not:                                                                R17
-/
-- BEGIN SPEC
theorem fd_needed : ¬ ∀ R : Set (Fin 3 → ℕ), natJoin R {0, 1} {1, 2} = R :=
-- END SPEC
  by
  intro h
  have h1 := h {![0, 0, 0], ![1, 0, 1]}
  have h2 : ![0, 0, 1] ∈ natJoin {![0, 0, 0], ![1, 0, 1]} {0, 1} {1, 2} := by
    refine ⟨⟨![0, 0, 0], ?_, ?_⟩, ![1, 0, 1], ?_, ?_⟩
    · simp
    · simp [Agree]
    · simp
    · simp [Agree]
  rw [h1] at h2
  simp at h2

end M247

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. `join_keeps_rows`: nothing has to be found. A row of `R` agrees with itself on any columns.
    `heath`: a row `t` of the join comes with two rows of `R`: `u`, equal to `t` on `X`, and `w`, equal to
    `t` on `Y`. You cannot apply the dependency to `t`, since `t ∈ R` is what you are proving. Apply it to
    `u` and `w`, and conclude that `t` is `u`.
    `fd_needed`: the two rows of the table must be equal in column 1 and different in columns 0 and 2.
H2. `join_keeps_rows`: take a row (R1), give it as both witnesses (R2), open each `Agree` (R3).
    `heath`: open the join (R4 → R5 → R6). Prove `Agree (X ∩ Y) u w` through `t` (R3 → R7 → R8 → R9), feed it
    to `hfd` (R8), then prove `t = u` by `funext a` (R10) and a case split on `a ∈ X ∪ Y` (R11 → R12).
    The other direction is `join_keeps_rows` (R13).
    `fd_needed`: the spurious row takes columns 0 and 1 from one row and column 2 from the other.
H3. `join_keeps_rows`: `intro t ht`, then `refine ⟨⟨t, ht, ?_⟩, t, ht, ?_⟩`.
    `heath`: `rintro ⟨⟨u, hu, htu⟩, w, hw, htw⟩`; for an `a` in both sets, `(htu a haX).symm.trans (htw a haY)`;
    then `hfd u hu w hw huw : Agree Y u w`; in the case `ha : a ∈ Y`, `(htw a ha).trans (hY a ha).symm`.
    `fd_needed`: the table `{![0, 0, 0], ![1, 0, 1]}` and the spurious row `![0, 0, 1]`.
-/
