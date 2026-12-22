/- H146 | BCNF-style decomposition trees are lossless | 45-75 min | functional dependency, lossless join, decomposition tree, schema normalization, induction generalizing, Set.mem_iInter₂, List.mem_append, Finset.mem_sdiff, by_cases, mathlib
GOAL
  A table `R : Set (A → V)` is a set of rows `t : A → V`: each column in `A` gets a value in `V`.
  The functional dependency L → M (not Lean's `→`) holds in `R`, `SatFD R L M`, if any two rows of `R` that are
  equal on the columns `L` are equal on the columns `M`.
  A tree `d` says how to cut a table up: a split with L → M gives one table with the columns `L ∪ M` and one with
  all its columns except `M \ L` (in `M`, not in `L`), and goes on with both. `leaves d S` lists the final column sets
  if you start from the columns `S`. `cyl S R` is `R` cut down to `S`: all rows that match some row of `R` on `S`.
  Prove: if each split uses columns the table still has and a dependency that holds in `R` (`Valid R d S`), then the
  natural join of the final tables, `⋂ S' ∈ leaves d S, cyl S' R` (the rows that are in all of them), is `cyl S R`.
  If `S` is all the columns (`Finset.univ`), it is `R`: normalizing a schema this way loses no information.

BANNED: grind, try?

GUIDE
  Entries R1–R23: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace H146

-- BEGIN SPEC
/-- The tuples `t` and `u` have the same value at every attribute in `X`. -/
def Agree {A V : Type} (X : Finset A) (t u : A → V) : Prop :=
  ∀ a ∈ X, t a = u a

/-- `R` satisfies the functional dependency X → Y: any two tuples of `R` that agree on `X` agree
on `Y`. -/
def SatFD {A V : Type} (R : Set (A → V)) (X Y : Finset A) : Prop :=
  ∀ t ∈ R, ∀ u ∈ R, Agree X t u → Agree Y t u

/-- The projection of `R` onto the columns `S`, stored as a cylinder: all full-width rows `t` whose
`S`-part is the `S`-part of some row of `R`. The columns outside `S` are free, so the natural join of
two projections is the intersection `∩` of their cylinders. -/
def cyl {A V : Type} (S : Finset A) (R : Set (A → V)) : Set (A → V) :=
  {t | ∃ u ∈ R, Agree S t u}

/-- A decomposition tree. `leaf`: keep the table. `split L M l r`: cut it in two with the dependency
L → M, then go on with `l` on the first part and with `r` on the second. -/
inductive Decomp (A : Type) : Type
  | leaf
  | split (L M : Finset A) (l r : Decomp A)

/-- The column sets of the final tables, when the tree is applied to a table with the columns `S`.
A split gives one part the columns `L ∪ M`, and the other all of `S` except those in `M` but not in
`L`. `[S]` is the one-element list, `++` joins two lists, and `\` is set difference. -/
def leaves {A : Type} [DecidableEq A] : Decomp A → Finset A → List (Finset A)
  | .leaf, S => [S]
  | .split L M l r, S => leaves l (L ∪ M) ++ leaves r (S \ (M \ L))

/-- The tree may be applied to the columns `S` of `R`: at every split, `L` and `M` are among the
columns that the table still has, and `R` satisfies L → M. -/
def Valid {A V : Type} [DecidableEq A] (R : Set (A → V)) : Decomp A → Finset A → Prop
  | .leaf, _ => True
  | .split L M l r, S =>
      L ∪ M ⊆ S ∧ SatFD R L M ∧ Valid R l (L ∪ M) ∧ Valid R r (S \ (M \ L))
-- END SPEC

/- SKELETON · cyl_antitone   (milestone 1: used by `split_lossless`)
  Fewer columns, fewer conditions: a row that matches a row of `R` on `S'` matches it on any part `S`.
  1. Take a row `t` of the left side, and take its membership apart:               R1
       checkpoint   hu : u ∈ R, htu : Agree S' t u ⊢ t ∈ cyl S R
  2. The same row of `R` is the witness for `S`:                                   R2
       checkpoint   ⊢ Agree S t u
  3. Name the attribute, then use `htu` at it. `h` moves it from `S` to `S'`:      R3 → R4
-/
-- MILESTONE (optional: change or delete)
theorem cyl_antitone {A V : Type} (R : Set (A → V)) {S S' : Finset A} (h : S ⊆ S') :
    cyl S' R ⊆ cyl S R := by
  rintro t ⟨u, hu, htu⟩
  refine ⟨u, hu, ?_⟩
  intro a ha
  exact htu a (h ha)

/- SKELETON · split_lossless   (milestone 2: used by `tree_lossless`)
  One split, on a table that has the columns `S`. This is where the dependency is used.
  1. Equality of sets → an "iff" about one row `t`, then its two directions:       R5 → R6
  2. First direction. Take the membership in `∩` apart:                            R7
       checkpoint   hu : u ∈ R, htu : Agree (L ∪ M) t u, hw : w ∈ R,
                    htw : Agree (S \ (M \ L)) t w ⊢ t ∈ cyl S R
  3. `L` is in both parts, so `u` and `w` agree there, through `t`:
       hL : Agree L u w
     Name the attribute `a`, with `ha : a ∈ L`, and prove that it is in both parts:
       ha₁ : a ∈ L ∪ M                                                             R3 → R8
       ha₂ : a ∈ S \ (M \ L)       it is in `S` by `hS` and ha₁                    R4, R9
         checkpoint   ⊢ a ∉ M \ L     (open it; the hypothesis contradicts `ha`)   R9 → R10
     then join the two equations:                                                  R4, R11
  4. `u` and `w` are rows of `R`, so the dependency applies to them:                R4
       hM : Agree M u w
  5. Which of `u`, `w` equals `t` on all of `S`? Give that one:                    R2
     Name the attribute `a : a ∈ S` and ask whether it is in `M \ L`:              R3 → R12
       yes: go from `t` to the other row, then use hM                              R10 → R8 → R11
       no:  you have the equation already                                          R9
  6. Second direction: milestone 1, twice, as the two halves of a pair `⟨_, _⟩`.
     One needs `hS`, the other the inclusion of a difference:                      R13
-/
-- MILESTONE (optional: change or delete)
theorem split_lossless {A V : Type} [DecidableEq A] (R : Set (A → V)) {L M S : Finset A}
    (hS : L ∪ M ⊆ S) (hfd : SatFD R L M) :
    cyl (L ∪ M) R ∩ cyl (S \ (M \ L)) R = cyl S R := by
  ext t
  constructor
  · rintro ⟨⟨u, hu, htu⟩, w, hw, htw⟩
    have hL : Agree L u w := by
      intro a ha
      have ha₁ : a ∈ L ∪ M := Finset.mem_union_left M ha
      have ha₂ : a ∈ S \ (M \ L) := by
        refine Finset.mem_sdiff.mpr ⟨hS ha₁, ?_⟩
        intro hML
        exact (Finset.mem_sdiff.mp hML).2 ha
      exact (htu a ha₁).symm.trans (htw a ha₂)
    have hM : Agree M u w := hfd u hu w hw hL
    -- WHY: `w`, not `u`: only `w` is known to match `t` on the columns outside `L ∪ M`.
    refine ⟨w, hw, ?_⟩
    intro a ha
    by_cases hML : a ∈ M \ L
    · have haM := (Finset.mem_sdiff.mp hML).1
      exact (htu a (Finset.mem_union_right L haM)).trans (hM a haM)
    · exact htw a (Finset.mem_sdiff.mpr ⟨ha, hML⟩)
  · intro ht
    exact ⟨cyl_antitone R hS ht, cyl_antitone R Finset.sdiff_subset ht⟩

/- SKELETON · inter_append   (milestone 3: used by `tree_lossless`)
  "In every set of the list `l₁ ++ l₂`" is "in every set of `l₁`, and in every set of `l₂`".
  1. One row `t`; then rewrite all the memberships into logic, in one step:        R5 → R14
       checkpoint   ⊢ (∀ (i : Finset A), i ∈ l₁ ∨ i ∈ l₂ → t ∈ cyl i R) ↔
                        (∀ i ∈ l₁, t ∈ cyl i R) ∧ ∀ i ∈ l₂, t ∈ cyl i R
  2. Two directions:                                                               R6
  3. →: split the `∧`; in each half name the column set and use the hypothesis,
     which wants to know on which side of `∨` you are:                             R15
  4. ←: name everything, and split the `∨`; each case is one of the hypotheses:    R16
-/
-- MILESTONE (optional: change or delete)
theorem inter_append {A V : Type} (R : Set (A → V)) (l₁ l₂ : List (Finset A)) :
    (⋂ S' ∈ l₁ ++ l₂, cyl S' R) = (⋂ S' ∈ l₁, cyl S' R) ∩ (⋂ S' ∈ l₂, cyl S' R) := by
  ext t
  simp only [Set.mem_inter_iff, Set.mem_iInter₂, List.mem_append]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro S' hS'
      exact h S' (Or.inl hS')
    · intro S' hS'
      exact h S' (Or.inr hS')
  · rintro ⟨h₁, h₂⟩ S' (hS' | hS')
    · exact h₁ S' hS'
    · exact h₂ S' hS'

/- SKELETON · cyl_univ   (milestone 4: used by `tree_lossless_univ`)
  To match a row of `R` on every column is to be that row.
  1. One row `t`, two directions:                                                  R5 → R6
  2. →: take the membership apart. The row `u` that you get is `t`:                R1
       h : t = u          compare the two at one attribute                         R17 → R18, R4
     Replace `t` by `u` in the goal:                                               rw [h]
  3. ←: `t` is its own witness:                                                    R2
       checkpoint   ⊢ Agree Finset.univ t t                                        R3, rfl
-/
-- MILESTONE (optional: change or delete)
theorem cyl_univ {A V : Type} [Fintype A] (R : Set (A → V)) : cyl Finset.univ R = R := by
  ext t
  constructor
  · rintro ⟨u, hu, htu⟩
    have h : t = u := by
      funext a
      exact htu a (Finset.mem_univ a)
    rw [h]
    exact hu
  · intro ht
    refine ⟨t, ht, ?_⟩
    intro a _
    rfl

/- SKELETON · tree_lossless
  Prove milestones 2 (which needs 1) and 3 first.
  1. Induct on the tree `d`. The parts of a split have other column sets than `S`,
     so the induction hypotheses must hold for every `S`:                          R19
       checkpoint   ihl : ∀ (S : Finset A), Valid R l S → ⋂ S' ∈ leaves l S, cyl S' R = cyl S R
  2. leaf: the list has one element, so nothing is left to intersect:              R20
  3. split: take `hd` apart into its four facts:                                   R21
       checkpoint   hS : L ∪ M ⊆ S, hfd : SatFD R L M, hl : Valid R l (L ∪ M),
                    hr : Valid R r (S \ (M \ L))
  4. Compute `leaves` one step in the goal, then split the ⋂ with milestone 3:     R22, rw
       checkpoint   ⊢ (⋂ S' ∈ leaves l (L ∪ M), cyl S' R) ∩
                        ⋂ S' ∈ leaves r (S \ (M \ L)), cyl S' R = cyl S R
  5. Rewrite each of the two with its induction hypothesis:                        R23
       checkpoint   ⊢ cyl (L ∪ M) R ∩ cyl (S \ (M \ L)) R = cyl S R
  6. That is milestone 2.
-/
-- BEGIN SPEC
theorem tree_lossless {A V : Type} [DecidableEq A] (R : Set (A → V)) (d : Decomp A) (S : Finset A)
    (hd : Valid R d S) : (⋂ S' ∈ leaves d S, cyl S' R) = cyl S R :=
-- END SPEC
  by
  -- WHY: `generalizing S`, because the two subtrees are applied to other column sets than `S`.
  induction d generalizing S with
  | leaf => simp [leaves]
  | split L M l r ihl ihr =>
    obtain ⟨hS, hfd, hl, hr⟩ := hd
    rw [leaves, inter_append, ihl _ hl, ihr _ hr]
    exact split_lossless R hS hfd

/- SKELETON · tree_lossless_univ
  1. Rewrite the left side with `tree_lossless`, for `S := Finset.univ`:           rw
       checkpoint   ⊢ cyl Finset.univ R = R
  2. That is milestone 4.
-/
-- BEGIN SPEC
theorem tree_lossless_univ {A V : Type} [DecidableEq A] [Fintype A] (R : Set (A → V)) (d : Decomp A)
    (hd : Valid R d Finset.univ) : (⋂ S' ∈ leaves d Finset.univ, cyl S' R) = R :=
-- END SPEC
  by
  rw [tree_lossless R d Finset.univ hd]
  exact cyl_univ R

end H146

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. All the database content is in `split_lossless`. A row `t` of the join comes with two rows of `R`: `u`,
    equal to `t` on `L ∪ M`, and `w`, equal to `t` on all the other columns and on `L`. Apply the dependency
    to `u` and `w`: then `w` equals `t` on `M` too, so `w` is the witness. The tree theorem is this fact, used
    once per split. Its difficulty is the induction: a subtree starts from other columns than the whole tree.
H2. `split_lossless`: open the join (R5 → R6 → R7), prove `Agree L u w` through `t` (R8, R9, R11), feed it to
    `hfd` (R4), then `refine ⟨w, hw, ?_⟩` (R2) and `by_cases hML : a ∈ M \ L` (R12).
    `inter_append`: `ext t`, one `simp only` with three names (R14), then plain logic (R15, R16).
    `cyl_univ`: prove `t = u` with `funext a` (R17) and `Finset.mem_univ a` (R18).
    `tree_lossless`: `induction d generalizing S with` (R19). In the split case take `hd` apart (R21), then
    rewrite in this order: `leaves` (R22), milestone 3, `ihl`, `ihr` (R23).
H3. `split_lossless`: `hfd u hu w hw hL : Agree M u w`. For `ha₂`, `refine Finset.mem_sdiff.mpr ⟨hS ha₁, ?_⟩`,
    `intro hML`, `exact (Finset.mem_sdiff.mp hML).2 ha`. In the case `hML : a ∈ M \ L`, with `haM : a ∈ M`:
    `(htu a (Finset.mem_union_right L haM)).trans (hM a haM)`. Second direction, second half:
    `cyl_antitone R Finset.sdiff_subset ht`.
    `inter_append`: `simp only [Set.mem_inter_iff, Set.mem_iInter₂, List.mem_append]`.
    `tree_lossless`: `obtain ⟨hS, hfd, hl, hr⟩ := hd`, `rw [leaves, inter_append, ihl _ hl, ihr _ hr]`.
-/
