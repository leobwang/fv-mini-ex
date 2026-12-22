/- H145 | The attribute-closure algorithm is sound and complete | 1-1.5 h | functional dependency, attribute closure, Function.iterate, Finset.biUnion, Finset.card, fixed point, two-tuple countermodel, decide, mathlib
GOAL
  `A` is a finite type of attributes (column names) and `V` a type of values. A tuple (row) is a function
  `t : A → V`, and a relation (table) is a set of tuples `R : Set (A → V)`. For attribute sets
  `X Y : Finset A`, the functional dependency X → Y holds in `R` (`SatFD R X Y`) if any two tuples of `R`
  that agree on `X` also agree on `Y`. (X → Y is a dependency, not Lean's `→`.) `F` is a list of
  dependencies, each stored as a pair `(L, M)` for L → M; `SatAll R F` says that all of them hold in `R`.
  The textbook algorithm for "which attributes does `X` determine?" starts from `X` and repeats one
  round, `step F`: for every L → M in `F` whose left side is already reached, add `M`. `closure F X` is
  the result of `Fintype.card A` rounds (as many rounds as there are attributes). Prove:
  (a) sound: if `Y ⊆ closure F X`, then X → Y holds in every relation that satisfies `F`;
  (b) complete: if X → Y holds in every relation over `Bool` that satisfies `F`, then `Y ⊆ closure F X`.
  Part (b) includes that `Fintype.card A` rounds are enough: after them, no round adds anything.

GUIDE
  Entries R1–R31: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace H145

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

/-- One round of the algorithm: keep `X`, and add the right side of every dependency in `F` whose left
side lies inside `X`. `F.toFinset` is `F` as a finite set, `filter` keeps the dependencies that fire,
and `biUnion Prod.snd` is the union of their right sides. -/
def step {A : Type} [DecidableEq A] (F : List (Finset A × Finset A)) (X : Finset A) : Finset A :=
  X ∪ (F.toFinset.filter (fun fd => fd.1 ⊆ X)).biUnion Prod.snd

/-- The attribute closure of `X` under `F`: as many rounds as there are attributes.
`f^[n] x` is `f` applied `n` times to `x`, and `Fintype.card A` is the number of elements of `A`. -/
def closure {A : Type} [Fintype A] [DecidableEq A] (F : List (Finset A × Finset A)) (X : Finset A) :
    Finset A :=
  (step F)^[Fintype.card A] X
-- END SPEC

-- MILESTONE (optional: change or delete)
/- SKELETON · step_sound
  1. On paper: `t` and `u` agree on `X`, so by `h` on `Z`. A new attribute is in the right side of
     some L → M with L ⊆ `Z`; they agree on L, so (`R` satisfies L → M) on M.
  2. Introduce everything, the attribute and its membership included:             R1
       checkpoint   ha : a ∈ step F Z ⊢ t a = u a
  3. Record what `h` gives for these two tuples:                                  R2
       hZ : Agree Z t u
  4. Split `ha`. No unfolding is needed; Lean sees the `∪` inside `step`:         R3
       checkpoint   haM : a ∈ {fd ∈ F.toFinset | fd.1 ⊆ Z}.biUnion Prod.snd
     The first case is `hZ`:                                                      R2
  5. Second case: find the dependency that fired, then open its membership:       R4 → R5
       checkpoint   hF : fd ∈ F.toFinset, hL : fd.1 ⊆ Z, haM : a ∈ fd.2
  6. Get that dependency from `hR`, and use it at `a`. Its premise is left open:  R6 → R2, R8
       checkpoint   ⊢ Agree fd.1 t u
     Move from `fd.1` to `Z`, then `hZ`:                                          R1 → R7 → R2
-/
theorem step_sound {A V : Type} [DecidableEq A] {F : List (Finset A × Finset A)} {R : Set (A → V)}
    (hR : SatAll R F) {X Z : Finset A} (h : SatFD R X Z) : SatFD R X (step F Z) := by
  intro t ht u hu hX a ha
  have hZ : Agree Z t u := h t ht u hu hX
  rcases Finset.mem_union.mp ha with haZ | haM
  · exact hZ a haZ
  · obtain ⟨fd, hfd, haM⟩ := Finset.mem_biUnion.mp haM
    obtain ⟨hF, hL⟩ := Finset.mem_filter.mp hfd
    have hM := hR fd (List.mem_toFinset.mp hF)
    refine hM t ht u hu ?_ a haM
    intro b hb
    exact hZ b (hL hb)

-- MILESTONE (optional: change or delete)
/- SKELETON · grow_or_stable
  1. On paper: after `k` rounds, either the next round changes nothing, or every round so far added at
     least one attribute, so there are at least `X.card + k` of them now.
  2. Induction on `k`. Zero rounds: take the right side; by computation it is `n ≤ n`,
     which `le_rfl` proves:                                                       R9
       checkpoint   ⊢ X.card + 0 ≤ ((step F)^[0] X).card
  3. Successor: in the goal, pull the last round out in front:                    R10
       checkpoint   ⊢ step F (step F ((step F)^[k] X)) = step F ((step F)^[k] X) ∨
                      X.card + (k + 1) ≤ (step F ((step F)^[k] X)).card
  4. Ask whether round `k + 1` changed anything:                                  R11
     `he` says no: take the left side; a stable set stays stable:                 R12
     `he` says yes: take the right side, and collect three facts:
       hk   : X.card + k ≤ ((step F)^[k] X).card                                  R13
       hsub : (step F)^[k] X ⊆ step F ((step F)^[k] X)                            R14
       hlt  : ((step F)^[k] X).card < (step F ((step F)^[k] X)).card              R15 → R16
     The rest is arithmetic on the three cardinalities:                           R17
-/
theorem grow_or_stable {A : Type} [DecidableEq A] (F : List (Finset A × Finset A)) (X : Finset A)
    (k : ℕ) :
    step F ((step F)^[k] X) = (step F)^[k] X ∨ X.card + k ≤ ((step F)^[k] X).card := by
  induction k with
  | zero =>
    right
    exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    by_cases he : step F ((step F)^[k] X) = (step F)^[k] X
    · left
      rw [he]
      exact he
    · right
      have hk := ih.resolve_left he
      have hsub : (step F)^[k] X ⊆ step F ((step F)^[k] X) := Finset.subset_union_left
      have hlt := Finset.card_lt_card (hsub.ssubset_of_ne (Ne.symm he))
      omega

-- MILESTONE (optional: change or delete)
/- SKELETON · closure_fixed
  1. On paper: take milestone 2 with `k` = the number of attributes. If the sets kept growing, the
     closure has all the attributes, and a further round has nothing left to add.
  2. Split milestone 2 at `Fintype.card A`; the left case is the goal:            R2, R3 (the `rcases`)
  3. Right case: one round only adds, and no set has more than all attributes:    R14, R18
       hsub : closure F X ⊆ step F (closure F X)
       hu   : (step F (closure F X)).card ≤ Fintype.card A
  4. Prove  hle : (step F (closure F X)).card ≤ (closure F X).card.
     Milestone 2 speaks of `(step F)^[Fintype.card A] X`, `hu` of `closure F X`. Make them the
     same text first, then it is arithmetic:                                      R19 → R17
       checkpoint   ⊢ (step F ((step F)^[Fintype.card A] X)).card ≤ ((step F)^[Fintype.card A] X).card
  5. A subset that is not smaller is the whole set; mind the direction:           R20, R29
-/
theorem closure_fixed {A : Type} [Fintype A] [DecidableEq A] (F : List (Finset A × Finset A))
    (X : Finset A) : step F (closure F X) = closure F X := by
  rcases grow_or_stable F X (Fintype.card A) with h | h
  · exact h
  · have hsub : closure F X ⊆ step F (closure F X) := Finset.subset_union_left
    have hu := Finset.card_le_univ (step F (closure F X))
    have hle : (step F (closure F X)).card ≤ (closure F X).card := by
      -- WHY: `omega` treats `closure F X` and its unfolding as two different sets.
      unfold closure at hu ⊢
      omega
    exact (Finset.eq_of_subset_of_card_le hsub hle).symm

-- MILESTONE (optional: change or delete)
/- SKELETON · start_subset_closure
  1. Prove it for every number of rounds, then take `Fintype.card A` rounds:      R21
       key : ∀ (k : ℕ), X ⊆ (step F)^[k] X
  2. `key` is an induction on `k`; zero rounds give `X` itself:                   R9, R22
  3. Successor: last round in front, then chain `ih` with "one round only adds":  R10 → R22 with R14
       checkpoint   ⊢ X ⊆ step F ((step F)^[k] X)
-/
theorem start_subset_closure {A : Type} [Fintype A] [DecidableEq A]
    (F : List (Finset A × Finset A)) (X : Finset A) : X ⊆ closure F X := by
  have key : ∀ k : ℕ, X ⊆ (step F)^[k] X := by
    intro k
    induction k with
    | zero => exact subset_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans Finset.subset_union_left
  exact key (Fintype.card A)

-- MILESTONE (optional: change or delete)
/- SKELETON · two_tuples_sat
  1. On paper: the relation has two tuples, "true everywhere" and "true exactly on `C`". They agree at
     `a` iff `a ∈ C`. As `C` is closed, L ⊆ `C` gives M ⊆ `C` for each L → M in `F`.
  2. Take a dependency `fd` of `F`:                                               R1
       checkpoint   ⊢ SatFD {fun x => true, fun a => decide (a ∈ C)} fd.1 fd.2
  3. The fact about sets, before any tuples:  key : fd.1 ⊆ C → fd.2 ⊆ C
     After the intros, trade `C` for `step F C`, then build the membership:       R1, R23
       checkpoint   ⊢ b ∈ step F C
     into the `∪`, then name the dependency, then the filter:                     R24 → R25 → R26
  4. Introduce the two tuples `t`, `u`, their agreement `hL`, and `b`, `hb`:      R1
     Each tuple is one of two, so there are four cases:                           R27
       checkpoint   hL : Agree fd.1 (fun x => true) fun a => decide (a ∈ C)
                    ⊢ (fun x => true) b = (fun a => decide (a ∈ C)) b
  5. Same tuple twice: `rfl`. In a mixed case, first read `hL` as an inclusion:
       hLC : fd.1 ⊆ C                                                             R1 → R2 → R28, R29
     then `key` gives `b ∈ C`, and that gives the goal:                           R7 → R28, R29
-/
theorem two_tuples_sat {A : Type} [DecidableEq A] {F : List (Finset A × Finset A)} {C : Finset A}
    (hC : step F C = C) :
    SatAll ({fun _ => true, fun a => decide (a ∈ C)} : Set (A → Bool)) F := by
  intro fd hfd
  have key : fd.1 ⊆ C → fd.2 ⊆ C := by
    intro hL b hb
    rw [← hC]
    refine Finset.mem_union_right C ?_
    refine Finset.mem_biUnion.mpr ⟨fd, ?_, hb⟩
    refine Finset.mem_filter.mpr ⟨?_, hL⟩
    exact List.mem_toFinset.mpr hfd
  intro t ht u hu hL b hb
  rcases ht with rfl | rfl <;> rcases hu with rfl | rfl
  · rfl
  · have hLC : fd.1 ⊆ C := by
      intro a ha
      have e := hL a ha
      exact of_decide_eq_true e.symm
    exact (decide_eq_true (key hLC hb)).symm
  · have hLC : fd.1 ⊆ C := by
      intro a ha
      have e := hL a ha
      exact of_decide_eq_true e
    exact decide_eq_true (key hLC hb)
  · rfl

/- SKELETON · closure_sound
  Uses milestone 1 (step_sound).
  1. The goal does not mention the rounds. State a claim that does, for every `k`:
       key : ∀ (k : ℕ), SatFD R X ((step F)^[k] X)                                R21
  2. `key` is an induction on `k`. Zero rounds: X → X, so introduce the tuples
     and hand back their agreement:                                               R9, R1
       checkpoint   hX : Agree X t u ⊢ Agree ((step F)^[0] X) t u
  3. Successor: last round in front, then milestone 1 on `ih`:                    R10
       checkpoint   ⊢ SatFD R X (step F ((step F)^[k] X))
  4. Main goal: introduce down to one attribute of `Y`, move it into the closure with `hY`, and
     use `key` at `Fintype.card A`:                                               R1, R7, R2
-/
-- BEGIN SPEC
theorem closure_sound {A V : Type} [Fintype A] [DecidableEq A] {F : List (Finset A × Finset A)}
    {X Y : Finset A} (hY : Y ⊆ closure F X) (R : Set (A → V)) (hR : SatAll R F) : SatFD R X Y :=
-- END SPEC
  by
    -- WHY: the goal `SatFD R X Y` does not mention the rounds, so induction needs its own claim about `k`.
    have key : ∀ k : ℕ, SatFD R X ((step F)^[k] X) := by
      intro k
      induction k with
      | zero =>
        intro t ht u hu hX
        exact hX
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact step_sound hR ih
    intro t ht u hu hX a ha
    exact key (Fintype.card A) t ht u hu hX a (hY ha)

/- SKELETON · closure_complete
  Prove milestones 2–5 first; this proof uses 3, 4 and 5.
  1. On paper: `h` holds for every relation, so choose one that gives the most away: the two tuples of
     milestone 5 with `C` = the closure. They agree on `X`, hence on `Y`, but they agree only inside `C`.
  2. Milestone 3 feeds milestone 5, and that feeds `h`:                           R30
       hXY : SatFD {fun x => true, fun a => decide (a ∈ closure F X)} X Y
  3. The two tuples agree on `X`, by milestone 4:                                 R1, R7, R28, R29
       hX : Agree X (fun x => true) fun a => decide (a ∈ closure F X)
  4. Take an attribute `a` of `Y`, and use `hXY` on the two tuples, `hX` and `a`. Both tuples are
     in the relation, which `simp` proves:                                        R1, R31, R2
       checkpoint   e : true = decide (a ∈ closure F X)
  5. Read `e` as a membership:                                                    R29, R28
-/
-- BEGIN SPEC
theorem closure_complete {A : Type} [Fintype A] [DecidableEq A] {F : List (Finset A × Finset A)}
    {X Y : Finset A} (h : ∀ R : Set (A → Bool), SatAll R F → SatFD R X Y) : Y ⊆ closure F X :=
-- END SPEC
  by
    have hXY := h _ (two_tuples_sat (closure_fixed F X))
    have hX : Agree X (fun _ => true) (fun a => decide (a ∈ closure F X)) := by
      intro b hb
      exact (decide_eq_true (start_subset_closure F X hb)).symm
    intro a ha
    have e := hXY _ (by simp) _ (by simp) hX a ha
    exact of_decide_eq_true e.symm

end H145

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Two ideas carry the problem. Soundness: a claim about the result of a loop is proved for every number
    of rounds `k`, by induction on `k` (R21, R9, R10). Completeness: you do not derive anything from `h`
    in general, you choose one relation where `h` says exactly what you need (R30). That relation must
    satisfy `F`, which is where "no further round adds anything" comes in.
H2. Order: step_sound (R3, R4, R5 take the new attribute apart), then closure_sound. For the other half:
    grow_or_stable (split on `step F S = S`; if not, R15 and R16 make the count go up), closure_fixed
    (R18 bounds the count, R20 turns the bound into an equation), start_subset_closure, two_tuples_sat
    (prove `fd.1 ⊆ C → fd.2 ⊆ C` first, with R23–R26, and only then split the tuples with R27).
H3. step_sound, after the `obtain`s: `have hM := hR fd (List.mem_toFinset.mp hF)`, then
    `refine hM t ht u hu ?_ a haM`. grow_or_stable, growing case:
    `have hlt := Finset.card_lt_card (hsub.ssubset_of_ne (Ne.symm he))`, then `omega`. closure_fixed:
    `unfold closure at hu ⊢` before `omega`. closure_complete starts with
    `have hXY := h _ (two_tuples_sat (closure_fixed F X))`; at the end,
    `have e := hXY _ (by simp) _ (by simp) hX a ha`.
-/
