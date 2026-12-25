/- H236 | Quicksort with an accumulator | 35-60 min | accumulator, fun_induction, List.Perm, List.Pairwise, List.Perm.mem_iff, List.Perm.eq_of_pairwise [R21]
GOAL
  `qsort xs` is quicksort with the head as pivot. Its worker `qsortAux xs acc` puts the sorted `xs` in front
  of the list `acc` (the accumulator) without using `++`. Prove that `qsort xs` is a permutation of `xs` (the
  same elements, each as often), that it is sorted, and that it is the only sorted permutation of `xs`.

BANNED: grind, try?

GUIDE
  Entries R1–R24: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/

namespace H236

-- BEGIN SPEC
/-- One pass over the list: the elements `< p`, and the elements `≥ p`. -/
def part (p : Int) : List Int → List Int × List Int
  | [] => ([], [])
  | x :: xs =>
    let r := part p xs
    if x < p then (x :: r.1, r.2) else (r.1, x :: r.2)

/-- Neither part is longer than the input. Given: `qsortAux` needs it to terminate. -/
theorem part_length (p : Int) (xs : List Int) :
    (part p xs).1.length + (part p xs).2.length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [part]; split <;> simp <;> omega

/-- Sorts `xs` and puts the result in front of `acc`. The inner call handles the elements `≥ p`. -/
def qsortAux : List Int → List Int → List Int
  | [], acc => acc
  | p :: xs, acc => qsortAux (part p xs).1 (p :: qsortAux (part p xs).2 acc)
termination_by xs => xs.length
decreasing_by all_goals (have := part_length p xs; simp; omega)

def qsort (xs : List Int) : List Int := qsortAux xs []
-- END SPEC

/- The theorems about `qsort` cannot be proved by induction as they stand: they fix `acc = []`, but the
   recursive calls of `qsortAux` use other accumulators. Milestones 3 and 4 say what `qsortAux xs acc` does
   for EVERY `acc`. To practise finding such statements, cover them and write your own first. -/

/- SKELETON · part_mem   (milestone 1: used by milestone 4)
  1. Induction on `xs`. Case nil: `simp` with the definition.                               R1
  2. Case cons: unfold `part` one step, split its `if`, clean up the pairs:                R1 → R2 → R3
     Checkpoint, first goal (here and below, Lean prints `.1` and `.2` as `.fst` and `.snd`,
     and `∀ y ∈ l, …` as `∀ (y : Int), y ∈ l → …`):
       `h : x < p ⊢ (∀ y ∈ x :: (part p xs).1, y < p) ∧ ∀ y ∈ (part p xs).2, p ≤ y`
  3. In each goal one half is a half of `ih`. The other is about `x :: …`:                 R4
     its head comes from the test, its tail from `ih`                                      R5
-/
-- MILESTONE (optional: change or delete)
theorem part_mem (p : Int) (xs : List Int) :
    (∀ y ∈ (part p xs).1, y < p) ∧ (∀ y ∈ (part p xs).2, p ≤ y) := by
  induction xs with
  | nil => simp [part]
  | cons x xs ih =>
    simp only [part]
    split <;> dsimp only
    · next h => exact ⟨List.forall_mem_cons.2 ⟨h, ih.1⟩, ih.2⟩
    · next h => exact ⟨ih.1, List.forall_mem_cons.2 ⟨by omega, ih.2⟩⟩

/- SKELETON · part_perm   (milestone 2: used by milestones 3 and 4)
  1. Induction on `xs`. Case nil holds by computation:                                     R6
  2. Case cons: unfold, split and clean up as in milestone 1:                              R1 → R2 → R3
     Checkpoint, second goal:
       `⊢ ((part p xs).1 ++ x :: (part p xs).2).Perm (x :: xs)`
  3. First goal: both sides start with `x`:                                                R7
     Second goal: `x` is in the middle. Move it to the front first:                        R8 → R9 → R7
-/
-- MILESTONE (optional: change or delete)
theorem part_perm (p : Int) (xs : List Int) :
    ((part p xs).1 ++ (part p xs).2).Perm xs := by
  induction xs with
  | nil => exact .refl _
  | cons x xs ih =>
    simp only [part]
    split <;> dsimp only
    · exact ih.cons x
    · exact List.perm_middle.trans (ih.cons x)

/- SKELETON · aux_perm   (milestone 3: used by milestone 4 and qsort_perm)
  1. Follow the recursion of `qsortAux`. `ih1` is the inner call, `ih2` the outer one:     R10
     Case1 holds by computation:                                                           R6
  2. Case2 is a chain of permutations. Replace the outer call first:                       R8 with ih2
     Checkpoint: `⊢ ((part p xs).1 ++ p :: qsortAux (part p xs).2 acc).Perm (p :: xs ++ acc)`
  3. Bring `p` to the front on both sides and drop it:                                     R8, R9, R11, R7
  4. Replace the inner call, which sits to the right of a `++`:                            R8, R12 with ih1
     Checkpoint: `⊢ ((part p xs).1 ++ ((part p xs).2 ++ acc)).Perm (xs ++ acc)`
  5. Regroup, so that the two parts stand together, and use milestone 2 left of `acc`:     R13, R14
-/
-- MILESTONE (optional: change or delete)
theorem aux_perm (xs acc : List Int) : (qsortAux xs acc).Perm (xs ++ acc) := by
  fun_induction qsortAux xs acc with
  | case1 acc => exact .refl _
  | case2 p xs acc ih1 ih2 =>
    refine ih2.trans ?_
    refine List.perm_middle.trans ?_
    rw [List.cons_append]
    apply List.Perm.cons
    refine (ih1.append_left _).trans ?_
    rw [← List.append_assoc]
    exact (part_perm p xs).append_right acc

/- SKELETON · aux_sorted   (milestone 4: used by qsort_sorted)
  `h` says `acc` is sorted. `hl` says everything in `xs` is ≤ everything in `acc`.
  1. The same induction, with `h` and `hl` in the context. Case1 is `h`:                   R15
  2. Case2: collect the facts about `p` and the parts:
       milestone 1 for `p xs`; `hl` split into the head `p` and the tail `xs`              R4
       hsub : every element of the second part is in `xs`      (milestone 2)              R16, R17
  3. hin : the inner call returns a sorted list      (ih1; its bound is hsub, then hl)
  4. hb : ∀ z ∈ qsortAux (part p xs).2 acc, p ≤ z
       where can such a `z` come from? Milestone 3 says it:                                R16, R18
       Checkpoint: `hz : z ∈ (part p xs).2 ∨ z ∈ acc ⊢ p ≤ z`
       one case per side:                                                                  R19
  5. Apply `ih2` to: `p :: (inner call)` is sorted, by hb and hin                          R20
     Checkpoint: `⊢ ∀ x ∈ (part p xs).1, ∀ y ∈ p :: qsortAux (part p xs).2 acc, x ≤ y`
  6. Such an `x` is < p. Split `y` into the head `p` and the rest, which is ≥ p:           R4, R5
-/
-- MILESTONE (optional: change or delete)
theorem aux_sorted (xs acc : List Int) (h : acc.Pairwise (· ≤ ·))
    (hl : ∀ x ∈ xs, ∀ y ∈ acc, x ≤ y) : (qsortAux xs acc).Pairwise (· ≤ ·) := by
  fun_induction qsortAux xs acc with
  | case1 acc => exact h
  | case2 p xs acc ih1 ih2 =>
    obtain ⟨hlt, hge⟩ := part_mem p xs
    obtain ⟨hp, hxs⟩ := List.forall_mem_cons.1 hl
    have hsub : ∀ y ∈ (part p xs).2, y ∈ xs := fun y hy =>
      (part_perm p xs).mem_iff.1 (List.mem_append_right _ hy)
    have hin := ih1 h (fun x hx => hxs x (hsub x hx))
    -- WHY: `ih1` does not say which elements the inner call returns; `aux_perm` does.
    have hb : ∀ z ∈ qsortAux (part p xs).2 acc, p ≤ z := by
      intro z hz
      rw [(aux_perm _ _).mem_iff, List.mem_append] at hz
      rcases hz with hz | hz
      · exact hge z hz
      · exact hp z hz
    refine ih2 (List.pairwise_cons.2 ⟨hb, hin⟩) ?_
    intro x hx
    have hxp := hlt x hx
    refine List.forall_mem_cons.2 ⟨by omega, ?_⟩
    intro y hy
    have := hb y hy
    omega

/- SKELETON · qsort_perm   (uses milestone 3)
  1. Take milestone 3 with `acc = []`. Checkpoint: `this : (qsortAux xs []).Perm (xs ++ [])`
  2. Remove the `++ []`. What is left is the goal: `qsort xs` computes to `qsortAux xs []`:  R21
-/
-- BEGIN SPEC
theorem qsort_perm (xs : List Int) : (qsort xs).Perm xs :=
-- END SPEC
  by
    have := aux_perm xs []
    rw [List.append_nil] at this
    exact this

/- SKELETON · qsort_sorted   (uses milestone 4)
  1. Take milestone 4 with `acc = []`. Its two hypotheses are about the empty list:        R22
     Checkpoint: `⊢ List.Pairwise (· ≤ ·) []` and `⊢ ∀ x ∈ xs, ∀ y ∈ [], x ≤ y`
-/
-- BEGIN SPEC
theorem qsort_sorted (xs : List Int) : (qsort xs).Pairwise (· ≤ ·) :=
-- END SPEC
  by
    refine aux_sorted xs [] ?_ ?_
    · exact .nil
    · simp

/- SKELETON · qsort_unique   (uses qsort_perm and qsort_sorted, no induction)
  1. hp : ys.Perm (qsort xs)      (a chain through `xs`)                                   R8, R23
  2. Two sorted lists that are permutations of each other are equal:                       R24
     Checkpoint: `⊢ ∀ a b, a ∈ ys → b ∈ qsort xs → a ≤ b → b ≤ a → a = b`
  3. Name everything and finish with arithmetic:                                           R5
-/
-- BEGIN SPEC
theorem qsort_unique (xs ys : List Int) (h : ys.Perm xs) (hs : ys.Pairwise (· ≤ ·)) : ys = qsort xs :=
-- END SPEC
  by
    have hp : ys.Perm (qsort xs) := h.trans (qsort_perm xs).symm
    refine List.Perm.eq_of_pairwise ?_ hs (qsort_sorted xs) hp
    intro a b _ _ hab hba
    omega

end H236

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Prove the milestones in order. `fun_induction qsortAux xs acc` (R10) only helps while `acc` is a
    variable, so work on `qsortAux xs acc`, never on `qsort xs`. The three theorems then need no induction.
H2. aux_perm is one chain of `refine (…).trans ?_` (R8):
      qsortAux first (p :: inner) ~ first ++ p :: inner ~ p :: (first ++ inner)
        ~ p :: (first ++ (second ++ acc)) = p :: ((first ++ second) ++ acc) ~ p :: (xs ++ acc)
    where first, second are the two parts and inner = qsortAux second acc.
    aux_sorted: `ih2` wants `p :: inner` sorted, so show `p ≤ z` for every `z` in inner. By aux_perm
    (R16, R18) such a `z` is in second (milestone 1) or in `acc` (`hl` at `p`).
H3. aux_perm, case2: `refine ih2.trans ?_`, `refine List.perm_middle.trans ?_`, `rw [List.cons_append]`,
    `apply List.Perm.cons`, `refine (ih1.append_left _).trans ?_`, `rw [← List.append_assoc]`.
    aux_sorted, hb: `intro z hz`, `rw [(aux_perm _ _).mem_iff, List.mem_append] at hz`, `rcases hz with hz | hz`;
    then `refine ih2 (List.pairwise_cons.2 ⟨hb, hin⟩) ?_`.
    qsort_unique: `refine List.Perm.eq_of_pairwise ?_ hs (qsort_sorted xs) hp`.
-/
