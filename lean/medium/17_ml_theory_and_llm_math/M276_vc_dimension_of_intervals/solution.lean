/- M276 | Intervals on the line have VC dimension 2 | 20 min | VC dimension, shattering, by_cases, Finset.min', Finset.max', Finset.exists_mem_ne, Finset.card_erase_of_mem, obtain rfl, mathlib
GOAL
  A concept is a predicate `c : ℝ → Prop` on the reals; `intervals` is the class of closed intervals
  `[a, b]`, written `fun x => a ≤ x ∧ x ≤ b` (`a > b` gives the empty one). A class `C` shatters a
  finite set `S : Finset ℝ` when every subset `T ⊆ S` is cut out by some `c ∈ C` (`c x ↔ x ∈ T` for
  all `x ∈ S`). Prove that intervals shatter `{0, 1}` but no set of 3 or more points: VC dimension 2.

GUIDE
  Entries R1–R18: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M276

-- BEGIN SPEC
def Shatters (C : Set (ℝ → Prop)) (S : Finset ℝ) : Prop :=
  ∀ T ⊆ S, ∃ c ∈ C, ∀ x ∈ S, (c x ↔ x ∈ T)

def intervals : Set (ℝ → Prop) :=
  {c | ∃ a b : ℝ, c = fun x => a ≤ x ∧ x ≤ b}
-- END SPEC

/- SKELETON · intervals_shatter_two_points
  1. Take the subset T (the hypothesis `T ⊆ {0, 1}` is never needed):         R1
  2. Split on `0 ∈ T`, then on `1 ∈ T`, in both goals: four goals             R2, `<;>`
       h0 : 0 ∈ T or h0 : 0 ∉ T,   h1 : 1 ∈ T or h1 : 1 ∉ T
  3. In each goal, name an interval [a, b] that holds exactly the points
     of T among 0 and 1 (for T = ∅ take a > b), and prove it is one:          R3
  4. Check both points: `norm_num [h0, h1]` closes each goal                  R4 → R5
-/
-- BEGIN SPEC
theorem intervals_shatter_two_points : Shatters intervals {0, 1} :=
-- END SPEC
  by
    intro T _
    by_cases h0 : (0 : ℝ) ∈ T <;> by_cases h1 : (1 : ℝ) ∈ T
    · refine ⟨fun x => 0 ≤ x ∧ x ≤ 1, ⟨0, 1, rfl⟩, ?_⟩
      norm_num [h0, h1]
    · refine ⟨fun x => 0 ≤ x ∧ x ≤ 0, ⟨0, 0, rfl⟩, ?_⟩
      norm_num [h0, h1]
    · refine ⟨fun x => 1 ≤ x ∧ x ≤ 1, ⟨1, 1, rfl⟩, ?_⟩
      norm_num [h0, h1]
    -- WHY: T = ∅ needs an interval that misses both points; a > b makes it empty.
    · refine ⟨fun x => 1 ≤ x ∧ x ≤ 0, ⟨1, 0, rfl⟩, ?_⟩
      norm_num [h0, h1]

/- SKELETON · shattered_card_le_two
  Below, m is `S.min' hne` and M is `S.max' hne` (the infoview may print `S.min' ⋯`).
  1. Assume `S.card > 2` and aim for `False`:                                 R6
  2. S is nonempty, so m and M exist; both lie in S:                          R7, R8
  3. A third point b, neither m nor M. First the size fact:
       hcard : 1 < (S.erase m).card       proof: R10, then `omega` closes it
                                          (without R10, `omega` fails: it cannot see inside `erase`)
     then take b ∈ S.erase m with b ≠ M, and unpack `b ∈ S.erase m`:          R11, R12
  4. Cut out T = {m, M}. It is a subset of S:
       hsub : {m, M} ⊆ S                  proof: R13, then `exact ⟨hm, hM⟩`
     apply `h` to it, and unpack the interval as [lo, hi] (c disappears):      R14
  5. The interval holds m and M, since both are in T:                          R15 with R16
  6. m ≤ b ≤ M, so the interval holds b; hence `b ∈ {m, M}`:                   R9, then R15 (`.mp`)
       with the interval proof `⟨by linarith …, by linarith …⟩`                R17
       (hand `linarith` the halves `h1.1`, `h2.2`: it does not split the
       `∧` inside `h1 : (fun x => lo ≤ x ∧ x ≤ hi) m` by itself)
  7. `b ∈ {m, M}` contradicts b ≠ m and b ≠ M; `simp … at` closes the goal:   R18
-/
-- BEGIN SPEC
theorem shattered_card_le_two (S : Finset ℝ) (h : Shatters intervals S) : S.card ≤ 2 :=
-- END SPEC
  by
    by_contra hc
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hm := Finset.min'_mem S hne
    have hM := Finset.max'_mem S hne
    -- WHY: `omega` cannot see inside `(S.erase _).card`; rewrite it to `S.card - 1` first.
    have hcard : 1 < (S.erase (S.min' hne)).card := by
      rw [Finset.card_erase_of_mem hm]
      omega
    obtain ⟨b, hb, hbM⟩ := Finset.exists_mem_ne hcard (S.max' hne)
    rw [Finset.mem_erase] at hb
    have hsub : {S.min' hne, S.max' hne} ⊆ S := by
      rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨hm, hM⟩
    obtain ⟨c, ⟨lo, hi, rfl⟩, hcut⟩ := h {S.min' hne, S.max' hne} hsub
    have h1 := (hcut (S.min' hne) hm).mpr (by simp)
    have h2 := (hcut (S.max' hne) hM).mpr (by simp)
    have h3 := Finset.min'_le S b hb.2
    have h4 := Finset.le_max' S b hb.2
    have h5 := (hcut b hb.2).mp ⟨by linarith [h1.1], by linarith [h2.2]⟩
    simp [hb.1, hbM] at h5

end M276

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. `{0, 1}` has four subsets, so part 1 is four cases with one interval each. For part 2, look
    at the smallest point m and the largest point M of S: an interval that holds both holds every
    point between them, so `T = {m, M}` cannot be cut out once S has a third point.
H2. Part 1: `intro T _`, `by_cases h0 : (0 : ℝ) ∈ T <;> by_cases h1 : (1 : ℝ) ∈ T`, then the
    intervals [0, 1], [0, 0], [1, 1] and [1, 0] (empty), each closed by `norm_num [h0, h1]`.
    Part 2: `by_contra hc`, `Finset.min'_mem`/`Finset.max'_mem`, a third point from
    `Finset.exists_mem_ne` applied to `S.erase m` (size from `Finset.card_erase_of_mem`), then
    `h {m, M} hsub` and `Finset.min'_le`/`Finset.le_max'` for `m ≤ b ≤ M`.
H3. Part 1, one case: `refine ⟨fun x => 0 ≤ x ∧ x ≤ 1, ⟨0, 1, rfl⟩, ?_⟩` then `norm_num [h0, h1]`.
    Part 2: `have hne : S.Nonempty := Finset.card_pos.mp (by omega)`;
    `obtain ⟨b, hb, hbM⟩ := Finset.exists_mem_ne hcard (S.max' hne)`; `rw [Finset.mem_erase] at hb`;
    `obtain ⟨c, ⟨lo, hi, rfl⟩, hcut⟩ := h {S.min' hne, S.max' hne} hsub`;
    `have h1 := (hcut (S.min' hne) hm).mpr (by simp)` (same for M as `h2`);
    `have h5 := (hcut b hb.2).mp ⟨by linarith […], by linarith […]⟩`, where R9 and R17 say which two
    facts go in each `[…]`; finish with `simp [hb.1, hbM] at h5`.
-/
