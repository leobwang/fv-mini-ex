/- H242 | The Abelian sandpile: every stabilization topples the same sites equally often | 45-75 min | sandpile, funext, split_ifs, induction generalizing, List.erase, List.Perm, List.count, exchange argument, mathlib [R66]
GOAL
  A sandpile on a path of `n` sites, numbered 0 to n - 1. A configuration `h : Fin n → ℕ` says how many grains lie on
  each site. A site with 2 or more grains may topple: it loses 2 grains and gives one to each neighbour (`topple`).
  Beyond both ends of the path lies a sink: a grain sent there is gone. `Stable h` says that no site can topple.
  A log `A` lists the sites that toppled, in order. `run h A` is the configuration after `A`, and `Legal h A` says
  that every site in `A` had at least 2 grains at the moment it toppled. `A.count v` is the number of times that
  site `v` occurs in `A`.
  When several sites can topple, any of them may go first. From the grains 1, 3, 1 the logs 1, 0, 2, 1 and 1, 2, 0, 1
  are both legal, and both end in 1, 1, 1. Prove two facts about all legal logs that start from the same `h`:
    `least_action`: no legal log topples a site more often than a legal log that ends in a stable configuration.
    `abelian`: two legal logs that both end in stable configurations end in the SAME configuration, and each is a
      rearrangement of the other (`A.Perm B`), so every site topples equally often in both. ("Abelian": the order
      does not matter, as in an Abelian group, where a + b = b + a.)
  That some legal log does end in a stable configuration is a different theorem. It is not claimed here.

GUIDE
  Entries R1–R26: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace H242

-- BEGIN SPEC
/-- Site `v` topples: it loses 2 grains and each neighbour gains 1. A grain sent beyond an end is gone. -/
def topple {n : ℕ} (h : Fin n → ℕ) (v : Fin n) : Fin n → ℕ := fun u =>
  if u = v then h u - 2
  else if u.val + 1 = v.val ∨ v.val + 1 = u.val then h u + 1
  else h u

/-- The configuration after the sites of the log `A` have toppled, the head of `A` first. -/
def run {n : ℕ} (h : Fin n → ℕ) (A : List (Fin n)) : Fin n → ℕ :=
  A.foldl topple h

/-- Every site in the log held at least 2 grains at the moment it toppled. -/
def Legal {n : ℕ} : (Fin n → ℕ) → List (Fin n) → Prop
  | _, [] => True
  | h, v :: A => 2 ≤ h v ∧ Legal (topple h v) A

/-- No site can topple. -/
def Stable {n : ℕ} (h : Fin n → ℕ) : Prop :=
  ∀ v, h v < 2
-- END SPEC

/- SKELETON · topple_comm   (milestone 1: two sites that can both topple may do so in either order; used by milestone 3)
  Replace the `sorry` by tactics.
  1. Two configurations are equal when they agree at every site `w`:                      R1
  2. Replace `topple` by its body. Both sides are now nested `if`s:                       R2
  3. Split every `if`. In each goal, use up the equations between sites, then count:      R3, R5, R6
     One of the goals, after R5:
       hu : 2 ≤ h w,  hv : 2 ≤ h v  ⊢ h w - 2 + 1 = h w + 1 - 2
     Its left side topples `w` first and then lets it gain a grain; the right side does the reverse. On `ℕ` this
     is where `hu` is needed: without it `h w - 2` could be a subtraction that stopped at 0.
-/
-- MILESTONE (optional: change or delete)
theorem topple_comm {n : ℕ} (h : Fin n → ℕ) (u v : Fin n) (hu : 2 ≤ h u) (hv : 2 ≤ h v) :
    topple (topple h u) v = topple (topple h v) u := by
  funext w
  unfold topple
  split_ifs <;> subst_vars <;> omega

/-- When `u` topples, a different site `v` does not lose a grain. -/
theorem le_topple {n : ℕ} (h : Fin n → ℕ) (u v : Fin n) (huv : v ≠ u) : h v ≤ topple h u v := by
  unfold topple
  rw [if_neg huv]
  split_ifs <;> omega

/- SKELETON · mem_of_unstable   (milestone 2: a site that can topple must topple; used by both theorems)
  1. ABOVE this theorem, state and prove your own lemma: when `u` topples, a DIFFERENT site `v` does not lose a
     grain. Its first test is false; split the other one:                                 R2, R4, R3, R6
  2. Induction on the log `B`, for every configuration:                                   R7
  3. `[]`: nothing toppled, so `run h []` is `h` itself, and `hB` contradicts `hv`:       R12, R6
       h0 : h v < 2
  4. `u :: B`: is `v` the site that topples now?                                          R9
       v = u:  it is the head of the log.                                                 `rw`, R16
       v ≠ u:  by your lemma `v` still has 2 grains after `u` toppled, so the IH applies to the new configuration.
               `hB` fits as it is, since `run h (u :: B)` is `run (topple h u) B` by definition.   R13, R6
                 hv' : v ∈ B                                                              R17
-/
-- MILESTONE (optional: change or delete)
theorem mem_of_unstable {n : ℕ} (B : List (Fin n)) (h : Fin n → ℕ) (v : Fin n) (hv : 2 ≤ h v)
    (hB : Stable (run h B)) : v ∈ B := by
  induction B generalizing h with
  | nil =>
    -- WHY: `omega` does not unfold `Stable` or `run`; the type written here is the unfolded one.
    have h0 : h v < 2 := hB v
    omega
  | cons u B ih =>
    by_cases huv : v = u
    · rw [huv]
      exact List.mem_cons_self
    · have h1 := le_topple h u v huv
      exact List.mem_cons_of_mem u (ih (topple h u) (by omega) hB)

/- SKELETON · move_to_front   (milestone 3: the exchange; `v` topples first instead of later; used by both theorems)
  `B.erase v` is `B` without the first `v`. The claim: `v :: B.erase v` is as good a log as `B`.
  1. Induction on `B`, for every configuration. `[]` has no member:                       R7, R19
  2. `u :: B`: take `hB` apart, then ask whether the head `u` is already `v`:             R11, R9
  3. u = v:  nothing has to move. Evaluate the `erase`; both parts are then known:        R5, R20
  4. u ≠ v:  so `v` is in the rest of the log:                                            R18, R10, R15
     `v` can still topple after `u` (your lemma). Use the IH after `u` toppled:           R13, R11, R6
       hl : Legal (topple (topple h u) v) (B.erase v)
       hr : run (topple (topple h u) v) (B.erase v) = run (topple h u) B
     In the new log `v` topples BEFORE `u`. Milestone 1 turns the order around in both:   `rw … at hl hr`
     Evaluate the `erase` in the goal:                                                    R21
       ⊢ Legal (topple h v) (u :: B.erase v) ∧ run (topple h v) (u :: B.erase v) = run h (u :: B)
     By definition this `Legal` is `2 ≤ topple h v u` and `hl`. For the first part `u` must still have 2 grains
     after `v` toppled: your lemma again. The equation is `hr`.                           R6
-/
-- MILESTONE (optional: change or delete)
theorem move_to_front {n : ℕ} (B : List (Fin n)) (h : Fin n → ℕ) (v : Fin n) (hv : 2 ≤ h v)
    (hB : Legal h B) (hm : v ∈ B) :
    Legal (topple h v) (B.erase v) ∧ run (topple h v) (B.erase v) = run h B := by
  induction B generalizing h with
  | nil => cases hm
  | cons u B ih =>
    obtain ⟨hu, hB⟩ := hB
    by_cases huv : u = v
    · subst huv
      rw [List.erase_cons_head]
      exact ⟨hB, rfl⟩
    · have h1 := le_topple h u v (Ne.symm huv)
      have h2 := le_topple h v u huv
      rw [List.mem_cons] at hm
      rcases hm with hm | hm
      · exact absurd hm.symm huv
      obtain ⟨hl, hr⟩ := ih (topple h u) (by omega) hB hm
      -- WHY: this needs `hu` AND `hv`. Without them ℕ subtraction stops at 0 and the two orders can differ.
      rw [topple_comm h u v hu hv] at hl hr
      rw [List.erase_cons_tail (by simpa using huv)]
      exact ⟨⟨by omega, hl⟩, hr⟩

/- SKELETON · least_action   (after the milestones)
  Replace the `sorry` by `by` and indented tactics.
  1. Induction on `A`. Decide what has to be general: after one step the IH is used for another configuration and
     for another log in the place of `B`. For `[]` every count is 0:                      R7, `simp`
  2. `u :: A`: take `hA` apart. `u` can topple in `h`, so it occurs in `B` (milestone 2). Move it to the front
     (milestone 3), then turn `hs` into a fact about the shorter log:                     R11, R14
       hs : Stable (run (topple h u) (B.erase u))
  3. Now both logs go on from `topple h u`. Use the IH there, at a site `v`:              `intro v`, R13
       hv : List.count v A ≤ List.count v (B.erase u)
  4. In the goal, `B` is a rearrangement of `u :: B.erase u`. Count the head on both sides:   R22, R25, R26
       ⊢ (List.count v A + if (u == v) = true then 1 else 0) ≤ List.count v (B.erase u) + if (u == v) = true then 1 else 0
     Whatever the `if` is, it is the same on both sides:                                  R6
-/
-- BEGIN SPEC
theorem least_action {n : ℕ} (h : Fin n → ℕ) (A B : List (Fin n)) (hA : Legal h A)
    (hB : Legal h B) (hs : Stable (run h B)) : ∀ v, A.count v ≤ B.count v :=
-- END SPEC
  by
    induction A generalizing h B with
    | nil => simp
    | cons u A ih =>
      obtain ⟨hu, hA⟩ := hA
      have hm := mem_of_unstable B h u hu hs
      obtain ⟨hl, hr⟩ := move_to_front B h u hu hB hm
      rw [← hr] at hs
      intro v
      have hv := ih (topple h u) (B.erase u) hA hl hs v
      rw [(List.perm_cons_erase hm).count_eq v, List.count_cons, List.count_cons]
      omega

/- SKELETON · abelian   (after the milestones; the same induction, with one more case)
  1. Induction on `A`, as in `least_action`:                                              R7
  2. `[]`: now `h` itself is stable. Split on `B`:                                        R8
       []:      both parts hold by definition.                                            R24
       u :: B:  `u` toppled in a stable configuration. State both facts about `h u`:      R12, R6
                  h1 : h u < 2     h2 : 2 ≤ h u
  3. `u :: A`: as before, `u` is in `B`, and milestone 3 moves it to the front. Replace `run h B` in `hBs` and in
     the goal, and use the IH after `u` toppled:                                          R11, R14, R13
       h1 : run (topple h u) A = run (topple h u) (B.erase u)
       h2 : A.Perm (B.erase u)
  4. `h1` is the first part of the goal by definition. For the second part, put `u` in front on both sides of `h2`,
     then go from `u :: B.erase u` to `B`:                                                R23, R22, R24
-/
-- BEGIN SPEC
theorem abelian {n : ℕ} (h : Fin n → ℕ) (A B : List (Fin n)) (hA : Legal h A)
    (hAs : Stable (run h A)) (hB : Legal h B) (hBs : Stable (run h B)) :
    run h A = run h B ∧ A.Perm B :=
-- END SPEC
  by
    induction A generalizing h B with
    | nil =>
      cases B with
      | nil => exact ⟨rfl, List.Perm.refl []⟩
      | cons u B =>
        have h1 : h u < 2 := hAs u
        have h2 : 2 ≤ h u := hB.1
        omega
    | cons u A ih =>
      obtain ⟨hu, hA⟩ := hA
      have hm := mem_of_unstable B h u hu hBs
      obtain ⟨hl, hr⟩ := move_to_front B h u hu hB hm
      rw [← hr] at hBs ⊢
      obtain ⟨h1, h2⟩ := ih (topple h u) (B.erase u) hA hAs hl hBs
      exact ⟨h1, (h2.cons u).trans (List.perm_cons_erase hm).symm⟩

end H242

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Compare the two logs from the front. The first site `u` of `A` can topple in `h`. If it never toppled in `B`, it
    would never lose a grain, and `B` could not end in a stable configuration. So `u` is somewhere in `B`. Move its
    first toppling to the front of `B`: nothing else changes. Now both logs begin with `u`, and what is left of them
    starts from the same configuration again. That is the induction. Only the site that topples can lose grains;
    you need this fact three times, so make it a lemma.
H2. Your lemma: `(huv : v ≠ u) : h v ≤ topple h u v`. All four inductions are on a log with the configuration general
    (R7); in `least_action` and `abelian` the other log `B` is general too, because the IH is used with `B.erase u`.
    Milestone 3, case u ≠ v: use the lemma for both pairs, `h v ≤ topple h u v` and `h u ≤ topple h v u`, and
    `topple_comm h u v hu hv` to rewrite what the IH gives. Both theorems: `mem_of_unstable`, `move_to_front`, then the
    IH at `topple h u` and `B.erase u`; `List.perm_cons_erase` (R22) relates `B.erase u` to `B`.
H3. Milestone 1: `funext w; unfold topple; split_ifs <;> subst_vars <;> omega`.
    Your lemma: `unfold topple; rw [if_neg huv]; split_ifs <;> omega`.
    Milestone 2, v ≠ u: `exact List.mem_cons_of_mem u (ih (topple h u) (by omega) hB)`, your lemma as a `have` before it.
    Milestone 3, u ≠ v: `obtain ⟨hl, hr⟩ := ih (topple h u) (by omega) hB hm`, then
    `rw [topple_comm h u v hu hv] at hl hr`, then `rw [List.erase_cons_tail (by simpa using huv)]`, and the end is
    `exact ⟨⟨by omega, hl⟩, hr⟩`.
    Both theorems: `induction A generalizing h B with`; in the step
    `obtain ⟨hl, hr⟩ := move_to_front B h u hu hB hm` and `rw [← hr] at …`.
    `least_action` ends with `rw [(List.perm_cons_erase hm).count_eq v, List.count_cons, List.count_cons]; omega`,
    `abelian` with `exact ⟨h1, (h2.cons u).trans (List.perm_cons_erase hm).symm⟩`.
-/
