/- H173 | Count-min error bound with a random hash | 1-1.5 h | random hash function, expectation, linearity, indicator, collision counting, Finset.card_nbij', Function.update, Markov's inequality, List.countP, div_le_div_iff₀, sketch, mathlib
GOAL
  One row of a count-min sketch: a hash function `h : U → Fin w` sends each item of a finite type `U` to
  one of `w` columns, and `counter h s x` is the number of items of the stream (list) `s` that land in the
  column of `x`. It is at least the true count `s.count x`; the difference is the excess, caused by
  collisions. Now choose `h` uniformly at random among ALL functions `U → Fin w`. For a real-valued `X` and
  an event `A` that depend on `h`, `E X` is the average of `X h` over all `h`, and `Pr A` is the fraction
  of the `h` with `A h`. Prove: (1) the expected excess is `(s.length - s.count x) / w`; (2) for a
  nonempty stream and `ε > 0`, the excess is at least `ε * s.length` with probability at most `1 / (ε * w)`.

GUIDE
  Entries R1–R47: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace H173

-- BEGIN SPEC
def counter {U : Type} {w : ℕ} (h : U → Fin w) (s : List U) (x : U) : ℕ :=
  s.countP fun y => h y = h x

noncomputable def E {U : Type} [Fintype U] [DecidableEq U] {w : ℕ} (X : (U → Fin w) → ℝ) : ℝ :=
  (∑ h : U → Fin w, X h) / Fintype.card (U → Fin w)

noncomputable def Pr {U : Type} [Fintype U] [DecidableEq U] {w : ℕ} (A : (U → Fin w) → Prop)
    [DecidablePred A] : ℝ :=
  ((Finset.univ.filter A).card : ℝ) / Fintype.card (U → Fin w)
-- END SPEC

/- SKELETON · excess_eq   (milestone 1; used in both spec theorems)
  1. Unfold `counter`, then induct on the stream:                                     R1 → R2
       empty stream:                                                                  `simp`
  2. `y :: s`: split one item off both counts:                                        R3 → R4
  3. Is `y` equal to `x`?                                                             R5
       y = x:  the filter drops y; then use `ih` right to left; compute the `if`s     R6, rw [← ih], R9
       y ≠ x:  the filter keeps y; split the sum; use `ih` right to left              R7 → R8, rw [← ih]
               ⊢ ↑((…) + if decide (h y = h x) = true then 1 else 0) - ↑((…) + if (y == x) = true then 1 else 0) =
                   (if h y = h x then 1 else 0) + (↑(…) - ↑(List.count x s))
               does y collide with x? In each case compute the `if`s; `ring` if a
               goal is left                                                           R5 → R9
-/
-- MILESTONE (optional: change or delete)
-- the excess is a sum of indicators: one term per item other than x, equal to 1 if that item collides
theorem excess_eq {U : Type} [DecidableEq U] {w : ℕ} (h : U → Fin w) (s : List U) (x : U) :
    (counter h s x : ℝ) - s.count x =
      ((s.filter (· ≠ x)).map fun y => if h y = h x then (1 : ℝ) else 0).sum := by
  unfold counter
  induction s with
  | nil => simp
  | cons y s ih =>
    rw [List.countP_cons, List.count_cons]
    by_cases hy : y = x
    · rw [List.filter_cons_of_neg (by simp [hy]), ← ih]
      simp [hy]
    · rw [List.filter_cons_of_pos (by simp [hy]), List.map_cons, List.sum_cons, ← ih]
      by_cases hc : h y = h x
      · simp [hy, hc]
        ring
      · simp [hy, hc]

/- SKELETON · collide   (milestone 2; independent of 1; expected_collisions uses it)
  1. Say it as "two finite sets have the same size", as a fact:
       h1 : (univ ×ˢ (the colliding h)).card = (univ : Finset (U → Fin w)).card
     where the first `univ` is `Finset (Fin w)`: a pair is a column k and a colliding h.
     Prove h1 with two maps that undo each other. Both overwrite one value of a function. R10
       forward maps into univ; back maps into the pairs:                              R11, then R12–R14
       back after forward: first get `p.2 y = p.2 x` from the membership, then
       ⊢ (fun g => (…)) ((fun p => (…)) p) = p                                        R15, then R12–R14
       forward after back:                                                            R12–R14
  2. Turn the sizes in `h1` into `w * (…)` and `Fintype.card (…)`:                    R16 → R17 → R18
-/
-- MILESTONE (optional: change or delete)
-- an item other than x collides with x under exactly one in w of all hash functions
theorem collide {U : Type} [Fintype U] [DecidableEq U] {w : ℕ} {x y : U} (hxy : y ≠ x) :
    w * (Finset.univ.filter fun h : U → Fin w => h y = h x).card = Fintype.card (U → Fin w) := by
  have h1 : ((Finset.univ : Finset (Fin w)) ×ˢ
      (Finset.univ.filter fun h : U → Fin w => h y = h x)).card
      = (Finset.univ : Finset (U → Fin w)).card := by
    -- WHY: a colliding h has the same value at y and at x, so overwriting the value at y loses nothing
    refine Finset.card_nbij' (fun p => Function.update p.2 y p.1)
      (fun g => (g y, Function.update g y (g x))) ?_ ?_ ?_ ?_
    · intro p _
      simp
    · intro g _
      simp [hxy.symm]
    · intro p hp
      have hp' : p.2 y = p.2 x := by simpa using hp
      simp [hxy.symm, ← hp']
    · intro g _
      simp
  rw [Finset.card_product, Finset.card_univ, Finset.card_univ, Fintype.card_fin] at h1
  exact h1

/- SKELETON · expected_collisions   (milestone 3; uses milestone 2; expected_excess uses it)
  1. Induct on L. Empty list: `simp [E]`.                                             R2
  2. `y :: L`: every item of L is ≠ x, so `ih` applies; keep the result as `ih'`:     R19
  3. Open `E` and split the list sum under the `∑`, in `ih'` and in the goal:         R20 (with R8's lemmas)
  4. Linearity: split the `∑`, split the fraction, use `ih'`, turn the sum of the
     indicator into a count:                                                          R21 → R22, rw [ih'], R23
       ⊢ ↑{x_1 | x_1 y = x_1 x}.card / ↑(Fintype.card (U → Fin w)) + ↑L.length / ↑w = ↑(y :: L).length / ↑w
  5. Split the right side the same way; swap the two terms on the left; drop the
     common term:                                                                     R24 → R22 → R25 → R26
       ⊢ ↑{x_1 | x_1 y = x_1 x}.card / ↑(Fintype.card (U → Fin w)) = 1 / ↑w
  6. Facts, in ℝ: milestone 2 for y; `w ≠ 0`; the number of functions is ≠ 0:         R27, R28
  7. Cross-multiply, then finish from milestone 2's fact:                             R29, `linarith`
-/
-- MILESTONE (optional: change or delete)
-- linearity of expectation: each item other than x contributes 1 / w
theorem expected_collisions {U : Type} [Fintype U] [DecidableEq U] {w : ℕ} [NeZero w] (x : U)
    (L : List U) (hL : ∀ y ∈ L, y ≠ x) :
    E (fun h : U → Fin w => (L.map fun y => if h y = h x then (1 : ℝ) else 0).sum)
      = L.length / w := by
  induction L with
  | nil => simp [E]
  | cons y L ih =>
    have ih' := ih fun z hz => hL z (List.mem_cons_of_mem y hz)
    simp only [E, List.map_cons, List.sum_cons] at ih' ⊢
    rw [Finset.sum_add_distrib, add_div, ih', Finset.sum_boole]
    rw [List.length_cons, Nat.cast_add_one, add_div, add_comm]
    congr 1
    have hc : (w : ℝ) * (Finset.univ.filter fun h : U → Fin w => h y = h x).card
        = Fintype.card (U → Fin w) := by
      exact_mod_cast collide (hL y List.mem_cons_self)
    have hw : (w : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne w)
    have hN : (Fintype.card (U → Fin w) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    rw [div_eq_div_iff hN hw]
    linarith

/- SKELETON · markov_finite   (milestone 4; independent of 1–3; tail uses it)
  1. First the inequality without fractions, as a fact:
       h1 : (number of h with t ≤ X h) * t ≤ ∑ h, X h
     write the product as `n • t`; chain two inequalities:                            R30 → R31
       each of these h contributes at least t:                                        R32 (its argument by R33)
       leaving out the other h only lowers the sum:                                   R34
  2. Unfold `Pr` and `E`; bring both sides to the shape `(…) / (number of functions)`: R1 → R35
       ⊢ ↑{h | t ≤ X h}.card / ↑(Fintype.card (U → Fin w)) ≤ (∑ h, X h) / t / ↑(Fintype.card (U → Fin w))
  3. Compare the numerators, move `t` across, use `h1`:                               R36 → R37
-/
-- MILESTONE (optional: change or delete)
-- Markov's inequality for a finite average
theorem markov_finite {U : Type} [Fintype U] [DecidableEq U] {w : ℕ} (X : (U → Fin w) → ℝ)
    (hX : ∀ h, 0 ≤ X h) (t : ℝ) (ht : 0 < t) : Pr (fun h => t ≤ X h) ≤ E X / t := by
  have h1 : ((Finset.univ.filter fun h => t ≤ X h).card : ℝ) * t ≤ ∑ h, X h := by
    rw [← nsmul_eq_mul]
    refine le_trans (Finset.card_nsmul_le_sum _ X t fun h hh => (Finset.mem_filter.1 hh).2) ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun h _ _ => hX h
  unfold Pr E
  rw [div_right_comm]
  gcongr
  rw [le_div_iff₀ ht]
  exact h1

/- SKELETON · expected_excess
  Milestones 1 and 3 are used here (3 needs 2).
  1. Rewrite the excess with milestone 1; it sits under `fun h`:                      R20
  2. Apply milestone 3 to the filtered list; its items are ≠ x (`by simp`):           rw [expected_collisions …]
       ⊢ ↑(List.filter (fun x_1 => decide (x_1 ≠ x)) s).length / ↑w = (↑s.length - ↑(List.count x s)) / ↑w
  3. hlen : s.length = s.count x + (the length of the filtered list)
       length of a filter → a count; split `s.length` into two counts; unfold
       `List.count`; `simp` matches the conditions                                    R38 → R39 → R40
  4. Put `hlen` into the goal; cast the sum; cancel:                                  rw [hlen], R41
-/
-- BEGIN SPEC
theorem expected_excess {U : Type} [Fintype U] [DecidableEq U] {w : ℕ} [NeZero w] (s : List U)
    (x : U) : E (fun h : U → Fin w => (counter h s x : ℝ) - s.count x)
      = ((s.length : ℝ) - s.count x) / w :=
-- END SPEC
  by
    simp only [excess_eq]
    rw [expected_collisions x _ (by simp)]
    have hlen : s.length = s.count x + (s.filter (· ≠ x)).length := by
      rw [← List.countP_eq_length_filter, List.length_eq_countP_add_countP (· == x), List.count]
      simp
    rw [hlen, Nat.cast_add, add_sub_cancel_left]

/- SKELETON · tail
  Milestones 1 and 4 and `expected_excess` are used here.
  1. Positivity facts in ℝ: `0 < s.length` (this is where `s ≠ []` matters), `0 < w`:  R28
  2. hX : the excess is ≥ 0 for every h. Rewrite it with milestone 1; every term of
     the list sum is an indicator, 1 or 0:                                            R42 → R43 → R44
  3. Markov (milestone 4) with t = ε * s.length; chain it with the rest:              R31
  4. rw [expected_excess]:
       ⊢ (↑s.length - ↑(List.count x s)) / ↑w / (ε * ↑s.length) ≤ 1 / (ε * ↑w)
     one fraction on the left, then cross-multiply; the denominators are positive:    R45 → R46
       ⊢ (↑s.length - ↑(List.count x s)) * (ε * ↑w) ≤ 1 * (↑w * (ε * ↑s.length))
  5. The two sides differ by a product of numbers ≥ 0. Add `0 ≤` that product as a
     fact, then `linarith`:                                                           R47
-/
-- BEGIN SPEC
theorem tail {U : Type} [Fintype U] [DecidableEq U] {w : ℕ} [NeZero w] (s : List U) (x : U)
    (ε : ℝ) (hs : s ≠ []) (hε : 0 < ε) :
    Pr (fun h : U → Fin w => ε * s.length ≤ (counter h s x : ℝ) - s.count x) ≤ 1 / (ε * w) :=
-- END SPEC
  by
    -- WHY: for s = [] the event is `0 ≤ 0`, which always holds, so Pr = 1 and the bound can fail
    have hn : (0 : ℝ) < s.length := Nat.cast_pos.2 (List.length_pos_iff.2 hs)
    have hw : (0 : ℝ) < w := Nat.cast_pos.2 (NeZero.pos w)
    have hX : ∀ h : U → Fin w, 0 ≤ (counter h s x : ℝ) - s.count x := by
      intro h
      rw [excess_eq]
      apply List.sum_nonneg
      intro a ha
      obtain ⟨y, _, rfl⟩ := List.mem_map.1 ha
      split_ifs <;> norm_num
    refine le_trans (markov_finite _ hX (ε * s.length) (by positivity)) ?_
    rw [expected_excess, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hc : (0 : ℝ) ≤ s.count x * (ε * w) := by positivity
    linarith

end H173

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The excess counts the stream items other than x that collide with x: a sum of 0/1 terms, one per item.
    The average of a sum is the sum of the averages, so the only probability you need is that of ONE
    collision. For the tail, use Markov's inequality: a quantity ≥ 0 with a small average is rarely large.
H2. Milestone 1 (R1–R9): induction on the stream, with cases on `y = x` and on `h y = h x`. Milestone 2
    (R10–R18): from a column and a colliding hash you can build an arbitrary hash by overwriting the value
    at y, and undo it by giving y the value at x again. Milestone 3 (R19–R29): induction on the list, one `1 / w`
    per item. Milestone 4 (R30–R37): the h in the event contribute at least t each to the total.
    `expected_excess` (R38–R41): milestones 1 and 3, then the length of the filtered list. `tail`
    (R42–R47): milestone 4 with t = ε * s.length, then only fractions are left.
H3. Milestone 2: `refine Finset.card_nbij' (fun p => Function.update p.2 y p.1)
      (fun g => (g y, Function.update g y (g x))) ?_ ?_ ?_ ?_`, and `simp [hxy.symm]` in the goals.
    Milestone 3: `simp only [E, List.map_cons, List.sum_cons] at ih' ⊢`, then
      `rw [Finset.sum_add_distrib, add_div, ih', Finset.sum_boole]`.
    Milestone 4: `refine le_trans (Finset.card_nsmul_le_sum _ X t ?_) ?_`.
    `expected_excess`: `simp only [excess_eq]`, `rw [expected_collisions x _ (by simp)]`.
    `tail`: `refine le_trans (markov_finite _ hX (ε * s.length) (by positivity)) ?_`; the last fact is
      `have hc : (0 : ℝ) ≤ s.count x * (ε * w) := by positivity`.
-/
