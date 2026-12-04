/- M346 | CuTe rank-2 layouts: non-overlapping strides are injective | 20 min | GPU kernels, CuTe layouts, Function.Injective, rintro on pairs, Nat.add_mul_div_left, Nat.div_eq_of_lt, Prod.ext, Fin.ext, Fin.pos, Function.Injective.comp, Prod.swap, collision witness, mathlib
GOAL
  The CuTe layout `(s0, s1):(d0, d1)` maps a coordinate `(c0, c1)` (`c0 < s0`, `c1 < s1`) to `d0 * c0 + d1 * c1`.
  Part 1: it is injective if `0 < d0` and `d0 * (s0 - 1) < d1`. Part 2: LayoutLeft `(s0, s1):(1, s0)` and
  LayoutRight `(s0, s1):(s1, 1)` are injective. Part 3: that `<` cannot become `≤`, and `0 < d0` cannot go.

GUIDE
  Entries R1–R26: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M346

-- BEGIN SPEC
-- CuTe: `Layout<Shape<s0, s1>, Stride<d0, d1>>`, `L(make_coord(c0, c1)) == c0*d0 + c1*d1`
-- (`crd2idx`). Mode 0 (`c0`, shape `s0`, stride `d0`) is innermost. Written stride first.
def layout (s0 s1 d0 d1 : ℕ) (c : Fin s0 × Fin s1) : ℕ := d0 * c.1.val + d1 * c.2.val

-- CuTe: `make_layout(make_shape(s0, s1), LayoutLeft{})` is `(s0, s1):(1, s0)`, column-major.
def layoutLeft (s0 s1 : ℕ) : Fin s0 × Fin s1 → ℕ := layout s0 s1 1 s0

-- CuTe: `make_layout(make_shape(s0, s1), LayoutRight{})` is `(s0, s1):(s1, 1)`, row-major.
def layoutRight (s0 s1 : ℕ) : Fin s0 × Fin s1 → ℕ := layout s0 s1 s1 1
-- END SPEC

/- SKELETON · layout_injective
  1. Take two coordinate pairs and their equal offsets (rintro ⟨a0, a1⟩ ⟨b0, b1⟩ hab);
     the goal is `(a0, a1) = (b0, b1)`:                                                     R1
  2. Unfold `layout` in `hab`: `d0 * ↑a0 + d1 * ↑a1 = d0 * ↑b0 + d1 * ↑b1`:                 R2
  3. The inner offsets lie below the outer stride,
       `ha : d0 * ↑a0 < d1` and `hb : d0 * ↑b0 < d1`
     (`↑a0 ≤ s0 - 1`, times `d0`, then `h`), and `hd1 : 0 < d1` from `h`:                   R3 → R4 → R5, R6
  4. Outer coordinates agree, `h1 : ↑a1 = ↑b1`: divide both sides of `hab` by `d1`
     (`have e : (…) / d1 = (…) / d1`); split the quotients with `rw … at e` (the first
     `rw` hits the left side, the only first match; a second `rw` takes the right side);
     send `d0 * ↑a0 / d1` and `d0 * ↑b0 / d1` to `0`; then `e : 0 + ↑a1 = 0 + ↑b1`:         R7 → R8, R8 → R9 → R10
  5. Inner coordinates agree, `h2 : ↑a0 = ↑b0`: put `h1` into `hab`, cancel the equal
     outer term `d1 * ↑b1`, then cancel the factor `d0` (uses `h0`):                         R11 → R12 → R13
  6. Equal coordinates → equal pairs:                                                        R15 with R14
-/
-- BEGIN SPEC
theorem layout_injective (s0 s1 d0 d1 : ℕ) (h0 : 0 < d0) (h : d0 * (s0 - 1) < d1) :
    Function.Injective (layout s0 s1 d0 d1) :=
-- END SPEC
  by
    rintro ⟨a0, a1⟩ ⟨b0, b1⟩ hab
    simp only [layout] at hab
    -- WHY: the inner mode's largest offset is `d0 * (s0 - 1)`, and `h` puts it below `d1`.
    have ha : d0 * a0.val < d1 :=
      lt_of_le_of_lt (Nat.mul_le_mul_left d0 (Nat.le_sub_one_of_lt a0.isLt)) h
    have hb : d0 * b0.val < d1 :=
      lt_of_le_of_lt (Nat.mul_le_mul_left d0 (Nat.le_sub_one_of_lt b0.isLt)) h
    have hd1 : 0 < d1 := Nat.zero_lt_of_lt h
    have h1 : a1.val = b1.val := by
      have e : (d0 * a0.val + d1 * a1.val) / d1 = (d0 * b0.val + d1 * b1.val) / d1 := by rw [hab]
      -- WHY: each `rw` is instantiated at its first match: the left side, then the right side.
      rw [Nat.add_mul_div_left _ _ hd1] at e
      rw [Nat.add_mul_div_left _ _ hd1] at e
      rw [Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb] at e
      omega
    have h2 : a0.val = b0.val := by
      rw [h1] at hab
      exact Nat.eq_of_mul_eq_mul_left h0 (Nat.add_right_cancel hab)
    exact Prod.ext (Fin.ext h2) (Fin.ext h1)

/- SKELETON · left_right_injective
  1. Split the `∧`:                                                                         refine ⟨?_, ?_⟩
  2. LayoutLeft: take two coordinates and their equal offsets (intro x y hxy: R1 without the
     patterns). The coordinate `x.1 : Fin s0` exists, so `hs0 : 0 < s0`:                     R1, R17
     Then Part 1 with strides `1, s0`, applied to `hxy`; `exact` unfolds `layoutLeft`. The
     side conditions are `0 < 1` and `1 * (s0 - 1) < s0` (uses `hs0`):                        R16, R10
  3. LayoutRight: Part 1 does NOT apply as it is (it would need `s1 * (s0 - 1) < 1`).
     Prove `e : layoutRight s0 s1 = layoutLeft s1 s0 ∘ Prod.swap`: `funext c`, `simp`
     with the three layout names, then the two sums differ only in order:                   R18, R19, R20
  4. rw [e]; intro x y hxy; `x.2 : Fin s1` gives `hs1 : 0 < s1`. Then Part 1 for LayoutLeft
     of the swapped shape `(s1, s0)` (uses `hs1`), composed with the swap, applied to `hxy`:  R17, R16, R21, R22, R25
-/
-- BEGIN SPEC
theorem left_right_injective (s0 s1 : ℕ) :
    Function.Injective (layoutLeft s0 s1) ∧ Function.Injective (layoutRight s0 s1) :=
-- END SPEC
  by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      -- WHY: no hypothesis says `0 < s0`, but the coordinate `x.1 : Fin s0` exists.
      have hs0 := x.1.pos
      -- WHY: `layoutLeft s0 s1` unfolds to `layout s0 s1 1 s0`; `omega` proves `1 * (s0 - 1) < s0`.
      exact layout_injective s0 s1 1 s0 Nat.one_pos (by omega) hxy
    · -- WHY: Part 1 cannot take strides `(s1, 1)`: it would need `s1 * (s0 - 1) < 1`.
      have e : layoutRight s0 s1 = layoutLeft s1 s0 ∘ Prod.swap := by
        funext c
        simp [layoutRight, layoutLeft, layout]
        rw [add_comm]
      rw [e]
      intro x y hxy
      have hs1 := x.2.pos
      exact (layout_injective s1 s0 1 s1 Nat.one_pos (by omega)).comp Prod.swap_injective hxy

/- SKELETON · hypotheses_needed
  1. Split the `∧`:                                                                         refine ⟨?_, ?_⟩
  In each half:
  2. Assume injectivity (intro hf); the goal is `False`:                                    R23
  3. State the collision `hcol : layout … x = layout … y`, building the coordinates as
     `⟨k, by omega⟩` (uses `hs`); `simp [layout]` proves it:                                 R24
       `d1 = d0 * (s0 - 1)`: the last inner coordinate `(s0 - 1, 0)` and the first outer
       coordinate `(0, 1)` both land at `d0 * (s0 - 1)`;
       `d0 = 0`: `(0, 0)` and `(1, 0)` both land at `0`.
  4. Injectivity turns `hcol` into an equation of pairs `e`:                                R25
  5. `e` is false, so `simp at e` closes the goal:                                           R26
-/
-- BEGIN SPEC
theorem hypotheses_needed (s0 d0 d1 : ℕ) (hs : 2 ≤ s0) :
    ¬Function.Injective (layout s0 2 d0 (d0 * (s0 - 1))) ∧
      ¬Function.Injective (layout s0 2 0 d1) :=
-- END SPEC
  by
    refine ⟨?_, ?_⟩
    · intro hf
      -- WHY: the last inner coordinate `(s0 - 1, 0)` lands on the first outer one, `(0, 1)`.
      have hcol : layout s0 2 d0 (d0 * (s0 - 1)) (⟨s0 - 1, by omega⟩, 0) =
          layout s0 2 d0 (d0 * (s0 - 1)) (⟨0, by omega⟩, 1) := by
        simp [layout]
      have e := hf hcol
      simp at e
    · intro hf
      have hcol : layout s0 2 0 d1 (⟨0, by omega⟩, 0) = layout s0 2 0 d1 (⟨1, by omega⟩, 0) := by
        simp [layout]
      have e := hf hcol
      simp at e

end M346

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Part 1: the inner part `d0 * c0` of an offset is below `d1`, so the offset divided by `d1` is
    the outer coordinate `c1`. Once the outer coordinates agree, cancel them, then cancel `d0`.
    Part 2: LayoutRight `(s0, s1):(s1, 1)` is LayoutLeft `(s1, s0):(1, s1)` read through
    `Prod.swap`. Part 3: name two coordinates with the same offset.
H2. Bounds: `lt_of_le_of_lt (Nat.mul_le_mul_left d0 (Nat.le_sub_one_of_lt a0.isLt)) h`.
    Outer: `have e : (d0 * a0.val + d1 * a1.val) / d1 = (d0 * b0.val + d1 * b1.val) / d1 := by rw [hab]`,
    then `rw [Nat.add_mul_div_left _ _ hd1] at e` twice, `rw [Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb] at e`,
    `omega`. Inner: `rw [h1] at hab`, then `Nat.add_right_cancel` and `Nat.eq_of_mul_eq_mul_left h0`.
    Part 2: `intro x y hxy`, then `have hs0 := x.1.pos` (no hypothesis says `0 < s0`, but a coordinate
    exists); for LayoutRight, `have e : layoutRight s0 s1 = layoutLeft s1 s0 ∘ Prod.swap`.
H3. Part 1 ends with `exact Prod.ext (Fin.ext h2) (Fin.ext h1)`. Part 2:
    `exact layout_injective s0 s1 1 s0 Nat.one_pos (by omega) hxy`; for `e`,
    `funext c; simp [layoutRight, layoutLeft, layout]; rw [add_comm]`; then `rw [e]`,
    `intro x y hxy`, `have hs1 := x.2.pos` and
    `exact (layout_injective s1 s0 1 s1 Nat.one_pos (by omega)).comp Prod.swap_injective hxy`.
    Part 3, first half: `intro hf`,
    `have hcol : layout s0 2 d0 (d0 * (s0 - 1)) (⟨s0 - 1, by omega⟩, 0) = layout s0 2 d0 (d0 * (s0 - 1)) (⟨0, by omega⟩, 1) := by simp [layout]`,
    `have e := hf hcol`, `simp at e`; the second half uses `(⟨0, by omega⟩, 0)` and `(⟨1, by omega⟩, 0)`.
-/
