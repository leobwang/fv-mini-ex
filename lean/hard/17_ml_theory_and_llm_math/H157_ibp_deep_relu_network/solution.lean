/- H157 | Interval bounds for a deep ReLU network: sound, monotone, tight per layer | 1-1.5 h | interval bound propagation, ReLU network, List.foldl, induction generalizing, Matrix.mulVec, abs, Finset.abs_sum_le_sum_abs, split_ifs, Finset.sum_congr, existential witness, mathlib
GOAL
  Over ℝ (reals, never floats), a width-n ReLU network: a layer `(W, b)` with `W : Matrix (Fin n) (Fin n) ℝ`
  and bias `b : Fin n → ℝ` maps `x` to `relu (W *ᵥ x + b)` coordinatewise (`relu t = max t 0`), and
  `net L x` runs the list of layers `L` first layer first. IBP (interval bound propagation) pushes an
  input box `l ≤ x ≤ u` through a layer as `ibpLayer W b l u = (relu (outMid - outRad), relu (outMid + outRad))`
  with centre `mid = (l + u) / 2`, radius `rad = (u - l) / 2`, `outMid = W *ᵥ mid + b`,
  `outRad = W.map abs *ᵥ rad` (entries `|W i j|`); `ibp L (l, u)` runs it over `L`. `InBox l u x` says
  `l j ≤ x j ≤ u j` for every j. Prove: (A) if x is in the box, `net L x` is in the box `ibp L (l, u)`;
  (B) a smaller input box gives a smaller output box; (C) for one affine layer and `l ≤ u`, each neuron i
  reaches `outMid i + outRad i` at some x in the box and `outMid i - outRad i` at some x'.

GUIDE
  Entries R1–R27: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

open Finset Matrix

namespace H157

-- BEGIN SPEC
def relu (t : ℝ) : ℝ := max t 0

noncomputable def mid {n : ℕ} (l u : Fin n → ℝ) : Fin n → ℝ := fun j => (l j + u j) / 2

noncomputable def rad {n : ℕ} (l u : Fin n → ℝ) : Fin n → ℝ := fun j => (u j - l j) / 2

noncomputable def outMid {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (l u : Fin n → ℝ) : Fin m → ℝ :=
  W *ᵥ mid l u + b

noncomputable def outRad {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (l u : Fin n → ℝ) : Fin m → ℝ :=
  W.map abs *ᵥ rad l u

noncomputable def ibpLayer {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (l u : Fin n → ℝ) : (Fin m → ℝ) × (Fin m → ℝ) :=
  (fun i => relu (outMid W b l u i - outRad W l u i),
    fun i => relu (outMid W b l u i + outRad W l u i))

def InBox {n : ℕ} (l u x : Fin n → ℝ) : Prop := ∀ j, l j ≤ x j ∧ x j ≤ u j

abbrev Layer (n : ℕ) : Type := Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ)

def net {n : ℕ} (L : List (Layer n)) (x : Fin n → ℝ) : Fin n → ℝ :=
  L.foldl (fun x Wb => fun i => relu ((Wb.1 *ᵥ x + Wb.2) i)) x

noncomputable def ibp {n : ℕ} (L : List (Layer n)) (box : (Fin n → ℝ) × (Fin n → ℝ)) :
    (Fin n → ℝ) × (Fin n → ℝ) :=
  L.foldl (fun box Wb => ibpLayer Wb.1 Wb.2 box.1 box.2) box
-- END SPEC

/- SKELETON · affine_sub_outMid   (milestone 1)
  1. open outMid; split both coordinates of a `+`                               R1, R2
  2. `*ᵥ` coordinates → sums; `*` over `-`; split the sums                R3 → R4 → R5
  3. `ring` closes what is left (the two `b i` cancel)
-/
-- MILESTONE (optional: change or delete)
-- output i minus its centre is a weighted sum of the input's offsets from the box centre
theorem affine_sub_outMid {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (l u x : Fin n → ℝ) (i : Fin m) :
    (W *ᵥ x + b) i - outMid W b l u i = ∑ j, W i j * (x j - mid l u j) := by
  unfold outMid
  rw [Pi.add_apply, Pi.add_apply]
  simp only [Matrix.mulVec, dotProduct]
  simp only [mul_sub]
  simp only [sum_sub_distrib]
  ring

/- SKELETON · abs_weighted_sum_le   (milestone 2)
  1. |sum| ≤ sum of |terms|, with its type written out:                            R6
       h1 : |∑ j, W i j * d j| ≤ ∑ j, |W i j * d j|
  2. the term bound  h2 : ∀ j, |W i j * d j| ≤ |W i j| * e j:
     `intro j`, split |·| of the product, multiply `hd j` by |W i j| ≥ 0          R7, R8
  3. add the term bounds over all j:  h3                                           R9
  4. the goal's `(W.map abs *ᵥ e) i` → `∑ j, |W i j| * e j`,
     then finish with `linarith` (from h1 and h3)                         R3, R10, R11
-/
-- MILESTONE (optional: change or delete)
-- the triangle inequality for one row of W: offsets bounded by e move the output by ≤ |W| *ᵥ e
theorem abs_weighted_sum_le {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (d e : Fin n → ℝ)
    (hd : ∀ j, |d j| ≤ e j) (i : Fin m) :
    |∑ j, W i j * d j| ≤ (W.map abs *ᵥ e) i := by
  have h1 : |∑ j, W i j * d j| ≤ ∑ j, |W i j * d j| := abs_sum_le_sum_abs _ _
  have h2 : ∀ j, |W i j * d j| ≤ |W i j| * e j := by
    intro j
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hd j) (abs_nonneg (W i j))
  have h3 := sum_le_sum (fun j (_ : j ∈ univ) => h2 j)
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
  linarith

/- SKELETON · layer_sound   (milestone 3; uses milestones 1 and 2)
  1. `InBox` is a `∀`: `intro i`                                                   R12
  2. the input is within the radius of the centre. Prove first:
       hd : ∀ j, |x j - mid l u j| ≤ rad l u j
     `intro j`, take `hx j` apart, |·| ≤ → two bounds, open mid and rad,
     then `constructor <;> linarith` closes both                        R13, R14, R1, R11
  3. key: milestone 1 at x.
     hle : |∑ j, W i j * (x j - mid l u j)| ≤ outRad W l u i
     is milestone 2 at `e := rad l u`, written with `outRad` (same by definition)     R15
  4. `rw [abs_le] at hle`; then by `linarith` (key, hle):                         R14, R11
       hlo : outMid W b l u i - outRad W l u i ≤ (W *ᵥ x + b) i,  and hhi, the upper one
  5. `constructor`; each goal is `max a 0 ≤ max c 0` read through the definitions:
     `exact` R16 with hlo, then with hhi (no `unfold` needed)                         R16
-/
-- MILESTONE (optional: change or delete)
-- one layer is sound: the IBP box after the layer contains the layer's output
theorem layer_sound {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (b l u x : Fin n → ℝ)
    (hx : InBox l u x) :
    InBox (ibpLayer W b l u).1 (ibpLayer W b l u).2 (fun i => relu ((W *ᵥ x + b) i)) := by
  intro i
  have hd : ∀ j, |x j - mid l u j| ≤ rad l u j := by
    intro j
    obtain ⟨hl, hu⟩ := hx j
    rw [abs_le]
    unfold mid rad
    constructor <;> linarith
  have key := affine_sub_outMid W b l u x i
  -- WHY: milestone 2 says `(W.map abs *ᵥ rad l u) i`; stating it as `outRad W l u i` (the same by
  -- definition) lets `linarith` match it with the goal's `outRad`.
  have hle : |∑ j, W i j * (x j - mid l u j)| ≤ outRad W l u i :=
    abs_weighted_sum_le W _ (rad l u) hd i
  rw [abs_le] at hle
  have hlo : outMid W b l u i - outRad W l u i ≤ (W *ᵥ x + b) i := by linarith
  have hhi : (W *ᵥ x + b) i ≤ outMid W b l u i + outRad W l u i := by linarith
  constructor
  · exact max_le_max hlo le_rfl
  · exact max_le_max hhi le_rfl

/- SKELETON · ibp_sound
  Prove milestone 3 (layer_sound) first.
  1. Induction on L, generalizing l u x: after a layer both the box and the input
     change, so ih must hold for every box and input                                R17
  2. nil: `ibp [] (l, u)` is `(l, u)` and `net [] x` is `x` by definition: `exact hx`    R18
  3. cons Wb L: `exact` ih applied to `_ _ _` and the milestone for the layer
     `(Wb.1, Wb.2)` at l u x. Lean computes the foldl step itself, so it finds the new box
     and the new input from the goal                                                 R18
-/
-- BEGIN SPEC
theorem ibp_sound {n : ℕ} (L : List (Layer n)) (l u x : Fin n → ℝ) (hx : InBox l u x) :
    InBox (ibp L (l, u)).1 (ibp L (l, u)).2 (net L x) :=
-- END SPEC
  by
    -- WHY: the first layer changes the box and the input, so `ih` must quantify over both.
    induction L generalizing l u x with
    | nil => exact hx
    | cons Wb L ih => exact ih _ _ _ (layer_sound Wb.1 Wb.2 l u x hx)

/- SKELETON · layer_monotone   (milestone 4; uses milestones 1 and 2)
  Below, Δ is `∑ j, W i j * (mid l' u' j - mid l u j)`: how far the small box moves the centre of
  output i. The centre moves, so the radius alone is the wrong invariant; the fact is
  |Δ| ≤ outRad W l u i - outRad W l' u' i.
  1. `intro i`
  2. the centre moves by at most the radius lost. Prove first:
       hd : ∀ j, |mid l' u' j - mid l u j| ≤ (rad l u - rad l' u') j
     `intro j`, take `h j` apart, open the vector `-`, |·| ≤ → two bounds,
     open mid and rad, then `constructor <;> linarith`                 R13, R19, R14, R1, R11
  3. key : outMid W b l' u' i - outMid W b l u i = Δ
     is milestone 1 at `x := mid l' u'` (outMid W b l' u' i is that by definition)    R15
  4. hle: milestone 2 at `e := rad l u - rad l' u'`. In hle split `*ᵥ` over `-` and the
     coordinate of the `-`, then restate it with the names:                  R20, R19, R15
       hr : |Δ| ≤ outRad W l u i - outRad W l' u' i
  5. `rw [abs_le] at hr`; then by `linarith` (key, hr):                           R14, R11
       hlo : outMid W b l u i - outRad W l u i ≤ outMid W b l' u' i - outRad W l' u' i
       hhi : outMid W b l' u' i + outRad W l' u' i ≤ outMid W b l u i + outRad W l u i
  6. `exact` the pair ⟨_, _⟩ of R16 with hlo and R16 with hhi                         R16
-/
-- MILESTONE (optional: change or delete)
-- one layer is monotone: a sub-box in gives a sub-box out
theorem layer_monotone {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (b l u l' u' : Fin n → ℝ)
    (h : ∀ j, l j ≤ l' j ∧ u' j ≤ u j) :
    ∀ i, (ibpLayer W b l u).1 i ≤ (ibpLayer W b l' u').1 i ∧
      (ibpLayer W b l' u').2 i ≤ (ibpLayer W b l u).2 i := by
  intro i
  have hd : ∀ j, |mid l' u' j - mid l u j| ≤ (rad l u - rad l' u') j := by
    intro j
    obtain ⟨hl, hu⟩ := h j
    rw [Pi.sub_apply, abs_le]
    unfold mid rad
    constructor <;> linarith
  have key : outMid W b l' u' i - outMid W b l u i = ∑ j, W i j * (mid l' u' j - mid l u j) :=
    affine_sub_outMid W b l u (mid l' u') i
  have hle := abs_weighted_sum_le W _ (rad l u - rad l' u') hd i
  rw [Matrix.mulVec_sub, Pi.sub_apply] at hle
  have hr : |∑ j, W i j * (mid l' u' j - mid l u j)| ≤ outRad W l u i - outRad W l' u' i := hle
  rw [abs_le] at hr
  have hlo : outMid W b l u i - outRad W l u i ≤ outMid W b l' u' i - outRad W l' u' i := by
    linarith
  have hhi : outMid W b l' u' i + outRad W l' u' i ≤ outMid W b l u i + outRad W l u i := by
    linarith
  exact ⟨max_le_max hlo le_rfl, max_le_max hhi le_rfl⟩

/- SKELETON · ibp_monotone
  Prove milestone 4 (layer_monotone) first.
  1. Induction on L, generalizing l u l' u' (both boxes change after a layer)        R17
  2. nil: the goal is `h` by definition: `exact h`                                  R18
  3. cons Wb L: `exact` ih at `_ _ _ _`, fed by the milestone for `(Wb.1, Wb.2)`    R18
-/
-- BEGIN SPEC
theorem ibp_monotone {n : ℕ} (L : List (Layer n)) (l u l' u' : Fin n → ℝ)
    (h : ∀ j, l j ≤ l' j ∧ u' j ≤ u j) :
    ∀ j, (ibp L (l, u)).1 j ≤ (ibp L (l', u')).1 j ∧ (ibp L (l', u')).2 j ≤ (ibp L (l, u)).2 j :=
-- END SPEC
  by
    induction L generalizing l u l' u' with
    | nil => exact h
    | cons Wb L ih => exact ih _ _ _ _ (layer_monotone Wb.1 Wb.2 l u l' u' h)

/- SKELETON · witness_terms   (milestone 5)
  1. open mid and rad                                                              R1
  2. split both `if`s at once: `split_ifs with hw`                                  R21
  3. goal `0 ≤ w`:  |w| → w, then `constructor <;> ring`                            R22
     goal `¬0 ≤ w`: |w| → -w, then `constructor <;> ring`                           R23
-/
-- MILESTONE (optional: change or delete)
-- the corner chosen by the sign of a weight w makes that weight's term ± |w| * rad
theorem witness_terms {n : ℕ} (w : ℝ) (l u : Fin n → ℝ) (j : Fin n) :
    w * ((if 0 ≤ w then u j else l j) - mid l u j) = |w| * rad l u j ∧
      w * ((if 0 ≤ w then l j else u j) - mid l u j) = -(|w| * rad l u j) := by
  unfold mid rad
  split_ifs with hw
  · rw [abs_of_nonneg hw]
    constructor <;> ring
  · rw [abs_of_neg (not_le.mp hw)]
    constructor <;> ring

/- SKELETON · affine_bounds_attained
  Prove milestones 1 and 5 first.
  Below, xU is `fun j => if 0 ≤ W i j then u j else l j` (the corner that pushes neuron i up)
  and xL is `fun j => if 0 ≤ W i j then l j else u j` (the corner that pushes it down).
  1. Give xU and xL, leave the four conjuncts open: `refine ⟨xU, xL, ?_, ?_, ?_, ?_⟩`  R24
  2. InBox l u xU: `intro j`, β-reduce, `split_ifs`; each goal is `l j ≤ u j ∧ u j ≤ u j`
     or `l j ≤ l j ∧ l j ≤ u j`: `exact` the pair from `h j` and `le_rfl`     R12, R25, R21
     InBox l u xL: the same
  3. upper equation. key: milestone 1 at xU. Then
       hs : ∑ j, W i j * ((if 0 ≤ W i j then u j else l j) - mid l u j) = outRad W l u i
     the sums agree term by term (milestone 5, first half): `exact` R26. It reads
     `outRad W l u i` as the sum `∑ j, |W i j| * rad l u j` by itself                 R26
     finish with `linarith` (key, hs)                                                R11
  4. lower equation: the same with xL and `= -outRad W l u i`, but `rw` needs to see the sum:
     open outRad, its coordinate → a sum, move the minus inside it, then
     milestone 5, second half, by R26; finish with `linarith`        R1, R3, R27, R26, R11
-/
-- BEGIN SPEC
theorem affine_bounds_attained {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (l u : Fin n → ℝ) (h : ∀ j, l j ≤ u j) (i : Fin m) :
    ∃ x x', InBox l u x ∧ InBox l u x' ∧
      (W *ᵥ x + b) i = outMid W b l u i + outRad W l u i ∧
      (W *ᵥ x' + b) i = outMid W b l u i - outRad W l u i :=
-- END SPEC
  by
    refine ⟨fun j => if 0 ≤ W i j then u j else l j, fun j => if 0 ≤ W i j then l j else u j,
      ?_, ?_, ?_, ?_⟩
    · intro j
      dsimp only
      split_ifs
      · exact ⟨h j, le_rfl⟩
      · exact ⟨le_rfl, h j⟩
    · intro j
      dsimp only
      split_ifs
      · exact ⟨le_rfl, h j⟩
      · exact ⟨h j, le_rfl⟩
    · have key := affine_sub_outMid W b l u (fun j => if 0 ≤ W i j then u j else l j) i
      have hs : ∑ j, W i j * ((if 0 ≤ W i j then u j else l j) - mid l u j) = outRad W l u i := by
        exact sum_congr rfl (fun j _ => (witness_terms (W i j) l u j).1)
      linarith
    · have key := affine_sub_outMid W b l u (fun j => if 0 ≤ W i j then l j else u j) i
      have hs : ∑ j, W i j * ((if 0 ≤ W i j then l j else u j) - mid l u j) = -outRad W l u i := by
        -- WHY: `rw` needs the sum written out; `exact` alone found it in the upper case.
        unfold outRad
        simp only [Matrix.mulVec, dotProduct]
        rw [← sum_neg_distrib]
        exact sum_congr rfl (fun j _ => (witness_terms (W i j) l u j).2)
      linarith

end H157

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Work one layer at a time. (A) and (B) are inductions on `L` that generalize everything the
    first layer changes (the box, the input, the second box), with a one-layer fact in the `cons`
    case. Both one-layer facts come from one inequality: if `|d j| ≤ e j` for all j, then
    `|∑ j, W i j * d j| ≤ (W.map abs *ᵥ e) i`. Soundness uses `d = x - mid`, `e = rad`. Monotonicity
    uses `d = mid' - mid`, `e = rad - rad'`: the centre moves, and `|mid' - mid| ≤ rad - rad'`.
    (C): take `x j = u j` where `W i j ≥ 0` and `l j` elsewhere; then every term of the weighted sum
    is `|W i j| * rad j`.
H2. (Entries R1–R11 for milestones 1–2, R12–R16 for one layer, R17–R18 for the inductions,
    R19–R20 for (B), R21–R27 for (C).) Milestone 1 is M269's identity: `unfold outMid`, `rw [Pi.add_apply, Pi.add_apply]`,
    `simp only [Matrix.mulVec, dotProduct]`, `simp only [mul_sub]`, `simp only [sum_sub_distrib]`,
    `ring`. Milestone 2: `abs_sum_le_sum_abs`, termwise `abs_mul` + `mul_le_mul_of_nonneg_left`,
    `sum_le_sum`, then `simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]; linarith`.
    State milestone 2's result with `outRad` (`have hle : … ≤ outRad W l u i := …`): Lean accepts it
    because the two agree by definition, and `linarith` then sees the names the goal uses. For (B)
    use `rw [Matrix.mulVec_sub, Pi.sub_apply] at hle` first. Through relu: `max_le_max h le_rfl`.
    Inductions: `induction L generalizing l u x with | nil => exact hx | cons Wb L ih => …`.
    Witness terms: `unfold mid rad; split_ifs with hw`, then `abs_of_nonneg hw` or
    `abs_of_neg (not_le.mp hw)` and `constructor <;> ring`.
H3. Sound: `| cons Wb L ih => exact ih _ _ _ (layer_sound Wb.1 Wb.2 l u x hx)`; monotone:
    `exact ih _ _ _ _ (layer_monotone Wb.1 Wb.2 l u l' u' h)`.
    layer_sound: `intro i`; `hd` by `intro j; obtain ⟨hl, hu⟩ := hx j; rw [abs_le]; unfold mid rad;
    constructor <;> linarith`; `have key := affine_sub_outMid W b l u x i`;
    `have hle : |∑ j, W i j * (x j - mid l u j)| ≤ outRad W l u i := abs_weighted_sum_le W _ (rad l u) hd i`;
    `rw [abs_le] at hle`; `hlo`, `hhi` by `linarith`; `constructor`, `exact max_le_max hlo le_rfl`, ….
    layer_monotone: the same with `hd : ∀ j, |mid l' u' j - mid l u j| ≤ (rad l u - rad l' u') j`
    (start with `rw [Pi.sub_apply, abs_le]`), `key : outMid W b l' u' i - outMid W b l u i = … :=
    affine_sub_outMid W b l u (mid l' u') i`, `have hle := abs_weighted_sum_le W _ (rad l u - rad l' u') hd i`,
    `rw [Matrix.mulVec_sub, Pi.sub_apply] at hle`, `have hr : |…| ≤ outRad W l u i - outRad W l' u' i := hle`.
    Tight: `refine ⟨fun j => if 0 ≤ W i j then u j else l j, fun j => if 0 ≤ W i j then l j else u j,
    ?_, ?_, ?_, ?_⟩`; boxes by `intro j; dsimp only; split_ifs` and `exact ⟨h j, le_rfl⟩` /
    `exact ⟨le_rfl, h j⟩`; for `hs`: `exact sum_congr rfl (fun j _ => (witness_terms (W i j) l u j).1)`
    (lower: first `unfold outRad; simp only [Matrix.mulVec, dotProduct]; rw [← sum_neg_distrib]`, then the same with `.2`); then `linarith`.
-/
