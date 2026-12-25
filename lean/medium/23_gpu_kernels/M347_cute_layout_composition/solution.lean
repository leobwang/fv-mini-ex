/- M347 | CuTe composition with a strided layout | 10 min | GPU kernels, CuTe layouts, layout composition, funext, Function.comp_apply, Nat.mul_mod_mul_left, Nat.mul_div_mul_left, ring, rintro, omega, mathlib
GOAL
  A CuTe layout `(s0, s1):(d0, d1)` (shape : stride) sends a linear index `x` to a memory offset.
  CuTe reads `x` colexicographically, as the coordinate `(x % s0, x / s0)` (mode 0 innermost), so the
  offset is `L2 s0 d0 d1 x = (x % s0)·d0 + (x / s0)·d1`; the outer size `s1` does not enter it.
  Composing layouts is composing functions, `(A ∘ B)(i) = A(B(i))`, and `B = (n):(r)` is the strided
  layout `i ↦ r·i`.
  Part 1: when the stride `r > 0` divides the inner shape, `s0 = r·q`, then `A ∘ B` is the layout
  `(q, s1):(r·d0, d1)`: `L2 (r·q) d0 d1 ∘ (i ↦ r·i) = L2 q (r·d0) d1`, at every index. (`r ∣ s0` is
  enough but not needed: CuTe also composes `(4, 2):(1, 10)` with `(2):(3)`, giving `(2):(3)`.)
  Part 2: a composition CuTe rejects. For `A = (4, 2):(1, 10)` and `B = (3):(3)` the offsets
  `A(B(i))`, i = 0, 1, 2, are 0, 3, 12, and no single-mode layout `(3):(d)`, `i ↦ i·d`, produces them.
  CuTe's stride check passes here (3 < 4). Its shape check fails: stride 3 stays inside mode 0 for
  only ceil_div(4, 3) = 2 indices (4/3 rounded up; offsets 0, 3), and B's size 3 is not a
  multiple of 2.

GUIDE
  Entries R1–R10: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M347

-- BEGIN SPEC
-- CuTe `Layout<Shape<s0, s1>, Stride<d0, d1>>` called at a linear index, `layout(x)`: colexicographic,
-- so `x` is the coordinate `(x % s0, x / s0)` and `layout(x) = (x % s0) * d0 + (x / s0) * d1`.
def L2 (s0 d0 d1 x : ℕ) : ℕ := (x % s0) * d0 + (x / s0) * d1
-- END SPEC

/- SKELETON · compose_strided
  1. Function equation → one index `x`:                                            funext x, R1
  2. Read the composition at `x`, `(f ∘ g) x` → `f (g x)`:                         R2
  3. Unfold both `L2`s. They have different arguments, so use `simp only`, not
     `rw`, which unfolds only the first one:                                        R3
  4. Cancel the common factor `r` in the `%`. `rw` finds the left side's
     `r * x % (r * q)`, the only term of shape `z * x % (z * y)` (the right
     side's `x % q` is not one):                                                    R4
  5. Cancel `r` in the left side's `/`, giving `hr` (`0 < r`) to the lemma:         R5
  6. The two sides now differ only in the order of the factors:                    R6
-/
-- BEGIN SPEC
-- `composition(A, B)` with `A = make_layout(make_shape(r*q, s1), make_stride(d0, d1))` and
-- `B = make_layout(n, r)`: CuTe returns `(q, s1):(r*d0, d1)` (for n = q*s1).
theorem compose_strided (q r d0 d1 : ℕ) (hr : 0 < r) :
    L2 (r * q) d0 d1 ∘ (fun i => r * i) = L2 q (r * d0) d1 :=
-- END SPEC
  by
    funext x
    rw [Function.comp_apply]
    simp only [L2]
    -- WHY: the `/` lemma needs `0 < r`; without `hr` the rewrite leaves it as a side goal.
    rw [Nat.mul_mod_mul_left, Nat.mul_div_mul_left _ _ hr]
    -- WHY: `x % q` and `x / q` are atoms for `ring`; only the factor order differs.
    ring

/- SKELETON · compose_not_single_mode
  1. Take the stride `d` and the hypothesis `hd` for i < 3:                        R7
  2. Instantiate `hd` at i = 1 and at i = 2 (`hd 0` says nothing: 0 = 0):          R8
  3. Read the compositions and unfold `L2` in both, in one call
     `simp only [Function.comp_apply, L2] at h1 h2`:                                R2, R9
  4. Now only numerals and `d` are left: h1 reads `3 * 1 % 4 * 1 + 3 * 1 / 4 * 10
     = 1 * d`, which says d = 3 once the numerals are evaluated, and h2 says
     2·d = 12:                                                                      R10
-/
-- BEGIN SPEC
-- `composition((4, 2):(1, 10), (3):(3))`: the stride check passes (3 < 4), but the shape check
-- fails (new_shape = min(ceil_div(4, 3), 3) = 2, and 3 % 2 != 0), so CuTe rejects it.
theorem compose_not_single_mode : ¬ ∃ d : ℕ, ∀ i < 3, (L2 4 1 10 ∘ fun i => 3 * i) i = i * d :=
-- END SPEC
  by
    rintro ⟨d, hd⟩
    have h1 := hd 1 (by norm_num)
    have h2 := hd 2 (by norm_num)
    -- WHY: `omega` treats a folded `L2 …` as an unknown; unfold it first, then only numerals remain.
    simp only [Function.comp_apply, L2] at h1 h2
    omega

end M347

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Part 1: go to one index and unfold everything. The left side then has `r * x % (r * q)` and
    `r * x / (r * q)`: cancel the common factor `r` in both. Part 2: if such a `d` existed, look at
    what i = 1 and i = 2 say about it.
H2. Part 1: after unfolding `∘` and `L2`, cancel `r` under `%` (R4) and under `/` (R5, which needs `hr`); only
    the order of the factors is then different (R6). Part 2: take `d` and its equation out of the `∃` (R7),
    use the equation at 1 and at 2 (R8), unfold (R9) and compare the numbers (R10).
H3. Part 1: `rw [Nat.mul_mod_mul_left, Nat.mul_div_mul_left _ _ hr]`. Part 2: `hd` asks for a proof that the
    index is in range, so its first use is `have h1 := hd 1 (by norm_num)`.
-/
