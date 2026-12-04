/- H202 | Triton linear layouts: GF(2) matrices on lane ids | 1-1.5 h | GPU kernels, Triton linear layouts, invertAndCompose, convert_layout, CuTe swizzle, GF(2), ZMod 2, Matrix, *ᵥ, Equiv, finFunctionFinEquiv, XOR, Nat.xor_div_two_pow, ZMod.val_injective, Function.Bijective, IsUnit, Matrix.det, nonsing_inv, ext_of_mulVec_single, decide, mathlib
GOAL
  GF(2) is `ZMod 2` = {0, 1}, where `+` is XOR (`1 + 1 = 0`). A hardware id (a lane id) is
  `h : Fin (2 ^ n)`, and `h.val` is the number behind it. `bits n : Fin (2 ^ n) ≃ (Fin n → ZMod 2)`
  (`≃` is a bijection, with inverse `(bits n).symm`) reads `h` as its bit vector: bit `i` is
  `h.val / 2^i % 2`. A layout is a matrix `L : Matrix (Fin n) (Fin n) (ZMod 2)`, and `apply L h` is
  the id whose bits are `L *ᵥ bits n h` (matrix times column vector: output bit `i` XORs the input
  bits `j` with `L i j = 1`). `^^^` is bitwise XOR on ℕ, `L.det` the determinant, `IsUnit x` "x has
  an inverse", and `L⁻¹` Mathlib's matrix inverse. Prove:
  (1) layouts are XOR-linear on ids: `apply L (h ^^^ h') = apply L h ^^^ apply L h'`;
  (2) `apply L` is a bijection of the 2^n ids iff `IsUnit L.det`;
  (3) layout conversion (Triton's `invertAndCompose`): if `IsUnit LB.det`, then
      `apply LB (apply C h) = apply LA h` for every id `h` iff `C = LB⁻¹ * LA`;
  (4) for the 32-lane swizzle `S` (CuTe `Swizzle<2,0,3>`: bits 0, 1 ^= bits 3, 4), the conversion
      from the identity layout to `S` is `S` itself.

GUIDE
  Entries R1–R35: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

open Matrix

namespace H202

-- BEGIN SPEC
-- Triton `LinearLayout`, input dimension `lane`: an id `h < 2^n` is read as its bits,
-- bit `i` = `(h >> i) & 1` = `h / 2^i % 2`; `(bits n).symm` reads a bit vector back as an id.
def bits (n : ℕ) : Fin (2 ^ n) ≃ (Fin n → ZMod 2) := finFunctionFinEquiv.symm

-- Triton `L.apply({{lane, h}})`: XOR together the bases (the columns of `L`) of the set bits of
-- `h`, i.e. the GF(2) product `L *ᵥ bits h`; row `i` lists the input bits XORed into output bit `i`.
def apply {n : ℕ} (L : Matrix (Fin n) (Fin n) (ZMod 2)) (h : Fin (2 ^ n)) : Fin (2 ^ n) :=
  (bits n).symm (L *ᵥ bits n h)
-- END SPEC

/- SKELETON · bits_val   (milestone 1; used in milestone 2)
  1. `bits n` is `finFunctionFinEquiv.symm` and `.val` on `ZMod 2` is the `Fin 2` value, both by
     definition, so the library lemma for base-`m` digits (`m = 2`) IS this statement:
     `exact` it at `h i`                                                                 R1, R2
-/
-- MILESTONE (optional: change or delete)
-- Bit `i` of `h`, as a number.
theorem bits_val {n : ℕ} (h : Fin (2 ^ n)) (i : Fin n) :
    (bits n h i).val = h.val / 2 ^ i.val % 2 := by
  -- WHY: `bits n h i : ZMod 2` is a `Fin 2`, and `ZMod.val` is `Fin.val` there, by definition.
  exact finFunctionFinEquiv_symm_apply_val h i

/- SKELETON · bits_xor   (milestone 2; uses milestone 1; used in milestone 3 and `apply_xor`)
  1. Two bit vectors are equal when they agree at every bit:                            funext i
  2. Two elements of `ZMod 2` are equal when their values are:                         R3
       ⊢ ((bits n) ⟨↑h ^^^ ↑h', ⋯⟩ i).val = (((bits n) h + (bits n) h') i).val
  3. Right side: vectors add entrywise, then the value of a sum:                       R4, R5
       ⊢ … = (((bits n) h i).val + ((bits n) h' i).val) % 2
  4. Milestone 1, three times. The first `rw` hits the left side (the first match, which
     fixes `h := ⟨↑h ^^^ ↑h', ⋯⟩`); the next two hit `h`, then `h'`:              R6, rw [bits_val]
       ⊢ ↑⟨↑h ^^^ ↑h', ⋯⟩ / 2 ^ ↑i % 2 = (↑h / 2 ^ ↑i % 2 + ↑h' / 2 ^ ↑i % 2) % 2
  5. Shift the XOR right by `i` bits, take its last bit, then split the left `% 2`
     over the sum; the rewrite closes the goal (`↑⟨x, ⋯⟩` is just `x`, and
     `rw [Nat.xor_div_two_pow]` matches through it, dropping the wrapper):            R7 → R8 → R9
-/
-- MILESTONE (optional: change or delete)
-- Bitwise XOR of two ids is the GF(2) sum of their bit vectors.
theorem bits_xor {n : ℕ} (h h' : Fin (2 ^ n)) :
    bits n ⟨h.val ^^^ h'.val, Nat.xor_lt_two_pow h.isLt h'.isLt⟩ = bits n h + bits n h' := by
  funext i
  apply ZMod.val_injective
  rw [Pi.add_apply, ZMod.val_add, bits_val, bits_val, bits_val]
  rw [Nat.xor_div_two_pow, Nat.xor_mod_two_eq, Nat.add_mod]

/- SKELETON · bits_symm_add   (milestone 3; uses milestone 2; used in `apply_xor`)
  1. Write `u` and `v` as the bits of two ids `a` and `b` (`bits n` is onto):           R10
       ⊢ ↑((bits n).symm ((bits n) a + (bits n) b)) =
           ↑((bits n).symm ((bits n) a)) ^^^ ↑((bits n).symm ((bits n) b))
  2. Milestone 2, right to left: the sum of bit vectors becomes the bits of `a ^^^ b`   rw [← bits_xor]
  3. Cancel `(bits n).symm ((bits n) x)`, once per instance (three `rw`s, R6); the
     last rewrite closes the goal:                                                      R11, R6
-/
-- MILESTONE (optional: change or delete)
-- Reading a GF(2) sum back as an id gives the XOR of the two ids.
theorem bits_symm_add {n : ℕ} (u v : Fin n → ZMod 2) :
    ((bits n).symm (u + v)).val = ((bits n).symm u).val ^^^ ((bits n).symm v).val := by
  obtain ⟨a, rfl⟩ := (bits n).surjective u
  obtain ⟨b, rfl⟩ := (bits n).surjective v
  rw [← bits_xor, Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/- SKELETON · apply_xor   (prove milestones 2 and 3 first)
  In this theorem and the three spec theorems below, `:=` ends the spec and the hole is the
  `sorry` on the line after `-- END SPEC`: replace it with `by` and indented tactics (the
  milestones already start with `:= by`).
  1. Unfold `apply` three times. The first `rw [apply]` hits the left side (the first
     match); the next two hit `apply L h`, then `apply L h'`:                         R6
       ⊢ ↑((bits n).symm (L *ᵥ (bits n) ⟨↑h ^^^ ↑h', ⋯⟩)) =
           ↑((bits n).symm (L *ᵥ (bits n) h)) ^^^ ↑((bits n).symm (L *ᵥ (bits n) h'))
  2. Milestone 2 on the left, then `L *ᵥ` of a sum:                     rw [bits_xor], R12
       ⊢ ↑((bits n).symm (L *ᵥ (bits n) h + L *ᵥ (bits n) h')) = …
  3. Milestone 3; the rewrite closes the goal                                rw [bits_symm_add]
-/
-- BEGIN SPEC
-- The linearity rule of `LinearLayout.h`: `L(t1 ⊕ t2) = L(t1) ⊕ L(t2)`, with ⊕ = `^^^` on ids.
theorem apply_xor {n : ℕ} (L : Matrix (Fin n) (Fin n) (ZMod 2)) (h h' : Fin (2 ^ n)) :
    (apply L ⟨h.val ^^^ h'.val, Nat.xor_lt_two_pow h.isLt h'.isLt⟩).val =
      (apply L h).val ^^^ (apply L h').val :=
-- END SPEC
  by
    rw [apply, apply, apply, bits_xor, Matrix.mulVec_add, bits_symm_add]

/- SKELETON · mulVec_bijective_iff   (milestone 4; used in `apply_bijective_iff`)
  1. On a finite type, bijective = injective (right to left):                         R13
       ⊢ Function.Injective L.mulVec ↔ IsUnit L.det
  2. Over a field, `L.mulVec` is injective iff `L` is a unit:                          R14
       ⊢ IsUnit L ↔ IsUnit L.det
  3. A matrix is a unit iff its determinant is; the rewrite closes the goal           R15
-/
-- MILESTONE (optional: change or delete)
theorem mulVec_bijective_iff {n : ℕ} (L : Matrix (Fin n) (Fin n) (ZMod 2)) :
    Function.Bijective L.mulVec ↔ IsUnit L.det := by
  rw [← Finite.injective_iff_bijective, Matrix.mulVec_injective_iff_isUnit,
    Matrix.isUnit_iff_isUnit_det]

/- SKELETON · apply_bijective_iff   (prove milestone 4 first)
  1. `apply L` is, by definition, a composition of three functions:                    R16
       e : apply L = ⇑(bits n).symm ∘ L.mulVec ∘ ⇑(bits n)
  2. `rw [e]`, then drop the outer equivalence `(bits n).symm`, then the inner `bits n`
     (the order matters: `∘` groups to the right):                                    R17 → R18
       ⊢ Function.Bijective L.mulVec ↔ IsUnit L.det
  3. Milestone 4; the rewrite closes the goal                           rw [mulVec_bijective_iff]
-/
-- BEGIN SPEC
-- A layout permutes the 2^n ids exactly when its matrix is invertible over GF(2).
theorem apply_bijective_iff {n : ℕ} (L : Matrix (Fin n) (Fin n) (ZMod 2)) :
    Function.Bijective (apply L) ↔ IsUnit L.det :=
-- END SPEC
  by
    have e : apply L = (bits n).symm ∘ L.mulVec ∘ bits n := rfl
    -- WHY: `comp_bijective` drops the OUTER equivalence first; `∘` groups to the right.
    rw [e, Equiv.comp_bijective, Equiv.bijective_comp, mulVec_bijective_iff]

/- SKELETON · apply_mul   (milestone 5; used in `convert_layout`)
  1. Two functions are equal when they agree at every id:                               funext h
       ⊢ apply (L₂ * L₁) h = (apply L₂ ∘ apply L₁) h
  2. `simp` with `apply` unfolds both sides, opens the `∘`, cancels
     `(bits n) ((bits n).symm _)` and merges `L₂ *ᵥ L₁ *ᵥ _` (automatic)              R19, R20
-/
-- MILESTONE (optional: change or delete)
-- Triton `L₁.compose(L₂)`: running `L₁`, then `L₂`, is the layout `L₂ * L₁`.
theorem apply_mul {n : ℕ} (L₂ L₁ : Matrix (Fin n) (Fin n) (ZMod 2)) :
    apply (L₂ * L₁) = apply L₂ ∘ apply L₁ := by
  funext h
  simp [apply]

/- SKELETON · convert_layout   (prove milestone 5 first; it is used in both directions)
  1. Split the `↔`:                                                                     R21
  2. (→) `intro hc`. First the fact
       hm : LB * C = LA
     proved by: compare the columns, `intro i`                                         R22
       ⊢ (LB * C) *ᵥ Pi.single i 1 = LA *ᵥ Pi.single i 1
     `have hi := hc ((bits n).symm (Pi.single i 1))`; fold `apply LB (apply C _)` into
     `(apply LB ∘ apply C) _`, then milestone 5 right to left:          R23, rw [← apply_mul] at hi
       hi : apply (LB * C) ((bits n).symm (Pi.single i 1)) = apply LA ((bits n).symm (Pi.single i 1))
     unfold the two `apply`s (one `rw` each, R6), then ONE `Equiv.apply_symm_apply`
     cancels both copies (they are the same instance):                                   R6, R20
       hi : (bits n).symm ((LB * C) *ᵥ Pi.single i 1) = (bits n).symm (LA *ᵥ Pi.single i 1)
     `(bits n).symm` is injective:                                                      R24
  3. (→) then `rw [← hm]` turns `LA` into `LB * C`; regroup, cancel `LB⁻¹ * LB`, drop the
     `1`; the rewrite closes the goal:                                        R25 → R26 → R28
       ⊢ C = LB⁻¹ * (LB * C)   ⊢ C = LB⁻¹ * LB * C   ⊢ C = 1 * C
  4. (←) Substitute `C` and take the id:                                                R29
       ⊢ apply LB (apply (LB⁻¹ * LA) h) = apply LA h
     fold the composition and use milestone 5 right to left as in step 2, regroup:  R23, R25
       ⊢ apply (LB * LB⁻¹ * LA) h = apply LA h
     cancel `LB * LB⁻¹`, drop the `1`; the rewrite closes the goal                    R27, R28
-/
-- BEGIN SPEC
-- Triton `C = A.invertAndCompose(B)` (used by `convert_layout`): `A(x) = B(C(x))` for every x.
-- With B invertible, the conversion exists, is unique, and is `C = B⁻¹ * A`.
theorem convert_layout {n : ℕ} (LA LB C : Matrix (Fin n) (Fin n) (ZMod 2)) (hB : IsUnit LB.det) :
    (∀ h, apply LB (apply C h) = apply LA h) ↔ C = LB⁻¹ * LA :=
-- END SPEC
  by
    constructor
    · intro hc
      have hm : LB * C = LA := by
        apply Matrix.ext_of_mulVec_single
        intro i
        have hi := hc ((bits n).symm (Pi.single i 1))
        -- WHY: `← Function.comp_apply` alone matches almost any application; pin `f`.
        rw [← Function.comp_apply (f := apply LB), ← apply_mul] at hi
        rw [apply, apply, Equiv.apply_symm_apply] at hi
        exact (bits n).symm.injective hi
      rw [← hm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hB, Matrix.one_mul]
    · rintro rfl h
      rw [← Function.comp_apply (f := apply LB), ← apply_mul, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ hB, Matrix.one_mul]

-- BEGIN SPEC
-- CuTe `Swizzle<2,0,3>` on a 5-bit lane id: `l ^ ((l & 0b11000) >> 3)`, i.e. bit 0 ^= bit 3 and
-- bit 1 ^= bit 4. Row `i` marks the input bits XORed into output bit `i`.
def S : Matrix (Fin 5) (Fin 5) (ZMod 2) :=
  !![1, 0, 0, 1, 0;
     0, 1, 0, 0, 1;
     0, 0, 1, 0, 0;
     0, 0, 0, 1, 0;
     0, 0, 0, 0, 1]
-- END SPEC

/- SKELETON · swizzle_convert   (uses `convert_layout`)
  1. Two facts first:
       hS : S * S = 1                                  (concrete matrices)              R30
       h1 : ∀ h : Fin (2 ^ 5), apply (1 : Matrix (Fin 5) (Fin 5) (ZMod 2)) h = h
                                            (`intro h`, then `simp` with `apply`)        R32
  2. `convert_layout` at LA = 1, LB = S. Its arguments are `LA LB C hB`, in that order, so
     `have hc := convert_layout 1 S C (…)`, where `(…) : IsUnit S.det` is built from `hS`
     (a bare `_` fails: "don't know how to synthesize placeholder"):                    R31
       hc : (∀ (h : Fin (2 ^ 5)), apply S (apply C h) = apply 1 h) ↔ C = S⁻¹ * 1
  3. Replace `apply 1 h` by `h` inside `hc`, under the `∀`:                             R33
  4. `rw [hc]`: the goal's left side is now exactly `hc`'s left side:                  R34
       ⊢ C = S⁻¹ * 1 ↔ C = S
  5. `S⁻¹` is `S` (from `hS`), then drop the `* 1`; the rewrite closes the goal        R35, R28
-/
-- BEGIN SPEC
-- Converting from the identity layout to `S` (`(1).invertAndCompose(S)`) is `S` itself.
theorem swizzle_convert (C : Matrix (Fin 5) (Fin 5) (ZMod 2)) :
    (∀ h, apply S (apply C h) = h) ↔ C = S :=
-- END SPEC
  by
    have hS : S * S = 1 := by decide
    have h1 : ∀ h : Fin (2 ^ 5), apply (1 : Matrix (Fin 5) (Fin 5) (ZMod 2)) h = h := by
      intro h
      simp [apply]
    have hc := convert_layout 1 S C (Matrix.isUnit_det_of_left_inverse hS)
    -- WHY: `rw` cannot reach `apply 1 h` under the `∀ h`; `simp only` can.
    simp only [h1] at hc
    rw [hc, Matrix.inv_eq_left_inv hS, Matrix.mul_one]

end H202

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Everything goes through bit vectors: `apply L` is `(bits n).symm ∘ L.mulVec ∘ bits n`, and
    `bits n` is an equivalence. XOR of ids is `+` of bit vectors (milestones 1–3, one bit at a
    time: R3, R7–R9), bijectivity passes through the equivalences (R17, R18), and composition is
    the matrix product (milestone 5), so a conversion is a matrix equation (R22).
H2. bits_xor: `funext i; apply ZMod.val_injective`, R4, R5, `bits_val` three times, then R7–R9.
    bits_symm_add: `obtain ⟨a, rfl⟩ := (bits n).surjective u` (and `v`), `rw [← bits_xor]`, R11.
    apply_xor: `rw [apply, apply, apply, bits_xor, Matrix.mulVec_add, bits_symm_add]`.
    mulVec_bijective_iff: R13–R15. apply_bijective_iff: R16, then R17, R18, milestone 4.
    apply_mul: `funext h; simp [apply]`. convert_layout: `constructor`; (→) prove
    `LB * C = LA` column by column (R22) from `hc ((bits n).symm (Pi.single i 1))`.
    swizzle_convert: `convert_layout 1 S C (…)`, with `(…) : IsUnit S.det` from `S * S = 1`
    (by `decide`).
H3. bits_val: `exact finFunctionFinEquiv_symm_apply_val h i`.
    bits_xor: `funext i; apply ZMod.val_injective; rw [Pi.add_apply, ZMod.val_add, bits_val,
    bits_val, bits_val, Nat.xor_div_two_pow, Nat.xor_mod_two_eq, Nat.add_mod]`.
    bits_symm_add: after the two `obtain`s,
    `rw [← bits_xor, Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]`.
    mulVec_bijective_iff: `rw [← Finite.injective_iff_bijective, Matrix.mulVec_injective_iff_isUnit,
    Matrix.isUnit_iff_isUnit_det]`.
    apply_bijective_iff: `have e : apply L = (bits n).symm ∘ L.mulVec ∘ bits n := rfl`,
    `rw [e, Equiv.comp_bijective, Equiv.bijective_comp, mulVec_bijective_iff]`.
    convert_layout (→): `have hm : LB * C = LA := by apply Matrix.ext_of_mulVec_single; intro i;
    have hi := hc ((bits n).symm (Pi.single i 1)); rw [← Function.comp_apply (f := apply LB),
    ← apply_mul, apply, apply, Equiv.apply_symm_apply] at hi; exact (bits n).symm.injective hi`,
    then `rw [← hm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hB, Matrix.one_mul]`.
    (←): `rintro rfl h; rw [← Function.comp_apply (f := apply LB), ← apply_mul, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hB, Matrix.one_mul]`.
    swizzle_convert: `have hS : S * S = 1 := by decide`, `h1` by `intro h; simp [apply]`,
    `have hc := convert_layout 1 S C (Matrix.isUnit_det_of_left_inverse hS)`,
    `simp only [h1] at hc`, `rw [hc, Matrix.inv_eq_left_inv hS, Matrix.mul_one]`.
-/
