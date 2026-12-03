/- H155 | Schnorr special soundness | 45-75 min | CommGroup, ZMod, ZMod.val, pow_mod_card, pow_add, pow_mul, rw at, mul_right_cancel, field inverse, orderOf, Nat.ModEq, Schnorr identification, special soundness, mathlib
GOAL
  Schnorr identification in a group `G` of prime order `q` (exponents in `ZMod q`, read through `.val`):
  `completeness` (the honest answer verifies), `extract` (two accepted answers to one commitment `R` under
  challenges `c₁ ≠ c₂` give the key `X = g ^ (extractor …).val`) and `extract_secret` (`g ≠ 1`: the secret).

GUIDE
  Entries R1–R21: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace H155

-- BEGIN SPEC
def verifies {G : Type} [CommGroup G] {q : ℕ} (g X R : G) (c s : ZMod q) : Prop :=
  g ^ s.val = R * X ^ c.val

def respond {q : ℕ} (x r c : ZMod q) : ZMod q := r + c * x

def extractor {q : ℕ} (c₁ s₁ c₂ s₂ : ZMod q) : ZMod q := (s₁ - s₂) * (c₁ - c₂)⁻¹
-- END SPEC

/- SKELETON · pow_mod_q  (MILESTONE: prove it FIRST; used by pow_val_add and pow_val_mul)
  1. Turn `q` back into `Fintype.card G` with `rw [← hq]`. A `rw` is safe
     HERE because `q` occurs in no type in this goal (Traps)                 rw [← hq]
  2. Drop the `% Fintype.card G`; `rw` then closes the goal                  R1
-/
-- MILESTONE (optional: change or delete)
theorem pow_mod_q {G : Type} [CommGroup G] [Fintype G] {q : ℕ}
    (hq : Fintype.card G = q) (y : G) (n : ℕ) : y ^ (n % q) = y ^ n := by
  rw [← hq, pow_mod_card]

/- SKELETON · pow_val_add  (MILESTONE: used by completeness and difference)
  1. The `.val` of a sum is the sum of the `.val`s, mod `q`                  R2
  2. Drop the `% q` with the milestone above (give it `hq`)                 pow_mod_q
  3. Split the power of a sum into a product of powers                       R4
-/
-- MILESTONE (optional: change or delete)
theorem pow_val_add {G : Type} [CommGroup G] [Fintype G] {q : ℕ} [Fact q.Prime]
    (hq : Fintype.card G = q) (y : G) (a b : ZMod q) :
    y ^ (a + b).val = y ^ a.val * y ^ b.val := by
  rw [ZMod.val_add, pow_mod_q hq, pow_add]

/- SKELETON · pow_val_mul  (MILESTONE: used by completeness and extract)
  The same three steps as pow_val_add, with the product lemmas               R3, pow_mod_q, R5
-/
-- MILESTONE (optional: change or delete)
theorem pow_val_mul {G : Type} [CommGroup G] [Fintype G] {q : ℕ} [Fact q.Prime]
    (hq : Fintype.card G = q) (y : G) (a b : ZMod q) :
    y ^ (a * b).val = (y ^ a.val) ^ b.val := by
  rw [ZMod.val_mul, pow_mod_q hq, pow_mul]

/- SKELETON · completeness  (uses pow_val_add and pow_val_mul)
  1. Open `verifies` and `respond`                                            R6
  2. Split the exponent `r + c * x` with pow_val_add                          pow_val_add
  3. The key's power must come out as `(g ^ x.val) ^ c.val`, so pow_val_mul
     needs the product as `x * c`. Swap it, naming BOTH factors: a bare
     `mul_comm` swaps the first product it meets, the group product        R7
  4. pow_val_mul; `rw` then closes the goal                                  pow_val_mul
-/
-- BEGIN SPEC
theorem completeness {G : Type} [CommGroup G] [Fintype G] {q : ℕ} [Fact q.Prime]
    (hq : Fintype.card G = q) (g : G) (x r c : ZMod q) :
    verifies g (g ^ x.val) (g ^ r.val) c (respond x r c) :=
-- END SPEC
  by
    unfold verifies respond
    -- WHY: pow_val_mul turns `x * c` into `(g ^ x.val) ^ c.val`; `c * x` would give `(g ^ c.val) ^ x.val`
    rw [pow_val_add hq, mul_comm c x, pow_val_mul hq]

/- SKELETON · difference  (MILESTONE: prove it before extract)
  Idea: divide the two verification equations; `R` cancels.
  1. Open `verifies` in both hypotheses                                       R8
  2. In h₁ only: write `s₁` as `s₁ - s₂ + s₂` and `c₁` as `c₁ - c₂ + c₂`     R9
  3. In h₁: split both powers with pow_val_add, then replace `g ^ s₂.val`
     by h₂. h₁ now has the shape  A * (R * Y) = R * (B * Y)                  pow_val_add, R10
  4. Cancel the common right factor of that shape                            R11
  5. Use h₁, then reorder the factors                                         rw [h₁], R12
-/
-- MILESTONE (optional: change or delete)
theorem difference {G : Type} [CommGroup G] [Fintype G] {q : ℕ} [Fact q.Prime]
    (hq : Fintype.card G = q) (g X R : G) (c₁ s₁ c₂ s₂ : ZMod q)
    (h₁ : verifies g X R c₁ s₁) (h₂ : verifies g X R c₂ s₂) :
    g ^ (s₁ - s₂).val = X ^ (c₁ - c₂).val := by
  unfold verifies at h₁ h₂
  rw [← sub_add_cancel s₁ s₂, ← sub_add_cancel c₁ c₂, pow_val_add hq, pow_val_add hq, h₂] at h₁
  apply mul_right_cancel (b := R * X ^ c₂.val)
  rw [h₁, mul_left_comm]

/- SKELETON · extract  (uses difference and pow_val_mul)
  1. Prove first  hd : (c₁ - c₂) * (c₁ - c₂)⁻¹ = 1   from hc                 R14 → R13
  2. Open `extractor`                                                         R6
  3. Split the right side's exponent with pow_val_mul                         pow_val_mul
  4. Replace `g ^ (s₁ - s₂).val` with difference (give it all its arguments)  difference
  5. Merge the two powers of `X` back with pow_val_mul, right to left         rw [← pow_val_mul hq]
  6. rw [hd], then the exponent `1`; `rw` then closes the goal               rw [hd], R15, R16
-/
-- BEGIN SPEC
theorem extract {G : Type} [CommGroup G] [Fintype G] {q : ℕ} [Fact q.Prime]
    (hq : Fintype.card G = q) (g X R : G) (c₁ s₁ c₂ s₂ : ZMod q)
    (h₁ : verifies g X R c₁ s₁) (h₂ : verifies g X R c₂ s₂) (hc : c₁ ≠ c₂) :
    X = g ^ (extractor c₁ s₁ c₂ s₂).val :=
-- END SPEC
  by
    have hd : (c₁ - c₂) * (c₁ - c₂)⁻¹ = 1 := mul_inv_cancel₀ (sub_ne_zero.mpr hc)
    unfold extractor
    rw [pow_val_mul hq, difference hq g X R c₁ s₁ c₂ s₂ h₁ h₂, ← pow_val_mul hq, hd, ZMod.val_one,
      pow_one]

/- SKELETON · pow_val_inj  (MILESTONE: used by extract_secret)
  Idea: in a group of prime order `q`, a `g ≠ 1` has order exactly `q`, so equal
  powers of `g` have exponents that agree mod `q`; two `.val`s that do are equal.
  1. Prove first  hgq : g ^ q = 1  (turn `q` back into `Fintype.card G`)      rw [← hq], R17
  2. Prove  ho : orderOf g = q  from hgq and hg                               R18
  3. In h: equal powers → congruent exponents, then put `q` in via ho         R19, rw [ho] at h
  4. Write `a` and `b` as casts of their `.val`s                              R20
  5. Equal casts from congruent numbers, using h                              R21
-/
-- MILESTONE (optional: change or delete)
theorem pow_val_inj {G : Type} [CommGroup G] [Fintype G] {q : ℕ} [Fact q.Prime]
    (hq : Fintype.card G = q) (g : G) (hg : g ≠ 1) (a b : ZMod q)
    (h : g ^ a.val = g ^ b.val) : a = b := by
  have hgq : g ^ q = 1 := by rw [← hq, pow_card_eq_one]
  have ho : orderOf g = q := orderOf_eq_prime hgq hg
  rw [pow_eq_pow_iff_modEq, ho] at h
  rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr h

/- SKELETON · extract_secret  (uses pow_val_inj and extract)
  1. Reduce `extractor … = x` to an equation of powers of `g`: apply the
     milestone the way R11 applies a lemma (give it hq, g, hg)                pow_val_inj
  2. extract, with the key `g ^ x.val`, says  g ^ x.val = g ^ (extractor …).val.
     Rewrite with it (either direction works); `rw` then closes the goal      rw [← extract …]
-/
-- BEGIN SPEC
theorem extract_secret {G : Type} [CommGroup G] [Fintype G] {q : ℕ} [Fact q.Prime]
    (hq : Fintype.card G = q) (g R : G) (hg : g ≠ 1) (x c₁ s₁ c₂ s₂ : ZMod q)
    (h₁ : verifies g (g ^ x.val) R c₁ s₁) (h₂ : verifies g (g ^ x.val) R c₂ s₂) (hc : c₁ ≠ c₂) :
    extractor c₁ s₁ c₂ s₂ = x :=
-- END SPEC
  by
    apply pow_val_inj hq g hg
    rw [← extract hq g (g ^ x.val) R c₁ s₁ c₂ s₂ h₁ h₂ hc]

end H155

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Everything is exponent arithmetic. Since `y ^ Fintype.card G = 1`, a power only depends on its
    exponent mod `q` (R1), and `.val` of a sum or product is the sum or product of `.val`s mod `q`
    (R2, R3). Special soundness: divide the two verification equations so `R` cancels,
    `g ^ (s₁ - s₂) = X ^ (c₁ - c₂)`, then raise both sides to `(c₁ - c₂)⁻¹`. For the secret itself,
    exponentiation must be injective on `[0, q)`: that holds when `g` has order `q` (R18, R19).
H2. `rw [← hq]` works in `pow_mod_q` but fails with "motive is not type correct" once `a b : ZMod q`
    appear in the goal: go through `pow_mod_q hq`, or start the milestone with `subst hq`. In
    `difference`, h₁ becomes `g ^ (s₁ - s₂).val * (R * X ^ c₂.val) = R * (X ^ (c₁ - c₂).val * X ^ c₂.val)`.
    `extract` needs `c₁ - c₂ ≠ 0` (R14) for `mul_inv_cancel₀` (R13). In `pow_val_inj`, R18 wants
    `g ^ q = 1` with `q` itself, not `Fintype.card G`.
H3. `difference`: `rw [← sub_add_cancel s₁ s₂, ← sub_add_cancel c₁ c₂, pow_val_add hq, pow_val_add hq, h₂]
    at h₁`, then `apply mul_right_cancel (b := R * X ^ c₂.val)`. `extract`: after `unfold extractor`,
    the exponent goes `(s₁ - s₂) * d⁻¹ ↦ (X ^ d.val) ^ d⁻¹.val ↦ X ^ (d * d⁻¹).val ↦ X ^ (1 : ZMod q).val`
    with `d = c₁ - c₂`. `pow_val_inj`: `have ho : orderOf g = q := orderOf_eq_prime hgq hg`, then
    `rw [pow_eq_pow_iff_modEq, ho] at h`. `extract_secret`: `apply pow_val_inj hq g hg`.
-/
