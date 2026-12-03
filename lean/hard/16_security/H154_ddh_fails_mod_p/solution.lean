/- H154 | DDH fails mod p | 1-1.25 h | ZMod, IsSquare, Euler's criterion, orderOf, pow_mul, Even, Nat divisibility, obtain, omega, rw at, Fact.out, decisional Diffie-Hellman, mathlib
GOAL
  `ZMod p` is the integers mod a prime `p ≠ 2`; `g : ZMod p` generates all nonzero elements:
  `orderOf g = p - 1` (the least `n > 0` with `g ^ n = 1`). `IsSquare x` says `x = r * r` for some
  `r`. With E150's `pub g x = g ^ x` and `shared mine theirs = theirs ^ mine`, prove `sq_iff_even`
  (`g ^ n` is a square iff `n` is even), then that the test `D A B C := (IsSquare C ↔ IsSquare A ∨
  IsSquare B)` accepts every real Diffie-Hellman triple `(g^a, g^b, shared key)` (`D_accepts_dh`) and
  rejects `(g^a, g^b, g^(a*b+1))` (`D_rejects`). So the DDH assumption ("`g^(ab)` looks like a random
  `g^c`") is false in the whole group `(ZMod p)ˣ` of nonzero residues: deployed DH works in a
  prime-order subgroup instead.

GUIDE
  Entries R1–R20: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace H154

-- BEGIN SPEC
/-- What a party with secret `x` sends. -/
def pub {p : ℕ} (g : ZMod p) (x : ℕ) : ZMod p := g ^ x

/-- The key a party computes from its secret and the value it received. -/
def shared {p : ℕ} (mine : ℕ) (theirs : ZMod p) : ZMod p := theirs ^ mine

/-- The distinguisher: given two public values `A`, `B` and a candidate key `C`, accept when `C`
is a square exactly when `A` or `B` is. -/
def D {p : ℕ} (A B C : ZMod p) : Prop := IsSquare C ↔ IsSquare A ∨ IsSquare B
-- END SPEC

/- SKELETON · g_ne_zero   (first; used in `euler_step`)
  1. A `≠` goal is an implication into `False`: introduce `h0 : g = 0`:                       R4
  2. The order's defining equation, as a hypothesis `h1`:                                     R5
  3. In `h1`, rewrite the order with `hg`, then `g` with `h0`, then the power of `0`
     (one `rw … at h1`); `zero_pow` leaves a side goal `p - 1 ≠ 0` after the main one:  R6, R7
  4. Main goal: `h1` now says `0 = 1`:                                                        R8
  5. Side goal: get `2 ≤ p` from the prime fact, then finish:                             R1, R3
-/
-- MILESTONE (optional: change or delete)
theorem g_ne_zero {p : ℕ} [Fact p.Prime] (g : ZMod p) (hg : orderOf g = p - 1) : g ≠ 0 := by
  intro h0
  have h1 := pow_orderOf_eq_one g
  rw [hg, h0, zero_pow] at h1
  · exact zero_ne_one h1
  · have h2 := (Fact.out : p.Prime).two_le
    omega

/- SKELETON · euler_step   (second; used in `sq_iff_even`)
  One `rw` with four rules, in this order:
  1. Euler's criterion turns `IsSquare (g ^ n)` into a power equal to `1`. It needs
     `g ^ n ≠ 0`: build it from `g_ne_zero` and pass it as the argument:                  R9, R10
  2. Merge the power of a power into one exponent (right to left):                           R11
  3. "a power is `1`" → "the order divides the exponent" (right to left):                   R12
  4. The order is `p - 1`:                                                                rw [hg]
-/
-- MILESTONE (optional: change or delete)
theorem euler_step {p : ℕ} [Fact p.Prime] (g : ZMod p) (hg : orderOf g = p - 1) (n : ℕ) :
    IsSquare (g ^ n) ↔ (p - 1) ∣ n * (p / 2) := by
  rw [ZMod.euler_criterion p (pow_ne_zero n (g_ne_zero g hg)), ← pow_mul,
    ← orderOf_dvd_iff_pow_eq_one, hg]

/- SKELETON · parity   (third; used in `sq_iff_even`)
  1. Cancel the common factor `k` on the RIGHT of both sides of `∣` (needs `0 < k`):        R13
  2. `Even n` is `2 ∣ n`:                                                                    R14
-/
-- MILESTONE (optional: change or delete)
theorem parity (k n : ℕ) (hk : 0 < k) : 2 * k ∣ n * k ↔ Even n := by
  rw [Nat.mul_dvd_mul_iff_right hk, even_iff_two_dvd]

/- SKELETON · sq_iff_even   (the heart; milestones `euler_step`, `parity` first)
  1. `p` is odd: take it apart into `k` and `hk : p = 2 * k + 1`:                             R2
  2. Two numeric facts, each `by omega` from `hk` alone:  p / 2 = k  and  p - 1 = 2 * k       R3
  3. `parity` will need `0 < k`, and `hk` allows `k = 0`: get `2 ≤ p` from the prime fact:    R1
  4. Unfold `pub`; rewrite with `euler_step`, then the two facts, then `parity`
     (its side condition `0 < k` by omega):                                   R18, rw [h], R3
-/
-- BEGIN SPEC
theorem sq_iff_even {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (g : ZMod p) (hg : orderOf g = p - 1)
    (n : ℕ) : IsSquare (pub g n) ↔ Even n :=
-- END SPEC
  by
    obtain ⟨k, hk⟩ := (Fact.out : p.Prime).odd_of_ne_two hp
    have hdiv : p / 2 = k := by omega
    have hsub : p - 1 = 2 * k := by omega
    have h2 := (Fact.out : p.Prime).two_le
    unfold pub
    rw [euler_step g hg, hdiv, hsub, parity k n (by omega)]

/- SKELETON · dh_square   (fourth; used in `D_accepts_dh`)
  1. Rewrite each of the three `IsSquare (pub g _)` with `sq_iff_even` (fed `hp g hg`):
     one `rw` rewrites one exponent only, so write it three times:                           R19
  2. `Even (a * b)` → `Even a ∨ Even b`; `rw` then closes the goal:                          R15
-/
-- MILESTONE (optional: change or delete)
theorem dh_square {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (g : ZMod p) (hg : orderOf g = p - 1)
    (a b : ℕ) : IsSquare (pub g (a * b)) ↔ IsSquare (pub g a) ∨ IsSquare (pub g b) := by
  -- WHY: each `rw [sq_iff_even hp g hg]` fixes the exponent at its first match, so one per side.
  rw [sq_iff_even hp g hg, sq_iff_even hp g hg, sq_iff_even hp g hg, Nat.even_mul]

/- SKELETON · D_accepts_dh   (milestone `dh_square` first)
  1. The shared key is `pub g (a * b)`: prove it as a `have`. Unfold `shared` and `pub`, merge
     the exponents, swap the product's factors (E150):                              have, R18, R11, R20
  2. Rewrite the goal with it. `exact` sees through the definition `D` (`rw` does not),
     so `dh_square`, fed its arguments, now closes the goal:                        rw [h], exact
-/
-- BEGIN SPEC
theorem D_accepts_dh {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (g : ZMod p) (hg : orderOf g = p - 1)
    (a b : ℕ) : D (pub g a) (pub g b) (shared a (pub g b)) :=
-- END SPEC
  by
    have hkey : shared a (pub g b) = pub g (a * b) := by
      unfold shared pub
      rw [← pow_mul, mul_comm]
    rw [hkey]
    exact dh_square hp g hg a b

/- SKELETON · D_rejects
  1. Unfold `D`:                                                                             R18
  2. Rewrite the three `IsSquare (pub g _)` with `sq_iff_even`, one `rw` each:                R19
  3. `Even (a * b + 1)` → `¬Even (a * b)`, then `Even (a * b)` → `Even a ∨ Even b`:     R16, R15
  4. The goal is now `¬(¬P ↔ P)`:                                                            R17
-/
-- BEGIN SPEC
theorem D_rejects {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (g : ZMod p) (hg : orderOf g = p - 1)
    (a b : ℕ) : ¬ D (pub g a) (pub g b) (pub g (a * b + 1)) :=
-- END SPEC
  by
    unfold D
    rw [sq_iff_even hp g hg, sq_iff_even hp g hg, sq_iff_even hp g hg, Nat.even_add_one,
      Nat.even_mul]
    exact not_iff_self

end H154

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Prove the milestones in order. The chain is: `g ^ n` is a square ⇔ (Euler) `(g ^ n) ^ (p / 2) = 1`
    ⇔ `g ^ (n * (p / 2)) = 1` ⇔ (order) `p - 1 ∣ n * (p / 2)` ⇔ (write `p = 2k + 1`) `2k ∣ n * k`
    ⇔ `2 ∣ n`. Euler's criterion needs a nonzero element, which is why `g_ne_zero` comes first:
    `g ^ (p - 1) = 1` would read `0 = 1` for `g = 0`.
H2. `euler_step`: `rw [ZMod.euler_criterion p (pow_ne_zero n (g_ne_zero g hg)), ← pow_mul,
    ← orderOf_dvd_iff_pow_eq_one, hg]`. `sq_iff_even`: `obtain ⟨k, hk⟩ := (Fact.out : p.Prime).odd_of_ne_two hp`,
    then `have : p / 2 = k := by omega` and `have : p - 1 = 2 * k := by omega` (`hk` suffices);
    `parity`'s side condition `0 < k` also needs `have := (Fact.out : p.Prime).two_le` in context.
H3. `g_ne_zero`: `intro h0; have h1 := pow_orderOf_eq_one g; rw [hg, h0, zero_pow] at h1`, then
    `exact zero_ne_one h1` and, for the side goal, `have := (Fact.out : p.Prime).two_le; omega`.
    `D_rejects`: `unfold D; rw [sq_iff_even hp g hg, sq_iff_even hp g hg, sq_iff_even hp g hg,
    Nat.even_add_one, Nat.even_mul]; exact not_iff_self`.
-/
