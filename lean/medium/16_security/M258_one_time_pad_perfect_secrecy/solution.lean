/- M258 | One-time pad perfect secrecy | 15-20 min | PMF, PMF.map, uniformOfFintype, PMF.ext, tsum_eq_single, AddGroup, Fintype.card, one-time pad, perfect secrecy, mathlib
GOAL
  A one-time pad over a finite group `G` (`+` need not commute) encrypts `m` under key `k` as `m + k`.
  For a uniform key the ciphertext is uniform whatever `m` is (`otp_uniform`), so two messages give the
  same distribution (perfect secrecy, `otp_perfect`), and each n-bit ciphertext has probability `2⁻ⁿ`.

GUIDE
  Entries R1–R13: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M258

-- BEGIN SPEC
def enc {G : Type} [AddGroup G] (k m : G) : G := m + k
-- END SPEC

/- SKELETON · otp_uniform
  1. Two distributions are equal when they agree at every ciphertext `c`:      R1
  2. Write the left side as a sum over all keys:                                R2
  3. Exactly one key solves `m + k = c`. `G` need not be commutative, so solve
     it on the LEFT of `c`; keep only that key's term of the sum:               R3
     Two goals remain: that term, then "every other term is 0".
  4. First goal: unfold `enc`, cancel `m + (-m + …)`, take the `then` branch,
     then evaluate the two uniform probabilities (one `rw` per side):          R4, R5, R7, R11
  5. Second goal: introduce the other key and its `≠`, take the `else` branch:   R9, R8
     Its side goal `¬c = enc k m`: introduce the equation, turn `False` into
     the `≠`'s equation, unfold `enc` in the hypothesis, substitute, cancel:   R9, R10, R4, rw [h], R6
-/
-- BEGIN SPEC
theorem otp_uniform {G : Type} [AddGroup G] [Fintype G] (m : G) :
    PMF.map (fun k => enc k m) (PMF.uniformOfFintype G) = PMF.uniformOfFintype G :=
-- END SPEC
  by
    ext c
    rw [PMF.map_apply]
    -- WHY: `-m + c`, not `c - m`: `G` need not be commutative, and `m + (c - m) = c` can fail.
    rw [tsum_eq_single (-m + c)]
    · unfold enc
      rw [add_neg_cancel_left]
      rw [if_pos rfl]
      rw [PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply]
    · intro k hk
      rw [if_neg]
      intro h
      apply hk
      unfold enc at h
      rw [h]
      rw [neg_add_cancel_left]

/- SKELETON · otp_perfect
  1. Rewrite each side with `otp_uniform`: one `rw` fixes `m` at its first
     match, so it takes one `rw` per side                                       R12
-/
-- BEGIN SPEC
theorem otp_perfect {G : Type} [AddGroup G] [Fintype G] (m₀ m₁ : G) :
    PMF.map (fun k => enc k m₀) (PMF.uniformOfFintype G)
      = PMF.map (fun k => enc k m₁) (PMF.uniformOfFintype G) :=
-- END SPEC
  by
    rw [otp_uniform, otp_uniform]

/- SKELETON · otp_bits_prob
  1. `otp_uniform` applies with `G := Fin n → ZMod 2`:                          R12
  2. Evaluate the uniform probability and count the bit strings; on this
     concrete type `simp` does both                                             R13
-/
-- BEGIN SPEC
theorem otp_bits_prob {n : ℕ} (m c : Fin n → ZMod 2) :
    PMF.map (fun k => enc k m) (PMF.uniformOfFintype (Fin n → ZMod 2)) c = (2 ^ n)⁻¹ :=
-- END SPEC
  by
    rw [otp_uniform]
    simp

end M258

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Start `otp_uniform` with `ext c` and `rw [PMF.map_apply]`. The left side becomes a sum over all
    keys `k` of `if c = enc k m then (uniform at k) else 0`, and only one key makes the `if` true.
    `otp_perfect` and `otp_bits_prob` need no sums at all: `otp_uniform` describes their left sides.
H2. That key is `-m + c` (not `c - m`: in a noncommutative group `m + (c - m) ≠ c` in general).
    `rw [tsum_eq_single (-m + c)]` leaves two goals; the cancellations are `add_neg_cancel_left`
    (`a + (-a + b) = b`) and `neg_add_cancel_left` (`-a + (a + b) = b`). For the bits, once
    `otp_uniform` has turned the left side into a uniform probability, `simp` counts the n-bit strings.
H3. First goal: `unfold enc`, cancel with `add_neg_cancel_left`, take the `then` branch with
    `if_pos rfl`; both sides are then uniform probabilities (R11, one `rw` each). Second goal:
    `intro k hk` and `rw [if_neg]` leave only `¬c = enc k m`; open it with `intro h`, use `hk` to turn
    `False` into `k = -m + c`, then unfold `enc` in `h`, rewrite with it and cancel the other way.
    Bits: `rw [otp_uniform]`, then `simp`.
-/
